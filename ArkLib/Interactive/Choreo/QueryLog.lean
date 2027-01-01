/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Beck
-/
module

public import ArkLib.Interactive.Choreo.Basic
public import ArkLib.Interactive.Security.Extractor
public import VCVio.OracleComp.QueryTracking.RunLog

/-!
# The query log of a script verifier

`VerifierComp.eval`, `Choreo.Public.eval` and `Choreo.Public.oracleVerifier_verifyWith_eq` compute
the checks and the output of a script verifier from the script. This file computes its query log
in the same way. The log lists the queries that the decision makes to the input oracles and the
oracle messages, in order and with repeats, each with its answer.

The log of a run with fixed answers is VCVio's `OracleComp.runLog`, and
`OracleVerifier.verifyWithLog` returns the decision of an oracle verifier together with this log.
`VerifierComp.queryLog` and `Choreo.Public.queryLog` are pure functions of the program or the
script and of the oracle data, defined by recursion. The theorems below show that they are the
log of the verifier's decision. Some statements say that the verifier reads an oracle only at
given positions. A bound on the query complexity needs such a statement, and so does a simulator
for an oracle-level zero-knowledge property. The lemmas of this file prove it by rewriting along
the script.

## Main definitions

* `VerifierComp.queryLog`: the query log of a verifier program on concrete oracle data, by
  recursion on the program. A failed check ends the log.
* `Choreo.Public.queryLog`: the query log of the verifier of an oracle script along a view,
  defined as the log of the compiled program.

## Main statements

* `VerifierComp.runLog_run`: the `runLog` of `prog.run route` is `prog.queryLog route d`.
* `VerifierComp.run_simulateQ_withLogging_run`: the logged run of `prog.run route` returns the
  verdict of `VerifierComp.simulate_run` and `prog.queryLog route d`.
* `VerifierComp.queryLog_bind`, `VerifierComp.queryLog_map`, `VerifierComp.queryLog_query`,
  `VerifierComp.queryLog_check`, `VerifierComp.queryLog_mapBundle`,
  `VerifierComp.queryLog_ofFn_succ`, `VerifierComp.queryLog_ofFn_of_checks_eq_nil`: the log of
  each program construction.
* `Choreo.Public.queryLog_finish`, `Choreo.Public.queryLog_send`,
  `Choreo.Public.queryLog_sendOracle`, `Choreo.Public.queryLog_challenge`,
  `Choreo.Public.queryLog_verifierRun`, `Choreo.Public.queryLog_check`: `Public.queryLog` by
  recursion on the script.
* `OracleVerifier.snd_verifyWithLog`: the log of `verifyWithLog` is the `runLog` of the decision.
* `OracleVerifier.runWithLog_eq_map_run`: the logged run of an oracle verifier is its run, with
  the log of `verifyWithLog` added to each outcome.
* `Choreo.Public.snd_verifyWithLog_oracleVerifier`, `Choreo.snd_verifyWithLog_oracleVerifier`: for
  the verifier of a script, the log of `verifyWithLog` is `Public.queryLog`.
* `Choreo.Public.runWithLog_oracleVerifier`, `Choreo.runWithLog_oracleVerifier`: the logged run of
  the verifier of a script is its run, with `Public.queryLog` added to each outcome.

## Implementation notes

* **One query of a program can make several queries.** A program queries a handle, and the routed
  handle `h.comp route` answers that query by a program over the oracles of `FullB`. The log
  entry for the query is therefore the list `runLog (FullB.answer d) ((h.comp route).impl q)`. For
  the handles that a script creates from `OracleMap.fst`, `OracleMap.snd` and `OracleMap.id`, this
  list has one entry. A derived oracle can have more: see
  `Whir.FiberChart.fiberOracleMap_runLog`.
* **A failed check ends the log.** `VerifierComp.run` rejects at the first failed check and makes
  no later query, so the log stops there. `VerifierComp.eval` continues after a failed check and
  returns every check. The recursion rules for `bind` and `verifierRun` therefore have a
  condition: the log of the continuation follows only if every check before it holds.
* **Concrete scripts.** On a concrete script and concrete data, a test file proves the value of
  the log by `rfl` or `decide`. A module sees only the statements of VCVio's `runLog`, so it
  rewrites with the lemmas of this file and with `OracleComp.runLog_query`.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open OracleComp OracleSpec

/-! ### The logged decision and the logged run of an oracle verifier -/

namespace OracleVerifier

variable {StmtIn StmtOut : Type} {protocol : OracleProtocolSpec}
  {inputOracles outputOracles : OracleBundle} {ProverOut : OracleTranscript protocol → Type}

/-- **The log of the logged decision is the `runLog` of the decision.** The second component of
`verifyWithLog` is VCVio's `runLog` of the decision program, answered from `data`. The first
component is `verifyWith` (`fst_verifyWithLog`). -/
theorem snd_verifyWithLog
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
    (v : ViewTranscript protocol) (data : (pathBundle inputOracles protocol v.path).Data) :
    (V.verifyWithLog stmt v data).2 =
      runLog ((pathBundle inputOracles protocol v.path).answer data) (V.verify stmt v).run := by
  rw [verifyWithLog, run_simulateQ_withLogging_eq_runLog]

/-- **The logged run is the run with the log of the logged decision.** `runWithLog` returns each
outcome of `run` together with a log. The log is the second component of `verifyWithLog` on the
view of the outcome's transcript, answered from the input data and the oracle messages of that
transcript. -/
theorem runWithLog_eq_map_run
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data) (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    V.runWithLog stmt data prover =
      (fun obs => ⟨obs, (V.verifyWithLog stmt (toView protocol obs.1)
        (data, viewMessages protocol obs.1)).2⟩) <$> V.run stmt data prover := by
  rw [runWithLog_eq, run_eq, _root_.map_bind]
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, _⟩ := r
  rw [LawfulApplicative.map_pure]
  dsimp only
  rw [fst_verifyWithLog]

end OracleVerifier

namespace Choreo

namespace VerifierComp

variable {FullB : OracleBundle} {c : OracleScope} {α β : Type}

/-! ### The query log of a verifier program -/

/-- **The query log of a verifier program.** `prog.queryLog route d` is the list of the queries
that `prog.run route` makes to the oracles of `FullB`, in order, with the answers that the data
`d` gives (`runLog_run`). A query of the program through the handle `h` at `q` contributes the
log of the program `(h.comp route).impl q` that answers it. A failed check ends the log, because
`VerifierComp.run` rejects there. -/
def queryLog (route : OracleMap FullB c.bundle) (d : FullB.Data) :
    VerifierComp c α → QueryLog FullB.spec
  | .pure _ => []
  | .queryThen (o := o) h q k =>
      runLog (FullB.answer d) ((h.comp route).impl q) ++
        (k (o.I.answer (h.f (route.f d)) q)).queryLog route d
  | .checkThen _ ok k => if ok then k.queryLog route d else []

/-- **`queryLog` is the log of `run`.** With the queries answered from `d`, the oracle
computation `prog.run route` makes exactly the queries of `prog.queryLog route d`, in the same
order. -/
theorem runLog_run (route : OracleMap FullB c.bundle) (d : FullB.Data) :
    (prog : VerifierComp c α) →
    runLog (FullB.answer d) (prog.run route).run = prog.queryLog route d
  | .pure _ => runLog_pure _ _
  | .queryThen (o := o) h q k => by
      have hans : evalWithAnswerFn (FullB.answer d) ((h.comp route).impl q) =
          o.I.answer (h.f (route.f d)) q := (h.comp route).law d q
      simp only [run, OptionT.run_mk, runLog_bind, hans, queryLog]
      rw [runLog_run route d (k (o.I.answer (h.f (route.f d)) q))]
  | .checkThen _ ok k => by
      cases ok
      · simp only [run, OptionT.run_mk, queryLog, Bool.false_eq_true, ↓reduceIte, runLog_pure]
      · simp only [run, OptionT.run_mk, queryLog, ↓reduceIte, runLog_run route d k]

/-- **The logged run of a verifier program.** With the queries answered from `d` and logged, the
oracle computation `prog.run route` returns the verdict that `VerifierComp.simulate_run` states,
together with `prog.queryLog route d`. This is the form in which `OracleVerifier.runWithLog`
runs a decision. -/
theorem run_simulateQ_withLogging_run (route : OracleMap FullB c.bundle) (d : FullB.Data)
    (prog : VerifierComp c α) :
    (simulateQ (FullB.answer d).withLogging (prog.run route).run).run =
      (if (prog.eval (route.f d)).1.all VerifierCheck.holds then
          some (prog.eval (route.f d)).2
        else none,
        prog.queryLog route d) := by
  rw [run_simulateQ_withLogging_eq_runLog, runLog_run]
  exact congrArg (fun verdict => (verdict, prog.queryLog route d)) (simulate_run route d prog)

/-- `VerifierComp.pure a` makes no query. -/
@[simp]
theorem queryLog_pure (route : OracleMap FullB c.bundle) (d : FullB.Data) (a : α) :
    (VerifierComp.pure a : VerifierComp c α).queryLog route d = [] :=
  rfl

/-- The monad's `pure a` makes no query. -/
@[simp]
theorem queryLog_monadPure (route : OracleMap FullB c.bundle) (d : FullB.Data) (a : α) :
    (Pure.pure a : VerifierComp c α).queryLog route d = [] :=
  rfl

/-- **The log of a bind.** The log of `prog` comes first. The log of the continuation follows if
every check of `prog` holds; otherwise the run has stopped inside `prog`. -/
theorem queryLog_bind (route : OracleMap FullB c.bundle) (d : FullB.Data) :
    (prog : VerifierComp c α) → (k : α → VerifierComp c β) →
    (prog.bind k).queryLog route d =
      prog.queryLog route d ++
        if (prog.eval (route.f d)).1.all VerifierCheck.holds then
          (k (prog.eval (route.f d)).2).queryLog route d
        else []
  | .pure _, _ => by
      simp only [bind, queryLog, eval, List.all_nil, ↓reduceIte, List.nil_append]
  | .queryThen (o := o) h q kk, k => by
      simp only [bind, queryLog, eval, List.append_assoc]
      rw [queryLog_bind route d (kk (o.I.answer (h.f (route.f d)) q)) k]
      rfl
  | .checkThen _ ok kk, k => by
      cases ok
      · simp only [bind, queryLog, eval, Bool.false_eq_true, ↓reduceIte, List.all_cons,
          Bool.false_and, List.append_nil]
      · simp only [bind, queryLog, eval, ↓reduceIte, List.all_cons, Bool.true_and,
          queryLog_bind route d kk k]

/-- The log of the monad's bind `prog >>= k`: the log of `prog`, then the log of the continuation
if every check of `prog` holds. -/
theorem queryLog_monadBind (route : OracleMap FullB c.bundle) (d : FullB.Data)
    (prog : VerifierComp c α) (k : α → VerifierComp c β) :
    (prog >>= k).queryLog route d =
      prog.queryLog route d ++
        if (prog.eval (route.f d)).1.all VerifierCheck.holds then
          (k (prog.eval (route.f d)).2).queryLog route d
        else [] :=
  queryLog_bind route d prog k

/-- The log of a bind whose first part makes no check is the two logs appended. -/
theorem queryLog_monadBind_of_checks_eq_nil (route : OracleMap FullB c.bundle) (d : FullB.Data)
    (prog : VerifierComp c α) (k : α → VerifierComp c β)
    (hcs : (prog.eval (route.f d)).1 = []) :
    (prog >>= k).queryLog route d =
      prog.queryLog route d ++ (k (prog.eval (route.f d)).2).queryLog route d := by
  rw [queryLog_monadBind, hcs]
  rfl

/-- `f <$> prog` makes the queries of `prog`. -/
@[simp]
theorem queryLog_map (route : OracleMap FullB c.bundle) (d : FullB.Data) (f : α → β)
    (prog : VerifierComp c α) : (f <$> prog).queryLog route d = prog.queryLog route d := by
  rw [← LawfulMonad.bind_pure_comp, queryLog_monadBind]
  simp only [queryLog_monadPure, ite_self, List.append_nil]

/-- **The log of one query.** `query h q` makes the queries of the routed handle at `q`: the
log of the program `(h.weaken.comp route).impl q` on the data `d`. -/
theorem queryLog_query {c₀ : OracleScope} [PrefixOf c₀ c] {o : OracleSlot}
    (route : OracleMap FullB c.bundle) (d : FullB.Data) (h : OracleHandle c₀ o) (q : o.Query) :
    (VerifierComp.query h q : VerifierComp c (o.Resp q)).queryLog route d =
      runLog (FullB.answer d) (((h.weaken (c := c)).comp route).impl q) := by
  simp only [query, queryLog, List.append_nil]

/-- A check makes no query. -/
@[simp]
theorem queryLog_check (route : OracleMap FullB c.bundle) (d : FullB.Data) (name : String)
    (ok : Bool) : (VerifierComp.check name ok : VerifierComp c Unit).queryLog route d = [] := by
  cases ok <;> rfl

/-- **The log along an oracle map.** Moving a program along `m` and then routing it by `route`
makes the queries of the program routed by `m.comp route`. -/
theorem queryLog_mapBundle {c' : OracleScope} (m : OracleMap c'.bundle c.bundle)
    (route : OracleMap FullB c'.bundle) (d : FullB.Data) : (prog : VerifierComp c α) →
    (prog.mapBundle m).queryLog route d = prog.queryLog (m.comp route) d
  | .pure _ => rfl
  | .queryThen (o := o) h q k => by
      simp only [mapBundle, queryLog]
      rw [OracleMap.comp_assoc,
        queryLog_mapBundle m route d (k (o.I.answer ((h.comp m).f (route.f d)) q))]
      rfl
  | .checkThen _ ok k => by
      simp only [mapBundle, queryLog, queryLog_mapBundle m route d k]

/-- The log of `ofFn 0 f` is empty. -/
@[simp]
theorem queryLog_ofFn_zero (route : OracleMap FullB c.bundle) (d : FullB.Data)
    {β : Fin 0 → Type} (f : (i : Fin 0) → VerifierComp c (β i)) :
    (ofFn 0 f).queryLog route d = [] :=
  rfl

/-- The log of `ofFn (n + 1) f`: the log of `f 0`, then the log of the others if every check of
`f 0` holds. -/
theorem queryLog_ofFn_succ (route : OracleMap FullB c.bundle) (d : FullB.Data) (n : ℕ)
    {β : Fin (n + 1) → Type} (f : (i : Fin (n + 1)) → VerifierComp c (β i)) :
    (ofFn (n + 1) f).queryLog route d =
      (f 0).queryLog route d ++
        if ((f 0).eval (route.f d)).1.all VerifierCheck.holds then
          (ofFn n fun i => f i.succ).queryLog route d
        else [] := by
  simp only [ofFn, queryLog_monadBind, queryLog_pure, ite_self, List.append_nil]

/-- **The log of programs indexed by `Fin n` that make no checks.** The logs of
`f 0, …, f (n - 1)` are appended in this order. Queries make no checks, so this applies to
`ofFn n fun i => query h (q i)`. -/
theorem queryLog_ofFn_of_checks_eq_nil (route : OracleMap FullB c.bundle) (d : FullB.Data) :
    (n : ℕ) → {β : Fin n → Type} → (f : (i : Fin n) → VerifierComp c (β i)) →
    (∀ i, ((f i).eval (route.f d)).1 = []) →
    (ofFn n f).queryLog route d = (List.finRange n).flatMap fun i => (f i).queryLog route d
  | 0, _, _, _ => by
      simp only [queryLog_ofFn_zero, List.finRange_zero, List.flatMap_nil]
  | n + 1, _, f, hcs => by
      rw [queryLog_ofFn_succ, hcs 0,
        queryLog_ofFn_of_checks_eq_nil route d n (fun i => f i.succ) fun i => hcs i.succ]
      simp only [List.all_nil, ↓reduceIte, List.finRange_succ, List.flatMap_cons,
        List.flatMap_map]

end VerifierComp

namespace Public

variable {FullB Out : OracleBundle} {StmtOut : Type}

/-! ### The query log of a public script -/

/-- **The query log of a script verifier.** `s.queryLog v route msgs d` is the log of the compiled
program `s.compile v route msgs` on the full oracle data `d`. It lists the queries that the
verifier of the script makes along the view `v`, in order, with their answers. The lemmas
`queryLog_finish`, `queryLog_send`, `queryLog_sendOracle`, `queryLog_challenge`,
`queryLog_verifierRun` and `queryLog_check` compute it by recursion on the script. -/
def queryLog {c : OracleScope} {p : OracleProtocolSpec} (s : Public .oracle c Out StmtOut p)
    (v : ViewTranscript p) (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p v.path)) (d : FullB.Data) :
    QueryLog FullB.spec :=
  (s.compile v route msgs).queryLog (c := .base FullB) (OracleMap.id FullB) d

/-- The log of a verifier step: the log of its program routed to the current scope, then the
log of the rest if every check of the program holds. -/
theorem queryLog_verifierRun {c : OracleScope} {p : OracleProtocolSpec} {α : Type}
    (prog : VerifierComp c α) (k : α → Public .oracle c Out StmtOut p)
    (v : ViewTranscript p) (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p v.path)) (d : FullB.Data) :
    (Public.verifierRun prog k).queryLog v route msgs d =
      prog.queryLog route d ++
        if (prog.eval (route.f d)).1.all VerifierCheck.holds then
          (k (prog.eval (route.f d)).2).queryLog v route msgs d
        else [] := by
  simp only [queryLog, compile]
  rw [VerifierComp.queryLog_bind, VerifierComp.queryLog_mapBundle, OracleMap.comp_id,
    VerifierComp.eval_mapBundle]
  rfl

/-- The log of a check: the log of the rest if the check holds, and the empty log otherwise. -/
theorem queryLog_check {c : OracleScope} {p : OracleProtocolSpec} (name : String) (ok : Bool)
    (k : Public .oracle c Out StmtOut p) (v : ViewTranscript p)
    (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p v.path)) (d : FullB.Data) :
    (Public.check name ok k).queryLog v route msgs d =
      if ok then k.queryLog v route msgs d else [] := by
  simp only [queryLog, compile_check, VerifierComp.queryLog]

/-- The log at the end of a script: the log of the decision routed to the current scope. -/
theorem queryLog_finish {c : OracleScope} (outputOracles : OracleMap c.bundle Out)
    (decision : VerifierComp c StmtOut) (v : ViewTranscript (.done : OracleProtocolSpec))
    (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle .done v.path)) (d : FullB.Data) :
    (Public.finish outputOracles decision).queryLog v route msgs d =
      decision.queryLog route d := by
  simp only [queryLog, compile]
  rw [VerifierComp.queryLog_mapBundle, OracleMap.comp_id]

/-- A public message makes no query: the log is the log of the rest of the script. -/
theorem queryLog_send {c : OracleScope} (X : Type) {rest : X → OracleProtocolSpec}
    (k : (x : X) → Public .oracle c Out StmtOut (rest x)) (x : X) (v : ViewTranscript (rest x))
    (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle (rest x) v.path)) (d : FullB.Data) :
    (Public.send X k).queryLog (p := Mode.message .oracle X rest) ⟨x, v⟩ route msgs d =
      (k x).queryLog v route msgs d :=
  rfl

/-- A challenge makes no query: the log is the log of the rest of the script. -/
theorem queryLog_challenge {c : OracleScope} (C : Type) {rest : OracleProtocolSpec}
    (k : C → Public .oracle c Out StmtOut rest) (ch : C) (v : ViewTranscript rest)
    (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle rest v.path)) (d : FullB.Data) :
    (Public.challenge C k).queryLog (p := Mode.challenge .oracle C rest) ⟨ch, v⟩ route msgs d =
      (k ch).queryLog v route msgs d :=
  rfl

/-- An oracle message makes no query. The rest of the script runs in the scope extended by the
new oracle. Its route pairs `route` with the first of the remaining oracle messages, and `msgs`
keeps the others. -/
theorem queryLog_sendOracle {c : OracleScope} (X : Type) (I : OracleInterface X)
    {rest : OracleProtocolSpec}
    (k : OracleHandle (.extend c (OracleBundle.of X I)) ⟨X, I⟩ →
      Public .oracle (.extend c (OracleBundle.of X I)) Out StmtOut rest)
    (v : ViewTranscript rest) (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB ((OracleBundle.of X I).sum (oracleMessageBundle rest v.path)))
    (d : FullB.Data) :
    (Public.sendOracle X I k).queryLog (p := OracleProtocolSpec.oracle X I rest) ⟨⟨⟩, v⟩ route
        msgs d =
      (k (OracleMap.snd c.bundle (OracleBundle.of X I))).queryLog v
        (route.pair ((OracleMap.fst _ _).comp msgs))
        ((OracleMap.snd (OracleBundle.of X I) _).comp msgs) d :=
  rfl

/-! ### The logged decision and the logged run of the oracle verifier of a script -/

/-- **The logged decision of a script verifier has the log `queryLog`.** The log component of
`OracleVerifier.verifyWithLog` for `oracleVerifier s`, on the view `v` and the data `d`, is
`(s stmt).queryLog v`, routed as `oracleVerifier` routes the script. The other component is
`verifyWith` (`OracleVerifier.fst_verifyWithLog`), which `oracleVerifier_verifyWith_eq`
computes. -/
theorem snd_verifyWithLog_oracleVerifier {In : OracleBundle} {StmtIn : Type}
    {p : OracleProtocolSpec} (s : StmtIn → Public .oracle (.base In) Out StmtOut p)
    (stmt : StmtIn) (v : ViewTranscript p) (d : (pathBundle In p v.path).Data) :
    ((oracleVerifier s).verifyWithLog stmt v d).2 =
      (s stmt).queryLog v (OracleMap.fst In _) (OracleMap.snd In _) d :=
  (OracleVerifier.snd_verifyWithLog _ stmt v d).trans
    (VerifierComp.runLog_run (c := .base (pathBundle In p v.path)) (OracleMap.id _) d _)

/-- **The logged run of a script verifier.** `OracleVerifier.runWithLog` of `oracleVerifier s`
returns each outcome of its run together with the log that `Public.queryLog` computes from the
script on the view of the outcome's transcript. -/
theorem runWithLog_oracleVerifier {In : OracleBundle} {StmtIn : Type}
    {p : OracleProtocolSpec} {ProverOut : OracleTranscript p → Type}
    (s : StmtIn → Public .oracle (.base In) Out StmtOut p) (stmt : StmtIn) (data : In.Data)
    (prover : OracleProverStrategy unifSpec p ProverOut) :
    (oracleVerifier s).runWithLog stmt data prover =
      (fun obs => ⟨obs, (s stmt).queryLog (toView p obs.1) (OracleMap.fst In _)
        (OracleMap.snd In _) (data, viewMessages p obs.1)⟩) <$>
        (oracleVerifier s).run stmt data prover := by
  rw [OracleVerifier.runWithLog_eq_map_run]
  exact congrArg (· <$> _) (funext fun obs => Sigma.ext rfl (heq_of_eq
    (snd_verifyWithLog_oracleVerifier s stmt (toView p obs.1) (data, viewMessages p obs.1))))

end Public

/-- **The logged decision of the verifier of a full script has the log `Public.queryLog`** of the
public part of the script. -/
theorem snd_verifyWithLog_oracleVerifier {In Out : OracleBundle} {StmtIn P Q StmtOut : Type}
    {p : OracleProtocolSpec} (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (v : ViewTranscript p) (d : (pathBundle In p v.path).Data) :
    ((oracleVerifier s).verifyWithLog stmt v d).2 =
      (s stmt).toPublic.queryLog v (OracleMap.fst In _) (OracleMap.snd In _) d :=
  Public.snd_verifyWithLog_oracleVerifier (fun stmt => (s stmt).toPublic) stmt v d

/-- **The logged run of the verifier of a full script.** `OracleVerifier.runWithLog` of
`Choreo.oracleVerifier s` returns each outcome of its run together with the log that
`Public.queryLog` computes from the public part of the script. -/
theorem runWithLog_oracleVerifier {In Out : OracleBundle} {StmtIn P Q StmtOut : Type}
    {p : OracleProtocolSpec} {ProverOut : OracleTranscript p → Type}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) (stmt : StmtIn) (data : In.Data)
    (prover : OracleProverStrategy unifSpec p ProverOut) :
    (oracleVerifier s).runWithLog stmt data prover =
      (fun obs => ⟨obs, (s stmt).toPublic.queryLog (toView p obs.1) (OracleMap.fst In _)
        (OracleMap.snd In _) (data, viewMessages p obs.1)⟩) <$>
        (oracleVerifier s).run stmt data prover :=
  Public.runWithLog_oracleVerifier (fun stmt => (s stmt).toPublic) stmt data prover

end Choreo

end Interactive
