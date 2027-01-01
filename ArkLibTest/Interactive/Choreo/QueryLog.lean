/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Beck
-/

import ArkLib.Interactive.Choreo.QueryLog

/-!
# Acceptance tests for the query log of a script verifier

Tests of `ArkLib.Interactive.Choreo.QueryLog` on a spot check with one input oracle and one oracle
message.

1. The log of the script on concrete data, by `rfl`. One view passes both checks, one fails the
   first check before any query, and one fails the second check after two queries.
2. The same logs as the log of `OracleVerifier.verifyWithLog` for `Choreo.Public.oracleVerifier`.
3. The log for every input, by the recursion lemmas: the verifier reads both oracles at the
   challenge, and the oracle message at `0` only if both checks hold.
4. The logged run `OracleVerifier.runWithLog` of the verifier against any prover.
5. A program that makes its queries with `VerifierComp.ofFn`: the log lists the positions in
   order, with repeats.
6. Axiom checks.
-/

open Interactive Choreo OracleComp OracleSpec

namespace Choreo.QueryLogTests

/-- A word of four natural numbers. The verifier reads one position per query. -/
abbrev Word : Type := Fin 4 → ℕ

/-- The input oracles of the spot check: one word. -/
abbrev In : OracleBundle := OracleBundle.ofInst Word

/-- The oracle slot of a word. -/
abbrev wordSlot : OracleSlot := ⟨Word, inferInstance⟩

/-- The protocol of the spot check: the prover sends a word `g` as an oracle, the verifier sends
a position `i`, and the prover sends a number `s`. -/
abbrev spotSpec : OracleProtocolSpec :=
  OracleProtocolSpec.oracle Word inferInstance <|
    OracleProtocolSpec.challenge (Fin 4) <|
      OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done

/-- **The spot check.** The verifier first checks that the sum `s` that the prover claims is
the target. It makes no query before this check. It then reads the input word `w` and the
oracle message `g` at the challenge `i` and checks that `w i + g i = s`. Its decision reads
`g` at `0`. -/
def spotCheck (target : ℕ) : Public .oracle (.base In) .empty Unit spotSpec :=
  .sendOracle Word inferInstance fun g =>
  .challenge (Fin 4) fun i =>
  .send ℕ fun s =>
  .check "claim" (decide (s = target)) <|
  .verifierRun (do
    let a : ℕ ← VerifierComp.query (c₀ := .base In) (o := wordSlot) (OracleMap.id In) i
    let b : ℕ ← VerifierComp.query g i
    VerifierComp.check "sum" (decide (a + b = s))) fun _ =>
  .finish (OracleMap.toEmpty _) (do
    let _ : ℕ ← VerifierComp.query g (0 : Fin 4)
    pure ())

/-- The view of the verifier when the challenge is `i` and the prover claims the sum `s`. The
oracle message leaves only a marker in the view. -/
def view (i : Fin 4) (s : ℕ) : ViewTranscript spotSpec := ⟨⟨⟩, ⟨i, ⟨s, ⟨⟩⟩⟩⟩

/-- The oracle data behind a view: the input word `w` and the oracle message `g`. -/
def data (w g : Word) (i : Fin 4) (s : ℕ) : (pathBundle In spotSpec (view i s).path).Data :=
  (w, (g, ()))

/-- The query log of the spot check with target `target` on the input word `w`, the oracle
message `g`, the challenge `i` and the claimed sum `s`. An entry `.inl j` is a query to `w` at
`j`, and an entry `.inr (.inl j)` is a query to `g` at `j`. -/
def spotLog (target : ℕ) (w g : Word) (i : Fin 4) (s : ℕ) :
    QueryLog (pathBundle In spotSpec (view i s).path).spec :=
  (spotCheck target).queryLog (view i s) (OracleMap.fst In _) (OracleMap.snd In _) (data w g i s)

/-! ### 1. The log on concrete data -/

/-- The input word of the concrete tests. -/
def w₀ : Word := ![3, 1, 4, 1]

/-- The oracle message of the concrete tests. -/
def g₀ : Word := ![5, 9, 2, 6]

/-- Both checks hold (`4 + 2 = 6`): the verifier reads `w₀` at `2`, then `g₀` at `2`, then `g₀`
at `0`. -/
example : spotLog 6 w₀ g₀ 2 6 =
    [⟨.inl (2 : Fin 4), (4 : ℕ)⟩, ⟨.inr (.inl (2 : Fin 4)), (2 : ℕ)⟩,
      ⟨.inr (.inl (0 : Fin 4)), (5 : ℕ)⟩] :=
  rfl

/-- The check "claim" fails (`7 ≠ 6`): the verifier makes no query. -/
example : spotLog 6 w₀ g₀ 2 7 = [] :=
  rfl

/-- The check "claim" holds and the check "sum" fails (`4 + 2 ≠ 7`): the verifier reads both
words at `2`, and does not read `g₀` at `0`. -/
example : spotLog 7 w₀ g₀ 2 7 =
    [⟨.inl (2 : Fin 4), (4 : ℕ)⟩, ⟨.inr (.inl (2 : Fin 4)), (2 : ℕ)⟩] :=
  rfl

/-! ### 2. The logged decision of the oracle verifier -/

/-- The logged decision of the oracle verifier has the log `spotLog`. -/
example (target : ℕ) (w g : Word) (i : Fin 4) (s : ℕ) :
    ((Public.oracleVerifier spotCheck).verifyWithLog target (view i s) (data w g i s)).2 =
      spotLog target w g i s :=
  Public.snd_verifyWithLog_oracleVerifier spotCheck target (view i s) (data w g i s)

/-- The log of the logged decision is also the `runLog` of the decision program. -/
example (target : ℕ) (w g : Word) (i : Fin 4) (s : ℕ) :
    runLog ((pathBundle In spotSpec (view i s).path).answer (data w g i s))
      ((Public.oracleVerifier spotCheck).verify target (view i s)).run =
      spotLog target w g i s := by
  rw [← OracleVerifier.snd_verifyWithLog, Public.snd_verifyWithLog_oracleVerifier]
  rfl

/-- The logged decision on concrete data returns the verdict and the three queries. -/
example :
    (Public.oracleVerifier spotCheck).verifyWithLog 6 (view 2 6) (data w₀ g₀ 2 6) =
      (some (), [⟨.inl (2 : Fin 4), (4 : ℕ)⟩, ⟨.inr (.inl (2 : Fin 4)), (2 : ℕ)⟩,
        ⟨.inr (.inl (0 : Fin 4)), (5 : ℕ)⟩]) :=
  rfl

/-- When the check "sum" fails, the logged decision rejects and keeps the two queries before the
failed check. -/
example :
    (Public.oracleVerifier spotCheck).verifyWithLog 7 (view 2 7) (data w₀ g₀ 2 7) =
      (none, [⟨.inl (2 : Fin 4), (4 : ℕ)⟩, ⟨.inr (.inl (2 : Fin 4)), (2 : ℕ)⟩]) :=
  rfl

/-! ### 3. The log for every input -/

/-- **The positions that the spot check reads.** For every input, the verifier makes no query if
the check "claim" fails. Otherwise it reads `w` and `g` at the challenge `i`, and then `g` at `0`
if the check "sum" holds. -/
theorem spotLog_eq (target : ℕ) (w g : Word) (i : Fin 4) (s : ℕ) :
    spotLog target w g i s =
      if s = target then
        [⟨.inl i, w i⟩, ⟨.inr (.inl i), g i⟩] ++
          if w i + g i = s then [⟨.inr (.inl (0 : Fin 4)), g 0⟩] else []
      else [] := by
  unfold spotLog spotCheck view
  rw [Public.queryLog_sendOracle, Public.queryLog_challenge, Public.queryLog_send,
    Public.queryLog_check, Public.queryLog_verifierRun, Public.queryLog_finish]
  rw [VerifierComp.queryLog_monadBind, VerifierComp.queryLog_monadBind,
    VerifierComp.queryLog_monadBind, VerifierComp.queryLog_check, VerifierComp.queryLog_monadPure]
  simp only [decide_eq_true_eq]
  refine if_congr Iff.rfl (congrArg₂ (· ++ ·) rfl (if_congr ?_ rfl rfl)) rfl
  change ([⟨"sum", decide (w i + g i = s)⟩] : List VerifierCheck).all VerifierCheck.holds = true ↔ _
  simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]

/-- The verifier makes at most three queries. -/
theorem length_spotLog_le (target : ℕ) (w g : Word) (i : Fin 4) (s : ℕ) :
    (spotLog target w g i s).length ≤ 3 := by
  rw [spotLog_eq]
  split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

/-! ### 4. The logged run -/

/-- Against any prover, the logged run of the oracle verifier is its run with `spotLog` added to
each outcome. -/
example {ProverOut : OracleTranscript spotSpec → Type} (target : ℕ) (w : Word)
    (prover : OracleProverStrategy unifSpec spotSpec ProverOut) :
    (Public.oracleVerifier spotCheck).runWithLog target w prover =
      (fun obs => ⟨obs, (spotCheck target).queryLog (toView spotSpec obs.1) (OracleMap.fst In _)
        (OracleMap.snd In _) (w, viewMessages spotSpec obs.1)⟩) <$>
        (Public.oracleVerifier spotCheck).run target w prover :=
  Public.runWithLog_oracleVerifier spotCheck target w prover

/-! ### 5. Queries indexed by `Fin n` -/

/-- A program that reads the input word at the positions `pos 0, …, pos (n - 1)`. -/
def readAt {n : ℕ} (pos : Fin n → Fin 4) : VerifierComp (.base In) (Fin n → ℕ) :=
  VerifierComp.ofFn n fun j =>
    (VerifierComp.query (c₀ := .base In) (o := wordSlot) (OracleMap.id In) (pos j) :
      VerifierComp (.base In) ℕ)

/-- On concrete data the program reads the positions in order. It reads position `3` twice. -/
example : (readAt ![3, 0, 3]).queryLog (OracleMap.id In) w₀ =
    [⟨(3 : Fin 4), (1 : ℕ)⟩, ⟨(0 : Fin 4), (3 : ℕ)⟩, ⟨(3 : Fin 4), (1 : ℕ)⟩] :=
  rfl

/-- **The positions that `readAt` reads.** For every input, the log lists the positions
`pos 0, …, pos (n - 1)` in this order, each with its symbol. -/
theorem queryLog_readAt {n : ℕ} (pos : Fin n → Fin 4) (w : Word) :
    (readAt pos).queryLog (OracleMap.id In) w =
      (List.finRange n).map fun j => ⟨pos j, w (pos j)⟩ := by
  unfold readAt
  rw [VerifierComp.queryLog_ofFn_of_checks_eq_nil _ _ _ _ fun _ => rfl, List.map_eq_flatMap]
  rfl

/-- The program makes `n` queries. -/
example {n : ℕ} (pos : Fin n → Fin 4) (w : Word) :
    ((readAt pos).queryLog (OracleMap.id In) w).length = n := by
  rw [queryLog_readAt, List.length_map, List.length_finRange]

/-- A function applied to the result of a program does not change its log. -/
example {n : ℕ} (pos : Fin n → Fin 4) (w : Word) :
    ((fun as : Fin n → ℕ => (List.ofFn as).sum) <$> readAt pos).queryLog (OracleMap.id In) w =
      (List.finRange n).map fun j => ⟨pos j, w (pos j)⟩ := by
  rw [VerifierComp.queryLog_map, queryLog_readAt]

end Choreo.QueryLogTests

/-! ### 6. Axiom checks -/

run_cmd do
  for decl in [``Interactive.OracleMap.comp_assoc,
      ``Interactive.Choreo.VerifierComp.runLog_run,
      ``Interactive.Choreo.VerifierComp.run_simulateQ_withLogging_run,
      ``Interactive.Choreo.VerifierComp.queryLog_bind,
      ``Interactive.Choreo.VerifierComp.queryLog_monadBind,
      ``Interactive.Choreo.VerifierComp.queryLog_monadBind_of_checks_eq_nil,
      ``Interactive.Choreo.VerifierComp.queryLog_map,
      ``Interactive.Choreo.VerifierComp.queryLog_query,
      ``Interactive.Choreo.VerifierComp.queryLog_check,
      ``Interactive.Choreo.VerifierComp.queryLog_mapBundle,
      ``Interactive.Choreo.VerifierComp.queryLog_ofFn_succ,
      ``Interactive.Choreo.VerifierComp.queryLog_ofFn_of_checks_eq_nil,
      ``Interactive.Choreo.Public.queryLog_verifierRun,
      ``Interactive.Choreo.Public.queryLog_check,
      ``Interactive.Choreo.Public.queryLog_finish,
      ``Interactive.Choreo.Public.queryLog_send,
      ``Interactive.Choreo.Public.queryLog_challenge,
      ``Interactive.Choreo.Public.queryLog_sendOracle,
      ``Interactive.OracleVerifier.snd_verifyWithLog,
      ``Interactive.OracleVerifier.runWithLog_eq_map_run,
      ``Interactive.Choreo.Public.snd_verifyWithLog_oracleVerifier,
      ``Interactive.Choreo.snd_verifyWithLog_oracleVerifier,
      ``Interactive.Choreo.Public.runWithLog_oracleVerifier,
      ``Interactive.Choreo.runWithLog_oracleVerifier,
      ``Choreo.QueryLogTests.spotLog_eq,
      ``Choreo.QueryLogTests.length_spotLog_le,
      ``Choreo.QueryLogTests.queryLog_readAt] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
