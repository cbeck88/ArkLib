/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Beck
-/
module

public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.Choreo.Projection

/-!
# The lifts of the joint run under the uniform handler

The joint run of a script (`Choreo.jointRun`) is a program over the prover's coins and the
challenge oracle of the protocol. It builds the run of a sub-protocol with three lifts. `liftUnif`
lifts the prover's coins. `liftChalChild`, with its forms `liftChalMessage`, `liftChalOracle` and
`liftChalChallenge`, lifts the run after a move. `drawRootChal` draws a challenge.

`ArkLib.Interactive.Choreo.Completeness` gives the support of each lift. This file gives its
distribution: it answers the queries with the uniform handler
`QueryImpl.id' unifSpec + challengeQueryImpl roles p`, which keeps the coin queries and draws each
challenge uniformly. Under this handler each lift disappears, and the root challenge becomes the
uniform sample `$ᵗ C`. Rewriting with these lemmas and the `jointRunAux` lemmas turns the honest
run of a concrete script into a `ProbComp` program with one uniform sample per challenge.

## Main statements

* `Choreo.simulateQ_liftUnifImpl`, `Choreo.simulateQ_liftUnif`: the prover's coins, lifted into
  the joint run, are the coins.
* `Choreo.simulateQ_liftChalChild`: the uniform handler of a protocol runs the lifted run after a
  move as the uniform handler of the rest of the protocol runs that run.
* `Choreo.simulateQ_liftChalMessage`, `Choreo.simulateQ_liftChalOracle`,
  `Choreo.simulateQ_liftChalChallenge`: the same for the three moves of an oracle protocol with
  `HasUniformChallenges`.
* `Choreo.simulateQ_drawRootChal`: the uniform handler draws the root challenge by `$ᵗ C`.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction
open PFunctor FreeM OracleComp

/-- The uniform handler answers a coin query by the coin query. -/
private theorem simulateQ_uniformHandler_inl {P : PFunctor.{1, 0}}
    (roles : PFunctor.Lens P rolePoly0) (p : FreeM P Unit)
    [∀ c, SampleableType (challengeSpec roles p c)] (n : unifSpec.Domain) :
    simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl roles p)
        (liftM ((unifSpec + challengeSpec roles p).query (Sum.inl n))) =
      liftM (unifSpec.query n) := by
  simp

/-- The uniform handler answers a challenge query by the uniform sample of that challenge. -/
private theorem simulateQ_uniformHandler_inr {P : PFunctor.{1, 0}}
    (roles : PFunctor.Lens P rolePoly0) (p : FreeM P Unit)
    [∀ c, SampleableType (challengeSpec roles p c)] (c : ChallengeNode roles p) :
    simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl roles p)
        (liftM ((unifSpec + challengeSpec roles p).query (Sum.inr c))) =
      challengeQueryImpl roles p c := by
  simp

/-- **The prover's coins under the uniform handler.** Coins sent to the coin summand of the joint
run's oracles by `liftUnifImpl` and then answered by the uniform handler are the coins. -/
theorem simulateQ_liftUnifImpl {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    (p : FreeM P Unit) [∀ c, SampleableType (challengeSpec roles p c)] {α : Type}
    (comp : ProbComp α) :
    simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl roles p)
      (simulateQ (liftUnifImpl roles p) comp) = comp := by
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' unifSpec)
    (fun q => simulateQ_uniformHandler_inl roles p q), simulateQ_id']

/-- The prover's coins, lifted into the joint run of an oracle protocol by `liftUnif` and then
answered by the uniform handler, are the coins. -/
theorem simulateQ_liftUnif {p : OracleProtocolSpec}
    [∀ c, SampleableType (challengeSpec oracleRoles p c)] {α : Type} (comp : ProbComp α) :
    simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl oracleRoles p)
      (liftUnif (m := .oracle) (p := p) comp) = comp :=
  simulateQ_liftUnifImpl oracleRoles p comp

/-- **The run after a move under the uniform handler.** The uniform handler of the protocol
`.liftBind a next` runs the lift of a run after the move `b` as the uniform handler of `next b`
runs that run. The uniform samples of `next b` are those of the whole protocol at the nodes below
`b` (`ChallengeNode.child`). -/
theorem simulateQ_liftChalChild {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    {a : P.A} {next : P.B a → FreeM P Unit} (b : P.B a)
    [inst : ∀ c, SampleableType (challengeSpec roles (.liftBind a next) c)] {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec roles (next b)) α) :
    simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl roles (.liftBind a next))
        (simulateQ (liftChalChild roles b) oa) =
      simulateQ (QueryImpl.id' unifSpec +
        @challengeQueryImpl _ roles (next b) fun c => inst (ChallengeNode.child b c)) oa := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => ?_) oa
  rcases q with q | c
  · exact (simulateQ_uniformHandler_inl roles (.liftBind a next) q).trans rfl
  · exact (simulateQ_uniformHandler_inr roles (.liftBind a next) (ChallengeNode.child b c)).trans
      rfl

/-- The uniform handler of an oracle protocol that starts with an oracle message runs a lifted
run of the rest as the uniform handler of the rest runs it. -/
theorem simulateQ_liftChalOracle {X : Type} {I : OracleInterface X} {rest : OracleProtocolSpec}
    [HasUniformChallenges rest] {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec oracleRoles rest) α) :
    simulateQ (QueryImpl.id' unifSpec +
        challengeQueryImpl oracleRoles (OracleProtocolSpec.oracle X I rest))
      (simulateQ (liftChalOracle (X := X) (I := I)) oa) =
      simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl oracleRoles rest) oa :=
  simulateQ_liftChalChild oracleRoles (a := .oracle X I) (next := fun _ => rest) () oa

/-- The uniform handler of an oracle protocol that starts with a public message `x` runs a lifted
run of the rest as the uniform handler of the rest runs it. -/
theorem simulateQ_liftChalMessage {X : Type} {rest : X → OracleProtocolSpec}
    [∀ x, HasUniformChallenges (rest x)] (x : X) {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec oracleRoles (rest x)) α) :
    simulateQ (QueryImpl.id' unifSpec +
        challengeQueryImpl oracleRoles (OracleProtocolSpec.message X rest))
      (simulateQ (liftChalMessage .oracle x) oa) =
      simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl oracleRoles (rest x)) oa :=
  simulateQ_liftChalChild oracleRoles (a := .message X) (next := rest) x oa

/-- The uniform handler of an oracle protocol that starts with a challenge runs a lifted run of
the rest as the uniform handler of the rest runs it. -/
theorem simulateQ_liftChalChallenge {C : Type} [SampleableType C] {rest : OracleProtocolSpec}
    [HasUniformChallenges rest] {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec oracleRoles rest) α) :
    simulateQ (QueryImpl.id' unifSpec +
        challengeQueryImpl oracleRoles (OracleProtocolSpec.challenge C rest))
      (simulateQ (liftChalChallenge .oracle (C := C)) oa) =
      simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl oracleRoles rest) oa :=
  simulateQ_liftChalChild oracleRoles (a := .challenge C) (next := fun _ => rest) () oa

/-- **The root challenge under the uniform handler.** The uniform handler draws the root
challenge of `challenge C rest` by the uniform sample `$ᵗ C`. -/
theorem simulateQ_drawRootChal {C : Type} [SampleableType C] {rest : OracleProtocolSpec}
    [HasUniformChallenges rest] :
    simulateQ (QueryImpl.id' unifSpec +
        challengeQueryImpl oracleRoles (OracleProtocolSpec.challenge C rest))
      (drawRootChal .oracle (C := C) (rest := rest)) = ($ᵗ C : ProbComp C) :=
  (simulateQ_uniformHandler_inr oracleRoles (OracleProtocolSpec.challenge C rest)
    ⟨.inl ⟨⟩, rfl⟩).trans rfl

end Interactive.Choreo
