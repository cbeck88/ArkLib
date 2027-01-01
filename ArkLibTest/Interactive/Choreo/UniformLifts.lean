/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Beck
-/

import ArkLib.Interactive.Choreo.Notation
import ArkLib.Interactive.Choreo.UniformLifts

/-!
# Acceptance tests for the lifts of the joint run under the uniform handler

Tests of `ArkLib.Interactive.Choreo.UniformLifts` on a script with a private coin, an oracle
message, a challenge, a public message and a second challenge.

1. The transcript of the honest run under the uniform handler is a `ProbComp` program with one
   uniform sample for the coin and one for each challenge.
2. Axiom checks.
-/

open Interactive Interactive.Choreo OracleComp
open scoped Interactive.Choreo.ProtocolNotation

namespace Choreo.UniformLiftsTests

variable (K : Type) [CommRing K] [SampleableType K]

/-- The protocol of the blinded opening: an oracle message, a challenge, a public message and a
second challenge. -/
abbrev blindSpec : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (Fin 2 → K) OracleInterface.instFunction <|
    OracleProtocolSpec.challenge K <|
      OracleProtocolSpec.message K fun _ =>
        OracleProtocolSpec.challenge (Fin 2) OracleProtocolSpec.done

/-- **A blinded opening.** The prover draws a blinding value `r` and sends the constant word `r`
as an oracle. The verifier sends a challenge `c`. The prover sends `r + c * w` for its witness
`w`. The verifier sends a position `i`, reads the oracle at `i` and makes no check. -/
def blindedOpening :
    Choreo.OracleScript K OracleBundle.empty Unit OracleBundle.empty (blindSpec K) K Unit :=
  protocol
    input _s, witness w
    prover runs r ← ($ᵗ K)
    prover sends oracle g : Fin 2 → K := fun _ => r, witness (w, r)
    verifier sends challenge c : K
    prover sends _y : K := w.2 + c * w.1
    verifier sends challenge i : Fin 2
    verifier queries _gi : K := g i
    output (), witness ()

/-! ### 1. The honest transcript under the uniform handler -/

/-- **The honest transcript.** With the prover's coins kept and the challenge drawn uniformly, the
transcript of the honest run on the witness `w` is `(r, c, r + c * w, i)` for independent uniform
`r`, `c` and `i`. -/
theorem honestTranscript_blindedOpening (s w : K) :
    simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl oracleRoles (blindSpec K))
        (Sigma.fst <$> jointRun (blindedOpening K) s () w) =
      (do
        let r ← $ᵗ K
        let c ← $ᵗ K
        let i ← $ᵗ (Fin 2)
        pure (⟨fun _ => r, ⟨c, ⟨r + c * w, ⟨i, ⟨⟩⟩⟩⟩⟩ : OracleTranscript (blindSpec K))) := by
  simp only [jointRun, blindedOpening, jointRunAux_sendOracle, jointRunAux_send,
    jointRunAux_challenge, jointRunAux_finish, jointRunAux_proverUpdate, liftUnif_pure,
    simulateQ_pure, pure_bind, simulateQ_bind, map_bind, map_pure, bind_assoc,
    simulateQ_liftUnif, simulateQ_liftChalOracle, simulateQ_liftChalMessage,
    simulateQ_liftChalChallenge, simulateQ_drawRootChal, bind_map_left]

end Choreo.UniformLiftsTests

/-! ### 2. Axiom checks -/

run_cmd do
  for decl in [``Interactive.Choreo.simulateQ_liftUnifImpl,
      ``Interactive.Choreo.simulateQ_liftUnif,
      ``Interactive.Choreo.simulateQ_liftChalChild,
      ``Interactive.Choreo.simulateQ_liftChalOracle,
      ``Interactive.Choreo.simulateQ_liftChalMessage,
      ``Interactive.Choreo.simulateQ_liftChalChallenge,
      ``Interactive.Choreo.simulateQ_drawRootChal,
      ``Choreo.UniformLiftsTests.honestTranscript_blindedOpening] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
