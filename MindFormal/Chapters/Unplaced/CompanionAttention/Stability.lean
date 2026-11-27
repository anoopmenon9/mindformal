/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Equations.CompanionAttention.Held
import MindFormal.Tools.CompanionAttention.HeldBoundary

/-! The full drift boundary in the named held identity-response subclass. -/

namespace MindFormal.CompanionAttention
noncomputable section

/-- 04.12.1: at the printed eligible equilibrium of the one-content,
one-trace, one-horizon subclass, the full I--III/D4 linearization is the
displayed matrix, including every value coordinate. Below
p(w+γ+sw')=1 all its eigenvalues have negative real part. This is a
drift calculation; positive-noise departure and moment bounds are separate. -/
@[clause "04.12" 1]
theorem result_04_12_1 {n J} [Fintype J] (P : HeldParameters n)
    (I : EquationInstance 1 n Unit Unit J)
    (bind : HeldBinding P I) {s w : ℝ} (H : HeldPoint P s w)
    (hloop : heldSlope P s w * (w + P.γ + s * heldWPrime P s) < 1) :
    (∀ v : HeldState n,
      HasDerivAt (fun t : ℝ ↦ heldRead (assembledDrift I.drift 0 1
        (heldEmbed (heldEquilibrium s w + t • v))))
        ((heldFullMatrix P s w).mulVec v) 0) ∧
    ∀ z : ℂ, Module.End.HasEigenvalue
      (((heldFullMatrix P s w).map (fun x : ℝ ↦ (x : ℂ))).toLin') z → z.re < 0 := by
  exact ⟨fun v ↦ held_assembled_linearization bind H.s_pos H.input_pos H.den_ne
    H.target H.relation_equation v, held_subcritical H hloop⟩

/-- 04.12.2: above the same loop boundary the complete held drift,
with both signed II terms and its identity-response III block, has a
strictly positive real eigenvalue. Its Jacobian is derived from the
assembled coefficients, rather than assumed as a successful matrix. -/
@[clause "04.12" 2]
theorem result_04_12_2 {n J} [Fintype J] (P : HeldParameters n)
    (I : EquationInstance 1 n Unit Unit J)
    (bind : HeldBinding P I) {s w : ℝ} (H : HeldPoint P s w)
    (hloop : 1 < heldSlope P s w * (w + P.γ + s * heldWPrime P s)) :
    (∀ v : HeldState n,
      HasDerivAt (fun t : ℝ ↦ heldRead (assembledDrift I.drift 0 1
        (heldEmbed (heldEquilibrium s w + t • v))))
        ((heldFullMatrix P s w).mulVec v) 0) ∧
    ∃ r : ℝ, 0 < r ∧ Module.End.HasEigenvalue
      (((heldFullMatrix P s w).map (fun x : ℝ ↦ (x : ℂ))).toLin') (r : ℂ) := by
  exact ⟨fun v ↦ held_assembled_linearization bind H.s_pos H.input_pos H.den_ne
    H.target H.relation_equation v, held_supercritical H hloop⟩

end
end MindFormal.CompanionAttention
