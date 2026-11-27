/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Example.A1608PoolSharpness.InitialPool

set_option linter.style.header false

namespace MindFormal.A1608PoolSharpness
noncomputable section

open MeasureTheory

/-- P2.2.3, Theorem 7 sharpness. Every count allowed by the finite carrier and
the strict pool budget is attained at time zero of an admitted native run.
On the selected set the causal sensed input and the actual ReLU support both
equal the floor times the desired share divided by the budget deficit. Zero
initial relations and traces and blank native clocks give that support on the
constructed path with the original positive activity, relation and value
loadings and zero trace rows. The full pool gives share `need + g` and settling
level `need` on the selection, with zero settling level elsewhere. The exact
count is a statement about initial settling levels. -/
@[clause "P2.2" 3]
theorem result_P2_2_3_L1608 (N nTest : ℕ) (σ g need : ℝ)
    (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1) (hneed : 0 < need)
    (hcount : nTest ≤ N) (hbudget : (nTest : ℝ) * (need + g) < 1) :
    ∃ (selected : Finset (Fin N))
      (I : EquationInstance N 2 Unit Unit (PageFamily.Coord N))
      (A : InstanceAdmission I) (Q : ConstantInstanceNoise I)
      (W : ConstructedWorld I (ground N)) (X : EquationStart (ground N) N 2 Unit Unit),
      let s := need + g
      let u : Fin N → ℝ := fun i ↦ if i ∈ selected then σ * s / (1 - (nTest : ℝ) * s) else 0
      let S :=
        (admittedConstantData I A Q (ground N) (ground_complete N) W X).toPhysicalBrownianData
      selected.card = nTest ∧ I.activity.σ = σ ∧ I.activity.g = g ∧ I.sensed = Finset.univ ∧
      (∀ z, I.transform.ψ z = max z 0) ∧
      (∃ d : ℝ, 0 < d ∧ ∀ input q v, I.drive input q v = input + d * q) ∧
      (∀ t h ω, W.world t h ω = u) ∧ S.EvaluatedCompleteRun ∧
      (∀ z,
        (∀ i, 0 < I.amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
        (∀ i j, 0 < I.amplitude z (.inl (i, j)) (.inl (i, j))) ∧
        (∀ i b t, 0 < I.amplitude z (.inr (.inr (.inl (i, b, t))))
          (.inr (.inr (.inl (i, b, t))))) ∧
        (∀ i l j, I.amplitude z (.inr (.inr (.inr (i, l)))) j = 0)) ∧
      (∀ᵐ ω ∂(ground N).μ,
        let R := S.globalData ω
        let J := R.J 0
        R.state 0 = 0 ∧ R.input 0 = u ∧
        (∀ c i, R.reads.guards c (R.realPath 0) i < 0) ∧
        (∀ c k, ((R.native 0 c).search k).event = none) ∧ R.pulse 0 = 0 ∧ J = u ∧
        pool σ J = σ / (1 - (nTest : ℝ) * s) ∧
        (∀ i ∈ selected, J i / pool σ J = s) ∧
        (∀ i, normalizedTarget σ g J i = if i ∈ selected then need else 0) ∧
        (Finset.univ.filter fun i ↦ need ≤ normalizedTarget σ g J i) = selected ∧
        (Finset.univ.filter fun i ↦ need ≤ normalizedTarget σ g J i).card = nTest) := by
  let selected := (Finset.univ : Finset (Fin nTest)).map (Fin.castLEEmb hcount)
  have hselected : selected.card = nTest := by
    simp [selected]
  let P := page N σ g hσ hg hg1
  let s := need + g
  let u := selectedInput selected (σ * s / (1 - (nTest : ℝ) * s))
  have hu : 0 ≤ u := selectedInput_nonnegative selected
    (div_pos (mul_pos hσ (add_pos hneed hg)) (sub_pos.mpr hbudget)).le
  refine ⟨selected, mind P, admission P, constantNoise P, constantWorld P u hu, zeroStart N,
    hselected, rfl, rfl, rfl, fun _ ↦ rfl, ⟨P.a, P.a_pos, fun _ _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl,
    admitted_complete_run _ _ _ _ (ground_complete N) _ _, ?_, ?_⟩
  · intro z
    obtain ⟨hx, hW, hv⟩ := PageFamily.noise_positive P z
    exact ⟨hx, hW, hv, (admission P).trace_noise_zero z⟩
  · filter_upwards [initial_snapshot hσ hg hg1 u hu] with ω hω
    obtain ⟨hstate, hinput, hguard, hblank, hpulse, hJ⟩ := hω
    refine ⟨hstate, hinput, hguard, hblank, hpulse, hJ, ?_⟩
    unfold runData at hJ
    rw [hJ]
    exact selected_pool selected hselected hσ hg hneed hbudget

end
end MindFormal.A1608PoolSharpness
