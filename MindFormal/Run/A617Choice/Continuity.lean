import MindFormal.Run.CountableContinuationRepair.CommonBattery
import MindFormal.Equations.TargetLipschitz
import MindFormal.Tools.A617Choice.Continuity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators

theorem target_read_continuous {C : Type*} [Fintype C]
    {σ χ : ℝ} (hσ : 0 < σ) (_hχ : 0 < χ) (g : ℝ)
    (z : ℝ → C → ℝ) (hz : Continuous z) (hn : ∀ p i, 0 ≤ z p i) (i : C) :
    Continuous (fun p ↦ normalizedTarget σ g (z p) i / χ) := by
  have hp : Continuous (fun p ↦ pool σ (z p)) := by
    unfold pool
    fun_prop
  have hi : Continuous (fun p ↦ z p i) := (continuous_apply i).comp hz
  exact (((hi.div hp (fun p ↦ ne_of_gt (pool_pos σ (z p) hσ (hn p)))).sub
    continuous_const).max continuous_const).div_const χ

theorem target_read_bound {C : Type*} [Fintype C]
    {σ χ g L p q : ℝ} (hσ : 0 < σ) (hχ : 0 < χ)
    (z : ℝ → C → ℝ) (hn : ∀ r i, 0 ≤ z r i)
    (hz : ∀ i, |z p i - z q i| ≤ L * |p - q|) (i : C) :
    |normalizedTarget σ g (z p) i / χ - normalizedTarget σ g (z q) i / χ| ≤
      Fintype.card C * L * |p - q| / (χ * σ) := by
  rw [ ← sub_div, abs_div, abs_of_pos hχ]
  have hs : (∑ j, |z p j - z q j|) ≤ Fintype.card C * (L * |p - q|) := by
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hz j)
  have hh := (normalizedTarget_lipschitz (g := g) hσ (z p) (z q) (hn p) (hn q) i).trans
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / σ))
  apply (div_le_div_of_nonneg_right hh hχ.le).trans_eq
  ring

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The printed DW3.3 coupling data. The writer is the complete actual
writer, evaluated with its native input and mode. The L1 discrepancy pays
input, pulse, event and returned-input changes. Common innovations are
identified on the original rows, rather than differentiated or set to zero. -/
structure NativeContinuityData
    (E₀ E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) where
  stream : Set Ω
  stop : Ω → ℝ≥0
  (L initialError JH : ℝ)
  L_nonneg : 0 ≤ L
  E_nonneg : 0 ≤ initialError
  J_nonneg : 0 ≤ JH
  error : Ω → ℝ → ℝ
  integrable : ∀ ω ∈ stream, IntervalIntegrable (error ω) volume 0 H
  budget : ∀ ω ∈ stream, ∀ t : HorizonTime H,
    (∫ s in (0 : ℝ)..(t : ℝ), error ω s) ≤ JH
  initial : ∀ ω ∈ stream,
    ‖E₀.observed.path a 0 ω - E₁.observed.path a 0 ω‖ ≤ initialError
  range : E₀.normal.range a = E₁.normal.range a
  innovation : ∀ ω ∈ stream, ∀ t c,
    CountableScopeRepair.CompleteProjection.coordinateInnovation E₀ a c t ω =
      CountableScopeRepair.CompleteProjection.coordinateInnovation E₁ a c t ω
  writer : ∀ ω ∈ stream, ∀ t : HorizonTime H, (⟨t, t.property.1⟩ : ℝ≥0) ≤ stop ω →
    ‖nativeWriter E₀ a ω t - nativeWriter E₁ a ω t‖ ≤
      L * ‖E₀.observed.path a ⟨t, t.property.1⟩ ω -
        E₁.observed.path a ⟨t, t.property.1⟩ ω‖ + error ω t

theorem native_continuity
    (E₀ E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (D : NativeContinuityData E₀ E₁ a H) :
    ∀ᵐ ω ∂μ, ω ∈ D.stream → ∀ t : ℝ≥0, t ≤ H → t ≤ D.stop ω →
      ‖E₀.observed.path a t ω - E₁.observed.path a t ω‖ ≤
        2 * (D.initialError + D.JH) * Real.exp (2 * D.L * (H : ℝ)) := by
  filter_upwards [native_realization (E := E₀) (a := a) (H := H),
    native_realization (E := E₁) (a := a) (H := H)] with ω hr₀ hr₁ hω t ht hstop
  let R₀ := Classical.choice hr₀
  let R₁ := Classical.choice hr₁
  let x := onHorizon (H := H) (nativePath E₀ a ω)
  let y := onHorizon (H := H) (nativePath E₁ a ω)
  have hdriver : R₀.driver = R₁.driver := by
    ext s c
    rw [R₀.innovation, R₁.innovation]
    exact D.innovation ω hω _ c
  let q : NormalPath H.coe_nonneg (E₀.normal.range a).lower
      (E₀.normal.range a).upper y := {
    lower := R₁.normal.lower
    upper := R₁.normal.upper
    lower_mono := R₁.normal.lower_mono
    upper_mono := R₁.normal.upper_mono
    lower_zero := R₁.normal.lower_zero
    upper_zero := R₁.normal.upper_zero
    lower_range := by simpa only [D.range] using R₁.normal.lower_range
    upper_range := by simpa only [D.range] using R₁.normal.upper_range
    lower_absent := by simpa only [D.range] using R₁.normal.lower_absent
    upper_absent := by simpa only [D.range] using R₁.normal.upper_absent
    lower_support := by simpa only [D.range] using R₁.normal.lower_support
    upper_support := by simpa only [D.range] using R₁.normal.upper_support }
  let T : HorizonTime H := ⟨t, t.coe_nonneg, by exact_mod_cast ht⟩
  have hh := normal_corridor_prefix H.coe_nonneg
    (E₀.normal.range a).lower (E₀.normal.range a).upper
    (nativeWriter E₀ a ω) (nativeWriter E₁ a ω) R₀.integrable R₁.integrable
    (E₀.observed.path a 0 ω) (E₁.observed.path a 0 ω) R₀.driver R₁.driver
    x y R₀.normal q R₀.equation R₁.equation D.E_nonneg (le_rfl : (0 : ℝ) ≤ 0)
    D.L_nonneg D.J_nonneg (D.initial ω hω) T
    (by intro s _; rw [hdriver, sub_self, norm_zero]) (D.error ω)
    (D.integrable ω hω) (D.budget ω hω) (by
      intro s hs
      exact D.writer ω hω s ((show (⟨s, s.property.1⟩ : ℝ≥0) ≤ t from hs).trans hstop))
    T le_rfl
  change ‖E₀.observed.path a t ω - E₁.observed.path a t ω‖ ≤ _ at hh
  simp only [add_zero] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg D.E_nonneg D.J_nonneg))
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ H from ht)
    (mul_nonneg (by norm_num) D.L_nonneg)

end
end MindFormal.A617Choice
