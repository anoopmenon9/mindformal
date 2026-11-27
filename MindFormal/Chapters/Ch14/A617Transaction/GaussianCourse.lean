import MindTag
import MindFormal.Tools.A617Transaction.EnteringCovariance
set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory ProbabilityTheory HeldGaussian A617Market
open scoped BigOperators NNReal

/-- TX1.8 evaluates the held linear III filter from the original joint
Brownian sources. Arbitrary signed content/element weights include the
good-minus-money read. The entering bank is jointly Gaussian and measurable
at entry, so independence from future original innovations is a conclusion.
The separate covariance contraction retains every entering cross term.
The held deterministic structural read supplies the activity offset. -/
@[clause "17.10" 26]
theorem result_17_10_26_L619 {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    {N : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {B : A × Fin N → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (C : Fin N → ℝ) (ell : A → Fin N → ℝ) (eta tau sigma delivery : A → ℝ)
    (hC : ∑ i, C i ^ 2 ≠ 0) (hg : ∀ a, 0 < eta a * (∑ i, C i ^ 2) / tau a)
    (v0 : Ω → (A × Fin N) → ℝ) (h0 : Measurable[ℱ 0] v0)
    (hv : HasGaussianLaw v0 μ) (dx : ℝ) :
    let P := fun a ↦ patternProjection C (ell a)
    let Q := fun a ↦ ell a-P a
    let f := fun p : A × Fin N ↦ allocationLoading (hg p.1) H (sigma p.1) (P p.1) (Q p.1) p.2
    let Z := allocationEnteringRead C ell eta tau H ∘ v0
    let c := fun p : A × Fin N ↦ ell p.1 p.2-
      (1-Real.exp (-(eta p.1*(∑ i, C i^2)/tau p.1)*H))*P p.1 p.2
    let V := ∑ a, sigma a^2*((H:ℝ)*(∑ i, Q a i^2)+
      ((1-Real.exp (-2*(eta a*(∑ i, C i^2)/tau a)*H))/
        (2*(eta a*(∑ i, C i^2)/tau a)))*(∑ i, P a i^2))
    let d := dx+allocationMean C ell (fun _ _ ↦ 0) eta tau delivery H
    let m := d+∫ ω, Z ω ∂μ
    let s2 := Var[Z; μ]+V
    let X := fun ω ↦ d+Z ω+ItoFiltration.itoVec hB H
      (fun p ↦ ItoFiltration.deterministicLp H (f p)) ω
    IndepFun Z (ItoFiltration.itoVec hB H (fun p ↦ ItoFiltration.deterministicLp H (f p))) μ ∧
    HasLaw X (gaussianReal m s2.toNNReal) μ ∧ (∫ ω, X ω ∂μ)=m ∧ Var[X; μ]=s2 ∧
    Var[Z; μ]=(∑ i, ∑ j, c i*c j*cov[fun ω ↦ v0 ω i,fun ω ↦ v0 ω j; μ]) ∧
    (0 < s2 → μ.real {ω | 0 < X ω}=normalCDF (m/Real.sqrt s2)) ∧
    (s2=0 → ∀ tie : Bool, μ.real {ω | 0 < X ω ∨ (X ω=0 ∧ tie=true)}=
      if 0 < m ∨ (m=0 ∧ tie=true) then 1 else 0) := by
  intro P Q f Z c V d m s2 X
  have hz : Z=fun ω ↦ ∑ p, c p*v0 ω p := by
    funext ω
    simp [Z,allocationEnteringRead,c,P]
  have hi := gaussian_allocation_initial hB H C ell eta tau sigma hC hg v0 h0 hv d
  change IndepFun Z _ μ ∧ HasLaw X _ μ ∧ Var[X; μ]=s2 at hi
  have hV : 0 ≤ V := by
    have he : (∑ p, ‖f p‖^2)=V := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ ↦ allocation_loading_energy (hg a) H
        (sigma a) (P a) (Q a) (pattern_projection_orthogonal C (ell a) hC)
    exact he ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs : 0 ≤ s2 := add_nonneg (variance_nonneg Z μ) hV
  have hl : HasLaw X (gaussianReal m s2.toNNReal) μ := by
    simpa only [m,s2,Real.toNNReal_add (variance_nonneg Z μ) hV] using hi.2.1
  refine ⟨hi.1,hl,hl.integral_eq.trans integral_id_gaussianReal,hi.2.2,?_,?_,?_⟩
  · rw [hz]
    exact (entering_covariance v0 hv c).2
  · intro hp
    simpa only [Real.coe_toNNReal _ hs] using
      gaussian_positive_chance hl (ne_of_gt (Real.toNNReal_pos.mpr hp))
  · intro hzero tie
    rw [hzero,Real.toNNReal_zero,gaussianReal_zero_var] at hl
    let S : Set ℝ := {z | 0 < z ∨ (z=0 ∧ tie=true)}
    have hS : MeasurableSet S := by
      change MeasurableSet ({z : ℝ | 0 < z} ∪ ({z : ℝ | z=0} ∩ {z : ℝ | tie=true}))
      refine (measurableSet_lt measurable_const measurable_id).union
        ((measurableSet_eq_fun measurable_id measurable_const).inter ?_)
      by_cases ht : tie=true <;> simp [ht]
    have he := hl.measureReal_eq hS
    change μ.real {ω | 0 < X ω ∨ (X ω=0 ∧ tie=true)}=(Measure.dirac m).real S at he
    rw [he]
    by_cases hp : 0 < m ∨ (m=0 ∧ tie=true)
    · simp [Measure.real,Measure.dirac_apply' _ hS,S,Set.indicator,hp]
    · simp [Measure.real,Measure.dirac_apply' _ hS,S,Set.indicator,hp]

end
end MindFormal.A617Transaction
