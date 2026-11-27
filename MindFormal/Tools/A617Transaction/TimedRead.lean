import MindFormal.Tools.A617Transaction.ReadProcess
import MindFormal.Tools.StieltjesTimeIntegral
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq
variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}
local instance (priority := 2000) : DecidableEq (Unit ⊕ I) := Classical.decEq _

def clockState (H : ℝ≥0) (X : ℝ≥0 → Ω → I → ℝ) (t : ℝ≥0) (ω : Ω) : Unit ⊕ I → ℝ :=
  Sum.elim (fun _ ↦ (min t H:ℝ≥0)) (X t ω)
def clockFV (H : ℝ≥0) (A : I → ℝ≥0 → Ω → ℝ) : Unit ⊕ I → ℝ≥0 → Ω → ℝ :=
  Sum.elim (fun _ t _ ↦ (min t H:ℝ≥0)) A
def clockRow (H : ℝ≥0) (f : I → OriginalRow ℱ μ H J) : Unit ⊕ I → OriginalRow ℱ μ H J :=
  Sum.elim (fun _ ↦ 0) f

omit [Fintype I] in
theorem clockState_adapted [Finite I] (H : ℝ≥0) {X : ℝ≥0 → Ω → I → ℝ}
    (ha : StronglyAdapted ℱ X) : StronglyAdapted ℱ (clockState H X) := by
  let := Fintype.ofFinite I
  intro t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro c
  cases c with
  | inl _ => exact measurable_const
  | inr i => exact (measurable_pi_apply i).comp (ha t).measurable

omit mΩ [Fintype I] in
theorem clockState_continuous (H : ℝ≥0) {X : ℝ≥0 → Ω → I → ℝ}
    (hc : ∀ ω, Continuous fun t ↦ X t ω) :
    ∀ ω, Continuous fun t ↦ clockState H X t ω := by
  intro ω
  apply continuous_pi
  intro c
  cases c with
  | inl _ => exact NNReal.continuous_coe.comp (continuous_id.min continuous_const)
  | inr i => exact (continuous_apply i).comp (hc ω)

/-- Adjoining the deterministic clock gives the actual time-dependent
Itô formula. The clock contributes its time-derivative Stieltjes integral;
its original innovation row is zero. Spatial original covariances and
physical floor variation are retained without a diagonal simplification. -/
theorem timed_read_ito (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    {F : ((Unit ⊕ I) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (f : I → OriginalRow ℱ μ H J) (c : Ω → I → ℝ)
    (A : I → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → I → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ t i, X t ω i=c ω i+A i t ω+rowCont hB H (f i) t ω)
    (hc : Measurable c) (ha : StronglyAdapted ℱ X)
    (hAc : ∀ i ω, Continuous fun t ↦ A i t ω)
    (hAm : ∀ i t, Measurable (A i t))
    (hAv : ∀ i, ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ A i t ω) (Icc 0 H))
    (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    {C : ℝ} (hC : ∀ i t ω, |stateFirst F (clockState H X t ω) i| ≤ C)
    (T : ℝ≥0) (hTH : T ≤ H) :
    ∀ᵐ ω ∂μ, readFinitePart hB H hF
      (continuousPredictable (clockState_adapted H ha) (clockState_continuous H hXc))
      hC (clockRow H f) T ω=
      finiteStieltjes F (fun t ↦ clockState H X (min t T) ω)
        (fun t i ↦ clockFV H A i (min t T) ω) T+
      (1/2:ℝ)*finiteCovarianceTerm F T (fun i ↦ horizonRow hTH (clockRow H f i))
        (fun t ω ↦ clockState H X (min t T) ω) ω := by
  apply readFinitePart_ito hB H hF (clockRow H f) (fun ω ↦ Sum.elim (fun _ ↦ 0) (c ω))
    (clockFV H A) (clockState H X)
  · filter_upwards [hX,rowCont_loading_zero hB H] with ω he hz t i
    cases i with
    | inl _ => simp only [clockState,clockFV,clockRow,Sum.elim_inl,hz,zero_add,add_zero]
    | inr i => exact he t i
  · apply Measurable.of_eval
    intro i
    cases i with
    | inl _ => exact measurable_const
    | inr i => exact (measurable_pi_apply i).comp hc
  · exact clockState_adapted H ha
  · intro i ω
    cases i with
    | inl _ => exact NNReal.continuous_coe.comp (continuous_id.min continuous_const)
    | inr i => exact hAc i ω
  · intro i t
    cases i with
    | inl _ => exact measurable_const
    | inr i => exact hAm i t
  · intro i
    cases i with
    | inl _ =>
      apply Filter.Eventually.of_forall
      intro ω
      exact (show MonotoneOn (fun t : ℝ≥0 ↦ (min t H:ℝ≥0).toReal) (Icc 0 H) from
        fun _ _ _ _ h ↦ min_le_min_right H h).boundedVariationOn
          (C := (H:ℝ)) (fun t _ ↦ by
            change |((min t H:ℝ≥0):ℝ)| ≤ (H:ℝ)
            rw [abs_of_nonneg (min t H).coe_nonneg]
            exact_mod_cast min_le_right t H)
    | inr i => exact hAv i
  · exact clockState_continuous H hXc

/-- The clock-coordinate term is displayed separately, so a moving read
instrument cannot silently lose its time derivative. -/
theorem timed_stieltjes_split (H : ℝ≥0) (F : ((Unit ⊕ I) → ℝ) → ℝ)
    (X : ℝ≥0 → Unit ⊕ I → ℝ) (A : I → ℝ≥0 → ℝ) (T : ℝ≥0) :
    finiteStieltjes F X (fun t ↦ Sum.elim (fun _ ↦ (min t H:ℝ≥0)) (fun i ↦ A i t)) T=
      StieltjesParts.localIntegral T (fun t ↦ (min t H:ℝ≥0))
        (fun t ↦ stateFirst F (X t) (Sum.inl ()))+
      ∑ i, StieltjesParts.localIntegral T (A i) (fun t ↦ stateFirst F (X t) (Sum.inr i)) := by
  simp only [finiteStieltjes,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]

theorem clock_integral {H T : ℝ≥0} (hTH : T ≤ H) (g : ℝ≥0 → ℝ)
    (hg : ContinuousOn g (Icc 0 T)) :
    StieltjesParts.localIntegral T (fun t ↦ (min t H:ℝ≥0)) g=
      ∫ x in (0:ℝ)..(T:ℝ), g x.toNNReal := by
  rw [StieltjesParts.localIntegral_congr T g
    (show EqOn (fun t : ℝ≥0 ↦ ((min t H:ℝ≥0):ℝ)) (fun t ↦ (t:ℝ)) (Icc 0 T) from
      fun t ht ↦ congrArg NNReal.toReal (min_eq_left (ht.2.trans hTH)))]
  simpa only [mul_one] using
    StieltjesParts.localIntegral_eq_intervalIntegral_of_hasDerivAt T
      (fun x : ℝ ↦ x) (fun _ ↦ 1) g continuousOn_const
      (fun x _ ↦ hasDerivAt_id x) hg

end
end MindFormal.A617Transaction
