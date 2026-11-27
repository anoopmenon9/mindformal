import MindFormal.Tools.A699Shared.IndependentCount
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable Classical.decEq

variable {I Ω : Type*} [Fintype I]

theorem countEvent_mono {E F : I → Set Ω} (h : ∀ i, E i ⊆ F i) (m : ℕ) :
    countEvent E m ⊆ countEvent F m := by
  intro ω hω
  exact hω.trans (Finset.card_le_card (by
    intro i hi
    simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h i hi))

theorem countEvent_count {E : I → Set Ω} {m n : ℕ} (h : m ≤ n) :
    countEvent E n ⊆ countEvent E m := fun _ hω ↦ h.trans hω

def uniformUnit : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniformUnit :=
  ⟨by simp [uniformUnit, Real.volume_Icc]⟩

def uniformTrials (I : Type*) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi fun _ ↦ uniformUnit

instance : IsProbabilityMeasure (uniformTrials I) := by
  unfold uniformTrials
  infer_instance

def uniformSuccess (p : I → ℝ) (i : I) : Set (I → ℝ) :=
  {x | x i ≤ p i}

omit [Fintype I] in
theorem uniformSuccess_measurable (p : I → ℝ) (i : I) :
    MeasurableSet (uniformSuccess p i) := measurableSet_le (measurable_pi_apply i) measurable_const

theorem uniformSuccess_independent (p : I → ℝ) :
    iIndepSet (uniformSuccess p) (uniformTrials I) := by
  apply (iIndepSet_iff_meas_biInter (uniformSuccess_measurable p)).mpr
  intro s
  exact (iIndepFun_pi (μ := fun _ : I ↦ uniformUnit) (X := fun _ ↦ id)
    (fun _ ↦ aemeasurable_id)).measure_inter_preimage_eq_mul s
      (sets := fun i ↦ Iic (p i)) (fun _ _ ↦ measurableSet_Iic)

theorem uniformSuccess_probability (p : I → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (i : I) :
    (uniformTrials I).real (uniformSuccess p i) = p i := by
  have he : Iic (p i) ∩ Icc (0 : ℝ) 1 = Icc 0 (p i) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · exact fun h ↦ ⟨h.2.1, h.1⟩
    · exact fun h ↦ ⟨h.2, h.1, h.2.trans (hp i).2⟩
  change (uniformTrials I).real ((Function.eval i) ⁻¹' Iic (p i)) = p i
  unfold uniformTrials
  rw [(measurePreserving_eval (fun _ : I ↦ uniformUnit) i).measureReal_preimage
    measurableSet_Iic.nullMeasurableSet]
  simp only [measureReal_def, uniformUnit, Measure.restrict_apply measurableSet_Iic,
    he, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (hp i).1]

theorem uniformCount_probability (p : I → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    (uniformTrials I).real (countEvent (uniformSuccess p) m) = poissonBinomial p m := by
  rw [independent_count _ _ (uniformSuccess_measurable p) (uniformSuccess_independent p)]
  simp only [uniformSuccess_probability p hp]

/-- Monotonicity is proved by a common uniform-source coupling; it does
not assume independent events for the interacting native learner. -/
theorem poissonBinomial_mono {p q : I → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (hpq : ∀ i, p i ≤ q i) (m : ℕ) : poissonBinomial p m ≤ poissonBinomial q m := by
  rw [← uniformCount_probability p hp m, ← uniformCount_probability q hq m]
  apply measureReal_mono (countEvent_mono (fun i x hx ↦ hx.trans (hpq i)) m)

theorem poissonBinomial_count {p : I → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    {m n : ℕ} (hmn : m ≤ n) : poissonBinomial p n ≤ poissonBinomial p m := by
  rw [← uniformCount_probability p hp n, ← uniformCount_probability p hp m]
  exact measureReal_mono (countEvent_count hmn)

theorem poissonBinomial_bounds {p : I → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    poissonBinomial p m ∈ Icc (0 : ℝ) 1 := by
  rw [← uniformCount_probability p hp m]
  exact ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩

theorem poissonBinomial_positive {p : I → ℝ} (hp : ∀ i, p i ∈ Ioc (0 : ℝ) 1)
    {m : ℕ} (hm : m ≤ Fintype.card I) : 0 < poissonBinomial p m := by
  have hprod : 0 < ∏ i, p i := Finset.prod_pos (fun i _ ↦ (hp i).1)
  refine lt_of_lt_of_le hprod ?_
  have h := measureReal_mono (μ := uniformTrials I)
    (show eventPattern (uniformSuccess p) Finset.univ ⊆ countEvent (uniformSuccess p) m from by
      intro ω hω
      rw [eventPattern_eq] at hω
      change m ≤ (successes _ ω).card
      rw [hω, Finset.card_univ]
      exact hm)
  rw [independent_pattern _ _ (uniformSuccess_measurable p) (uniformSuccess_independent p),
    uniformCount_probability p (fun i ↦ ⟨(hp i).1.le, (hp i).2⟩)] at h
  simpa [uniformSuccess_probability p (fun i ↦ ⟨(hp i).1.le, (hp i).2⟩)] using h

end
end MindFormal.A699Shared
