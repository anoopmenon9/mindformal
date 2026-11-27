import MindFormal.Tools.A640Standards.BinaryCoupling
import Mathlib.Probability.HasLaw

set_option linter.style.header false

namespace MindFormal.A640Standards.PreparedLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory
attribute [local instance] Classical.propDecidable

def sign (z : ℝ) : Bool := decide (0<z)
def cell (a : Bool) : Set ℝ := sign ⁻¹' {a}

theorem sign_measurable : Measurable sign := by
  have he : sign = (fun x : ℝ ↦ if 0 < x then true else false) := by
    funext x
    by_cases h : 0 < x <;> simp [sign, h]
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

theorem diagonal_measurable : Measurable (fun x : ℝ ↦ (x,x)) :=
  measurable_id.prodMk measurable_id

def mixture (ρ : Measure ℝ) (z : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1-z) • ρ.prod ρ + ENNReal.ofReal z • ρ.map (fun x ↦ (x,x))

theorem mixture_probability (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {z : ℝ} (hz : z ∈ Icc 0 1) : IsProbabilityMeasure (mixture ρ z) := by
  constructor
  simp only [mixture,Measure.add_apply,Measure.smul_apply,
    Measure.map_apply diagonal_measurable MeasurableSet.univ,
    preimage_univ,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hz.2) hz.1]
  norm_num

theorem mixture_real (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {z : ℝ} (hz : z ∈ Icc 0 1) (s : Set (ℝ × ℝ)) :
    (mixture ρ z).real s=(1-z)*(ρ.prod ρ).real s+
      z*(ρ.map (fun x ↦ (x,x))).real s := by
  unfold mixture
  rw [measureReal_add_apply (by simp [Measure.smul_apply,smul_eq_mul,ENNReal.mul_ne_top])
    (by simp [Measure.smul_apply,smul_eq_mul,ENNReal.mul_ne_top])]
  simp only [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hz.2),ENNReal.toReal_ofReal hz.1]

/-- This is a mixture of entering preparations on one unchanged instance
and future loading. Its complete one-copy preparation marginals are fixed. -/
theorem marginals (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {z : ℝ} (hz : z ∈ Icc 0 1) (s : Set ℝ) (hs : MeasurableSet s) :
    (mixture ρ z).real (Prod.fst ⁻¹' s)=ρ.real s ∧
      (mixture ρ z).real (Prod.snd ⁻¹' s)=ρ.real s := by
  have hd : (ρ.map (fun x ↦ (x,x))).real (Prod.fst ⁻¹' s)=ρ.real s := by
    rw [map_measureReal_apply diagonal_measurable (hs.preimage measurable_fst)]
    rfl
  have hd' : (ρ.map (fun x ↦ (x,x))).real (Prod.snd ⁻¹' s)=ρ.real s := by
    rw [map_measureReal_apply diagonal_measurable (hs.preimage measurable_snd)]
    rfl
  have hp : (ρ.prod ρ).real (Prod.fst ⁻¹' s)=ρ.real s := by
    rw [show Prod.fst ⁻¹' s=s ×ˢ univ from by ext x; simp,
      measureReal_prod_prod,probReal_univ,mul_one]
  have hp' : (ρ.prod ρ).real (Prod.snd ⁻¹' s)=ρ.real s := by
    rw [show Prod.snd ⁻¹' s=univ ×ˢ s from by ext x; simp,
      measureReal_prod_prod,probReal_univ,one_mul]
  rw [mixture_real ρ hz,mixture_real ρ hz,hp,hp',hd,hd']
  constructor <;> ring

theorem sign_cell (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {p : ℝ}
    (hp : ρ.real (Ioi 0) = p) (a : Bool) : ρ.real (cell a)=BinaryCoupling.marginal p a := by
  have ht : cell true=Ioi 0 := by ext x; simp [cell,sign]
  have hf : cell false=(Ioi 0)ᶜ := by ext x; simp [cell,sign]
  cases a
  · rw [hf,BinaryCoupling.marginal]
    simp only [Bool.false_eq_true,ite_false]
    have := probReal_add_probReal_compl (μ:=ρ) (s:=Ioi 0) measurableSet_Ioi
    linarith
  · simpa only [ht,BinaryCoupling.marginal,ite_true] using hp

/-- Push the actual joint seed preparation through the derived release
decision. Independence and identity refer to preparations, not answers. -/
theorem sign_joint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {p z : ℝ}
    (hp : ρ.real (Ioi 0) = p) (hz : z ∈ Icc 0 1) (a b : Bool) :
    (mixture ρ z).real {x | (sign x.1,sign x.2)=(a,b)}=BinaryCoupling.joint p z (a,b) := by
  have hs : {x : ℝ × ℝ | (sign x.1,sign x.2)=(a,b)}=cell a ×ˢ cell b := by
    ext x; simp [cell,Prod.mk.injEq]
  rw [hs,mixture_real ρ hz,measureReal_prod_prod,sign_cell ρ hp a,sign_cell ρ hp b]
  have hd : (ρ.map (fun x ↦ (x,x))).real (cell a ×ˢ cell b)=
      if a=b then BinaryCoupling.marginal p a else 0 := by
    rw [map_measureReal_apply diagonal_measurable
      (show MeasurableSet (cell a ×ˢ cell b) from
        (sign_measurable (measurableSet_singleton a)).prod
          (sign_measurable (measurableSet_singleton b)))]
    by_cases hab : a=b
    · subst b
      rw [ite_eq_left rfl]
      have he : (fun x : ℝ ↦ (x,x)) ⁻¹' (cell a ×ˢ cell a) = cell a := by
        ext x; simp [cell]
      rw [he]
      exact sign_cell ρ hp a
    · rw [ite_eq_right hab]
      have he : (fun x : ℝ ↦ (x,x)) ⁻¹' (cell a ×ˢ cell b)=∅ := by
        ext x
        simp only [mem_preimage,mem_prod,cell,mem_singleton_iff,mem_empty_iff_false,iff_false]
        rintro ⟨ha,hb⟩
        exact hab (ha.symm.trans hb)
      rw [he,measureReal_empty]
  rw [hd]
  rfl

end
end MindFormal.A640Standards.PreparedLaw
