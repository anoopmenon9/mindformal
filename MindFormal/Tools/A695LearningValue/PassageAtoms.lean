import MindFormal.Tools.Skorokhod
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Function

/-- A strictly increasing additive direction strictly raises reflection
at every positive time where the lower reflected path is positive. -/
theorem reflection_strict_shift {H : ℝ} (f g : C(HorizonTime H, ℝ))
    (h : HorizonTime H → ℝ) (hinc : StrictMono h)
    (hpos : ∀ t : HorizonTime H, 0 < (t : ℝ) → 0 < h t)
    (heq : ∀ t,g t=f t+h t) (t : HorizonTime H)
    (ht : 0 < (t : ℝ)) (hf : 0 < floorReflection f t) :
    floorReflection f t < floorReflection g t := by
  have hg0 := (floorReflection_nonnegative g t).1
  by_cases hz : floorRegulator f t=0
  · have hp := hpos t ht
    change f t+floorRegulator f t < g t+floorRegulator g t
    rw [hz,heq t]
    linarith
  · obtain ⟨s,hst,hs⟩ := floorRegulator_attained f t
    have hrpos : 0 < floorRegulator f t :=
      lt_of_le_of_ne (floorReflection_nonnegative f t).1 (Ne.symm hz)
    have hsneg : 0 < -f s := by
      rw [hs] at hrpos
      exact (lt_max_iff.mp hrpos).resolve_right (lt_irrefl _)
    rw [max_eq_left hsneg.le] at hs
    have hst' : s < t := by
      apply lt_of_le_of_ne hst
      intro he
      change 0 < f t+floorRegulator f t at hf
      rw [he] at hs
      linarith
    have hg := (le_max_left (-(g s)) 0).trans (floorRegulator_ge g s t hst)
    have hh := hinc hst'
    change f t+floorRegulator f t < g t+floorRegulator g t
    rw [heq t,heq s] at *
    linarith

def pathMaximum {H : ℝ} (f : C(HorizonTime H, ℝ)) : ℝ :=
  sSup (f '' univ)

theorem pathMaximum_continuous (H : ℝ) : Continuous (@pathMaximum H) :=
  isCompact_univ.continuous_sSup (by fun_prop)

theorem pathMaximum_attained {H : ℝ} (hH : 0 ≤ H)
    (f : C(HorizonTime H, ℝ)) : ∃ t,f t=pathMaximum f := by
  obtain ⟨t,ht,he⟩ := isCompact_univ.exists_sSup_image_eq
    (show (univ : Set (HorizonTime H)).Nonempty from ⟨⟨0,le_rfl,hH⟩,mem_univ _⟩)
    f.continuous.continuousOn
  exact ⟨t,he.symm⟩

theorem le_pathMaximum {H : ℝ} (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    f t ≤ pathMaximum f :=
  le_csSup (isCompact_univ.bddAbove_image f.continuous.continuousOn) ⟨t,mem_univ t,rfl⟩

/-- Attainment moves a positive-level maximum to a strictly positive time.
The strict reflected-path comparison then strictly raises that maximum. -/
theorem pathMaximum_strict_shift {H : ℝ} (hH : 0 ≤ H)
    (f g d : C(HorizonTime H, ℝ)) (hd : ∀ t, 0 < d t)
    (h : HorizonTime H → ℝ) (hinc : StrictMono h)
    (hpos : ∀ t : HorizonTime H, 0 < (t : ℝ) → 0 < h t)
    (heq : ∀ t,g t=f t+h t) {a : ℝ} (ha : 0 < a)
    (hstart : (d*floorReflection f) ⟨0,le_rfl,hH⟩ < a)
    (hmax : pathMaximum (d*floorReflection f)=a) :
    a < pathMaximum (d*floorReflection g) := by
  obtain ⟨t,ht⟩ := pathMaximum_attained hH (d*floorReflection f)
  rw [hmax] at ht
  have ht0 : 0 < (t : ℝ) := by
    apply lt_of_le_of_ne t.2.1
    intro he
    have he' : t=⟨0,le_rfl,hH⟩ := Subtype.ext he.symm
    rw [he'] at ht
    exact (ne_of_lt hstart) ht
  have hp : 0 < floorReflection f t := by
    have hh : 0 < d t*floorReflection f t := by
      change (d*floorReflection f) t > 0
      rw [ht]
      exact ha
    exact (mul_pos_iff_of_pos_left (hd t)).mp hh
  have hs := mul_lt_mul_of_pos_left
    (reflection_strict_shift f g h hinc hpos heq t ht0 hp) (hd t)
  have hl := le_pathMaximum (d*floorReflection g) t
  change d t*floorReflection f t=a at ht
  change d t*floorReflection g t ≤ _ at hl
  linarith

/-- Equivalent deterministic shifts exclude a positive-level atom once
strict pathwise passage separates their level events. This elementary
measure argument will be instantiated with the original Brownian law. -/
theorem atom_zero_of_equivalent_shifts {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (X : ℝ → Ω → ℝ) (a : ℝ)
    (hm : ∀ θ, Measurable (X θ))
    (hstrict : ∀ ω θ φ, θ < φ → X θ ω = a → a < X φ ω)
    (hnull : ∀ θ, μ {ω | X θ ω = a} = 0 ↔ μ {ω | X 0 ω = a} = 0) :
    μ {ω | X 0 ω = a} = 0 := by
  by_contra hn
  have hp (θ : ℝ) : 0 < μ {ω | X θ ω = a} :=
    pos_iff_ne_zero.mpr (fun h ↦ hn ((hnull θ).mp h))
  have hd : Pairwise (Disjoint on (fun θ ↦ {ω | X θ ω = a})) := by
    intro θ φ hne
    apply disjoint_left.mpr
    intro ω hθ hφ
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_gt (hstrict ω θ φ hlt hθ)) hφ
    · exact (ne_of_gt (hstrict ω φ θ hgt hφ)) hθ
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
    (fun θ ↦ measurableSet_eq_fun (hm θ) measurable_const) hd
  have hu : {θ : ℝ | 0 < μ {ω | X θ ω = a}}=univ := by
    ext θ
    simp only [mem_ofPred_eq,mem_univ,iff_true]
    exact hp θ
  rw [hu] at hc
  exact Set.not_countable_univ hc

end
end MindFormal.A695LearningValue
