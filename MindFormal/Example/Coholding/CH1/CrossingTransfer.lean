import MindFormal.Example.Coholding.CH1.TargetTransfer
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! CH1.13 uses STRICT help sets and infinity for the empty set.
The set bracket needs no monotonicity or continuous received input. The
optional local slope estimate has its own explicit smoothness conditions. -/
namespace MindFormal.CoholdingCH1.Transfer
noncomputable section
open Set MeasureTheory
open scoped NNReal

open Classical in
def firstStrict (f : ℝ → ℝ) (bar H : ℝ) : WithTop ℝ :=
  if {t | t ∈ Icc 0 H ∧ bar < f t}.Nonempty then
    ↑(sInf {t | t ∈ Icc 0 H ∧ bar < f t}) else ⊤

theorem firstStrict_mono {f g : ℝ → ℝ} {a b H : ℝ}
    (sub : ∀ t, t ∈ Icc 0 H → b < g t → a < f t) :
    firstStrict f a H ≤ firstStrict g b H := by
  classical
  by_cases hg : {t | t ∈ Icc 0 H ∧ b < g t}.Nonempty
  · have hf : {t | t ∈ Icc 0 H ∧ a < f t}.Nonempty := by
      obtain ⟨t,ht,hq⟩ := hg
      exact ⟨t,ht,sub t ht hq⟩
    rw [firstStrict,ite_eq_left hf,firstStrict,ite_eq_left hg,WithTop.coe_le_coe]
    exact csInf_le_csInf ⟨0,fun _ h ↦ h.1.1⟩ hg (fun t h ↦ ⟨h.1,sub t h.1 h.2⟩)
  · simp only [firstStrict,ite_eq_right hg,le_top]

theorem firstStrict_lower {f : ℝ → ℝ} {bar H lower : ℝ}
    (hb : ∀ t, t ∈ Icc 0 H → bar < f t → lower ≤ t) :
    (lower : WithTop ℝ) ≤ firstStrict f bar H := by
  classical
  by_cases hn : {t | t ∈ Icc 0 H ∧ bar < f t}.Nonempty
  · rw [firstStrict,ite_eq_left hn,WithTop.coe_le_coe]
    exact le_csInf hn (fun t h ↦ hb t h.1 h.2)
  · simp only [firstStrict,ite_eq_right hn,le_top]

/-- Qualification immediately after `upper` bounds the infimum by upper,
even when equality at upper is not strict help and is not attained. -/
theorem firstStrict_upper {f : ℝ → ℝ} {bar H upper finish : ℝ}
    (hu : 0 ≤ upper) (huf : upper < finish) (hfH : finish ≤ H)
    (qual : ∀ t ∈ Ioc upper finish, bar < f t) :
    firstStrict f bar H ≤ (upper : WithTop ℝ) := by
  classical
  obtain ⟨w,hw,hf⟩ := exists_between huf
  have hn : {t | t ∈ Icc 0 H ∧ bar < f t}.Nonempty :=
    ⟨w,⟨hu.trans hw.le,hf.le.trans hfH⟩,qual w ⟨hw,hf.le⟩⟩
  rw [firstStrict,ite_eq_left hn,WithTop.coe_le_coe]
  by_contra hh
  have hr : upper < sInf {t | t ∈ Icc 0 H ∧ bar < f t} := lt_of_not_ge hh
  obtain ⟨t,hut,htr⟩ := exists_between (lt_min hr huf)
  have hmem : t ∈ {t | t ∈ Icc 0 H ∧ bar < f t} :=
    ⟨⟨hu.trans hut.le,(lt_of_lt_of_le htr (min_le_right _ _)).le.trans hfH⟩,
      qual t ⟨hut,(lt_of_lt_of_le htr (min_le_right _ _)).le⟩⟩
  have hs := csInf_le (show BddBelow {t | t ∈ Icc 0 H ∧ bar < f t} from
    ⟨0,fun _ h ↦ h.1.1⟩) hmem
  exact (not_lt_of_ge hs) (lt_of_lt_of_le htr (min_le_left _ _))

/-- Primitive smooth-reference conditions for the optional epsilon/b slope
estimate. Positive derivative is required across both shifted levels; there
is no earlier approach to the lower band. The upper level has time to be
strictly exceeded before the finite deadline. -/
structure Transversal (f : ℝ → ℝ) (error H time slope left right : ℝ) : Prop where
  slope_pos : 0 < slope
  left_nonneg : 0 ≤ left
  right_le : right ≤ H
  lower_inside : left ≤ time-error/slope
  upper_inside : time+error/slope < right
  zero : f time = 0
  continuous : ContinuousOn f (Icc left right)
  differentiable : DifferentiableOn ℝ f (interior (Icc left right))
  derivative : ∀ x ∈ interior (Icc left right), slope ≤ deriv f x
  no_earlier : ∀ t ∈ Icc 0 left, f t ≤ -error

/-- The mean value theorem derives both shifted-level bounds. No crossing
time, linearized equation or successful actual path is an assumption. -/
theorem transversal_bands {f : ℝ → ℝ} {error H time slope left right : ℝ}
    (he : 0 ≤ error) (Q : Transversal f error H time slope left right) :
    ((time-error/slope : ℝ) : WithTop ℝ) ≤ firstStrict f (-error) H ∧
    firstStrict f error H ≤ ((time+error/slope : ℝ) : WithTop ℝ) := by
  have hed : 0 ≤ error/slope := div_nonneg he Q.slope_pos.le
  have ht : time ∈ Icc left right :=
    ⟨Q.lower_inside.trans (sub_le_self _ hed),(le_add_of_nonneg_right hed).trans Q.upper_inside.le⟩
  have hprod : slope*(error/slope) = error := by field_simp [Q.slope_pos.ne']
  have hm := (convex_Icc left right).mul_sub_le_image_sub_of_le_deriv
    Q.continuous Q.differentiable Q.derivative
  constructor
  · apply firstStrict_lower
    intro t h0H hq
    by_contra hh
    have htl : t < time-error/slope := lt_of_not_ge hh
    by_cases hl : t ≤ left
    · exact (not_lt_of_ge (Q.no_earlier t ⟨h0H.1,hl⟩)) hq
    · have htm : t ≤ time := htl.le.trans (sub_le_self _ hed)
      have hb := hm t ⟨le_of_not_ge hl,htm.trans ht.2⟩ time ht htm
      rw [Q.zero] at hb
      nlinarith [mul_lt_mul_of_pos_left htl Q.slope_pos]
  · apply firstStrict_upper (Q.left_nonneg.trans (ht.1.trans (le_add_of_nonneg_right hed)))
      Q.upper_inside Q.right_le
    intro t hq
    have htt : time ≤ t := (le_add_of_nonneg_right hed).trans hq.1.le
    have hb := hm time ht t ⟨ht.1.trans htt,hq.2⟩ htt
    rw [Q.zero,sub_zero] at hb
    nlinarith [mul_lt_mul_of_pos_left hq.1 Q.slope_pos]

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : Bool → StateExperiment Ω N n T Λ J} {H : ℝ≥0}
  {B : FullComparison E H} {i : Fin N}

namespace ReadControl

def Bracket (C : ReadControl B i) (ω : Ω) : Prop :=
  firstStrict (referenceGap B i ω) (-C.error) H ≤ firstStrict (actualGap B i ω) 0 H ∧
  firstStrict (actualGap B i ω) 0 H ≤ firstStrict (referenceGap B i ω) C.error H

def LocalWidths (C : ReadControl B i) (ω : Ω) : Prop :=
  ∀ time slope left right : ℝ,
    Transversal (referenceGap B i ω) C.error H time slope left right →
    ((time-C.error/slope : ℝ) : WithTop ℝ) ≤ firstStrict (actualGap B i ω) 0 H ∧
    firstStrict (actualGap B i ω) 0 H ≤ ((time+C.error/slope : ℝ) : WithTop ℝ)

theorem bracket (C : ReadControl B i) (uniform : ∀ t, t ∈ C.reads)
    {ω : Ω} (hs : C.Signs ω) : C.Bracket ω := by
  constructor
  · apply firstStrict_mono
    intro t ht hq
    have he := (hs ⟨t,ht⟩ (uniform _)).1
    linarith [(abs_le.mp he).2]
  · apply firstStrict_mono
    intro t ht hq
    exact ((hs ⟨t,ht⟩ (uniform _)).2.1 hq)

/-- Full CH1.13 on the event already constructed from the original noise.
The bracket holds even with infinite upper time. For finite upper time it
gives the printed actual first-help bracket; no monotonicity is required. -/
theorem crossing_event (C : ReadControl B i) (uniform : ∀ t, t ∈ C.reads)
    (start_cost : ∀ ω ∈ B.stream, referenceGap B i ω 0 < -C.error) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.probabilityError ≤ (E false).ground.μ.real good ∧
      ∀ ω ∈ good, B.Outcome ω ∧ C.Signs ω ∧ actualGap B i ω 0 < 0 ∧
        C.Bracket ω ∧ C.LocalWidths ω := by
  obtain ⟨good,hm,hsub,hp,hg⟩ := C.sign_event
  refine ⟨good,hm,hsub,hp,fun ω hω ↦ ?_⟩
  have hs := (hg ω hω).2
  have hb := C.bracket uniform hs
  refine ⟨(hg ω hω).1,hs,
    (hs ⟨0,le_rfl,H.coe_nonneg⟩ (uniform _)).2.2 (start_cost ω (hsub hω)),hb,?_⟩
  intro time slope left right Q
  have hw := transversal_bands C.error_nonneg Q
  exact ⟨hw.1.trans hb.1,hb.2.trans hw.2⟩

end ReadControl
end
end MindFormal.CoholdingCH1.Transfer
