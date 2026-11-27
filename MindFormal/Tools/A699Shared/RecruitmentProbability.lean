import MindFormal.Tools.A699Shared.RecruitmentTime
import MindFormal.Tools.A699Shared.FreshCoordinates
import MindFormal.Tools.A699Shared.HitDistance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype I] [Fintype J] [IsProbabilityMeasure μ]

/-- SF13 on the original adapted integral. A post-trigger certificate
controls full targets while the total stays safe; the first-exit theorem
removes that provisional restriction. Both the entry state and every
original loading are retained. The completion event uses the common
random deadline, and neither the state certificate nor a future winner
is conditioned on when pricing the fresh increments. -/
theorem recruitment_probability (hB : BrownianFiltration μ ℱ B)
    {H h : ℝ≥0} (hh : 0 < h) {ν G rise need d safe : ℝ}
    (hν : 0 < ν) (hG : 0 < G) (hneed : 0 ≤ need) (hd : 0 < d)
    (hrise : need + d < rise) (htime : riseDuration ν rise need d ≤ h)
    (x w : Ω → I → C(HorizonTime (H : ℝ), ℝ)) (T : Ω → I → ℝ → ℝ)
    (f : I → J → Lp ℝ 2 (predMeasure ℱ μ H))
    (hf : ∀ i, ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, (f i j z) ^ 2 ≤ G ^ 2)
    (hx : ∀ᵐ ω ∂μ, ∀ i, ScalarDynamics H.coe_nonneg (x ω i) (w ω i)
      (fun s ↦ ν * (T ω i s - (x ω i).IccExtend H.coe_nonneg s)))
    (hw : ∀ᵐ ω ∂μ, ∀ i, ∀ t : HorizonTime (H : ℝ),
      w ω i t - w ω i ⟨0, le_rfl, H.coe_nonneg⟩ = itoVecCont B H (f i) ⟨t, t.property.1⟩ ω)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτH : ∀ ω, τ ω + h ≤ H) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {m : ℕ} (hm : m ≤ Fintype.card I)
    (hentry : ∀ᵐ ω ∂μ, ω ∈ A → (m : ℝ) * need ≤
      ∑ i, x ω i ⟨τ ω, (τ ω).coe_nonneg,
        le_trans (le_add_of_nonneg_right h.coe_nonneg) (hτH ω)⟩)
    (hgap : safe < (m : ℝ) * need - Fintype.card I * d)
    (good : Set Ω) {ε : ℝ} (hε : μ.real (A \ good) ≤ ε)
    (hT : ∀ ω ∈ good, ∀ s : HorizonTime (H : ℝ),
      (τ ω : ℝ) ≤ s → (s : ℝ) ≤ τ ω + h → safe ≤ ∑ i, x ω i s → ∀ i, rise ≤ T ω i s) :
    max 0 (μ.real A - ε - 2 * Fintype.card I *
      Real.exp (-d ^ 2 / (8 * ReflectedOU.clock ν G h))) ≤
    μ.real {ω | ∀ i, need ≤ x ω i ⟨τ ω + h, (τ ω + h).coe_nonneg, hτH ω⟩} := by
  let bad := {ω | ω ∈ A ∧ ∃ i, ∃ t ≤ H,
    d / 2 ≤ |stoppedProcess (itoVecCont B H (f i))
      (fun ω ↦ (τ ω : WithTop ℝ≥0) + h) t ω -
        stoppedProcess (itoVecCont B H (f i)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) t ω|}
  have hb : μ.real bad ≤ 2 * Fintype.card I *
      Real.exp (-d ^ 2 / (8 * ReflectedOU.clock ν G h)) :=
    fresh_coordinates_bound hB f hτ h hh hA hν hG hd hf
  let C := {ω | ∀ i, need ≤ x ω i ⟨τ ω + h, (τ ω + h).coe_nonneg, hτH ω⟩}
  have hi : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ C ∨ ω ∈ (A \ good) ∪ bad := by
    filter_upwards [hx, hw, hentry] with ω hx hw hent hω
    by_cases hg : ω ∈ good
    · by_cases hbad : ω ∈ bad
      · exact Or.inr (Or.inr hbad)
      · left
        let c : HorizonTime (H : ℝ) := ⟨τ ω, (τ ω).coe_nonneg,
          le_trans (le_add_of_nonneg_right h.coe_nonneg) (hτH ω)⟩
        let e : HorizonTime (H : ℝ) := ⟨τ ω + h, (τ ω + h).coe_nonneg, hτH ω⟩
        have hce : c ≤ e := by
          change (τ ω : ℝ) ≤ ↑(τ ω + h)
          exact le_add_of_nonneg_right h.coe_nonneg
        have hcap (i : I) (s : HorizonTime (H : ℝ)) (hs : s ∈ Icc c e) :
            |w ω i s - w ω i c| ≤ d / 2 := by
          by_contra! hlarge
          apply hbad
          refine ⟨hω, i, ⟨s, s.property.1⟩, s.property.2, ?_⟩
          have hle : (⟨s, s.property.1⟩ : ℝ≥0) ≤ τ ω + h := hs.2
          have hge : τ ω ≤ (⟨s, s.property.1⟩ : ℝ≥0) := hs.1
          rw [stoppedProcess_eq_of_le (by exact_mod_cast hle),
            stoppedProcess_eq_of_ge (by exact_mod_cast hge)]
          change d / 2 ≤ |itoVecCont B H (f i) ⟨s, s.property.1⟩ ω -
            itoVecCont B H (f i) (τ ω) ω|
          have hcw := hw i c
          change w ω i c - w ω i ⟨0, le_rfl, H.coe_nonneg⟩ =
            itoVecCont B H (f i) (τ ω) ω at hcw
          rw [← hw i s, ← hcw, sub_sub_sub_cancel_right]
          exact hlarge.le
        have ht : riseDuration ν rise need d ≤ (e : ℝ) - c := by
          simpa only [e, c, NNReal.coe_add, add_sub_cancel_left] using htime
        exact (recruitment_completes H.coe_nonneg hν hneed hd hrise (x ω) (w ω) (T ω)
          hx c e hce hm (hent hω) hgap (fun s hs ht ↦ hT ω hg s hs.1 hs.2 ht) hcap ht).2
    · exact Or.inr (Or.inl ⟨hω, hg⟩)
  have hF : μ.real ((A \ good) ∪ bad) ≤ ε + 2 * Fintype.card I *
      Real.exp (-d ^ 2 / (8 * ReflectedOU.clock ν G h)) :=
    (measureReal_union_le _ _).trans (add_le_add hε hb)
  have hp := (event_probability_bracket μ A C univ ((A \ good) ∪ bad) hF hi
    (Eventually.of_forall fun _ _ ↦ Or.inl (mem_univ _))).1
  simpa only [sub_add_eq_sub_sub] using hp

end
end MindFormal.A699Shared
