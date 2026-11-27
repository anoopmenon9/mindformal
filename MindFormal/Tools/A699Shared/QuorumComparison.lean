import MindFormal.Tools.A699Shared.MovingScalar
import MindFormal.Tools.A699Shared.QuorumClock
import MindFormal.Tools.A699Shared.HitDistance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

def compactQuorum {I : Type*} {H : ℝ} (x : I → C(HorizonTime H, ℝ))
    (b : I → ℝ) (m : ℕ) : Prop :=
  ∃ t, ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s, b i ≤ x i t

theorem compactQuorum_mono {I : Type*} {H : ℝ}
    {x y : I → C(HorizonTime H, ℝ)} (b : I → ℝ) (m : ℕ)
    (hxy : ∀ i t, x i t ≤ y i t) : compactQuorum x b m → compactQuorum y b m := by
  rintro ⟨t, s, hsm, hs⟩
  exact ⟨t, s, hsm, fun i hi ↦ (hs i hi).trans (hxy i t)⟩

theorem compactQuorum_count_mono {I : Type*} {H : ℝ}
    (x : I → C(HorizonTime H, ℝ)) (b : I → ℝ) {m k : ℕ} (hkm : k ≤ m) :
    compactQuorum x b m → compactQuorum x b k := by
  rintro ⟨t, s, hsm, hs⟩
  obtain ⟨u, hus, huk⟩ := Finset.exists_subset_card_eq (hsm ▸ hkm)
  exact ⟨t, u, huk, fun i hi ↦ hs i (hus hi)⟩

/-- Whole-interval scalar order follows from the primitive reflected
equation. The enclosure is required after individual hits as well as
before them, as simultaneous quorum events require. -/
theorem movingScalar_whole_order {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : C(HorizonTime H, ℝ)) (T lo hi : ℝ → ℝ)
    (hlo : IntervalIntegrable lo volume 0 H) (hhi : IntervalIntegrable hi volume 0 H)
    (hx : ScalarDynamics hH x w (fun s ↦ ν * (T s - x.IccExtend hH s)))
    (hb : ∀ t : HorizonTime H, lo t ≤ T t ∧ T t ≤ hi t) :
    ∀ t, movingScalar hH ν lo hlo (x ⟨0, le_rfl, hH⟩) w t ≤ x t ∧
      x t ≤ movingScalar hH ν hi hhi (x ⟨0, le_rfl, hH⟩) w t := by
  have hs := hx.nonnegative ⟨0, le_rfl, hH⟩
  intro t
  constructor
  · apply scalar_same_innovation_order hH _ x w _ _
      (movingScalar_dynamics hH ν lo hlo hs w) hx t
    · rw [movingScalar_initial hH ν lo hlo hs]
    · intro s _ hle
      simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (hb s).1 hle) ν.coe_nonneg
  · apply scalar_same_innovation_order hH x _ w _ _ hx
      (movingScalar_dynamics hH ν hi hhi hs w) t
    · rw [movingScalar_initial hH ν hi hhi hs]
    · intro s _ hle
      simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (hb s).2 hle) ν.coe_nonneg

theorem movingScalar_mono {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (T U : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H) (hU : IntervalIntegrable U volume 0 H)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (w : C(HorizonTime H, ℝ)) (hTU : ∀ t : HorizonTime H, T t ≤ U t) (t : HorizonTime H) :
    movingScalar hH ν T hT a w t ≤ movingScalar hH ν U hU b w t := by
  apply scalar_same_innovation_order hH _ _ w _ _
    (movingScalar_dynamics hH ν T hT ha w) (movingScalar_dynamics hH ν U hU hb w) t
  · rwa [movingScalar_initial hH ν T hT ha, movingScalar_initial hH ν U hU hb]
  · intro s _ hle
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hTU s) hle) ν.coe_nonneg

/-- SF10's common-failure enclosure for simultaneous quorum. The
coordinate order is proved from the equations and whole-interval target
enclosure. The enclosure event is never used as a conditioning event. -/
theorem reflected_quorum_probability {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H ν : ℝ≥0)
    (x w : Ω → I → C(HorizonTime (H : ℝ), ℝ)) (T : Ω → I → ℝ → ℝ)
    (lo hi : I → ℝ → ℝ) (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H) (start b : I → ℝ) (m : ℕ)
    (hx : ∀ᵐ ω ∂μ, ∀ i, ScalarDynamics H.coe_nonneg (x ω i) (w ω i)
      (fun s ↦ ν * (T ω i s - (x ω i).IccExtend H.coe_nonneg s)))
    (h0 : ∀ᵐ ω ∂μ, ∀ i, x ω i ⟨0, le_rfl, H.coe_nonneg⟩ = start i)
    (good : Set Ω) (hb : ∀ ω ∈ good, ∀ i, ∀ t : HorizonTime (H : ℝ),
      lo i t ≤ T ω i t ∧ T ω i t ≤ hi i t)
    (ε : ℝ) (hε : μ.real goodᶜ ≤ ε) :
    max 0 (μ.real {ω | compactQuorum
      (fun i ↦ movingScalar H.coe_nonneg ν (lo i) (hlo i) (start i) (w ω i)) b m} - ε) ≤
        μ.real {ω | compactQuorum (x ω) b m} ∧
    μ.real {ω | compactQuorum (x ω) b m} ≤
      min 1 (μ.real {ω | compactQuorum
        (fun i ↦ movingScalar H.coe_nonneg ν (hi i) (hhi i) (start i) (w ω i)) b m} + ε) := by
  apply event_probability_bracket μ _ _ _ goodᶜ hε
  · filter_upwards [hx, h0] with ω hx h0 hh
    by_cases hg : ω ∈ good
    · left
      apply compactQuorum_mono b m (fun i t ↦ ?_) hh
      have he := (movingScalar_whole_order H.coe_nonneg ν (x ω i) (w ω i) (T ω i)
        (lo i) (hi i) (hlo i) (hhi i) (hx i) (hb ω hg i) t).1
      rwa [h0] at he
    · exact Or.inr hg
  · filter_upwards [hx, h0] with ω hx h0 hh
    by_cases hg : ω ∈ good
    · left
      apply compactQuorum_mono b m (fun i t ↦ ?_) hh
      have he := (movingScalar_whole_order H.coe_nonneg ν (x ω i) (w ω i) (T ω i)
        (lo i) (hi i) (hlo i) (hhi i) (hx i) (hb ω hg i) t).2
      rwa [h0] at he
    · exact Or.inr hg

end
end MindFormal.A699Shared
