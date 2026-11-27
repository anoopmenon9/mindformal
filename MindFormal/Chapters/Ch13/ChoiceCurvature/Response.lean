import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Forecast
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ChoiceCurvature
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

theorem requirement_products {θ offset γ sw sj ε T : ℝ}
    (hT : 0 < T) (hgap : 2*ε < γ*(sw-sj)) :
    (θ-(offset+γ*sw)+ε)*T < (θ-(offset+γ*sj)-ε)*T := by
  apply mul_lt_mul_of_pos_right _ hT
  linarith

theorem common_pool_target {C : Type*} [Fintype C] {σ g γ sw sj : ℝ}
    (z : C → ℝ) (i j : C) (_hpool : 0 < pool σ z)
    (hi : 0 ≤ z i/pool σ z-g) (hj : 0 ≤ z j/pool σ z-g)
    (hdifference : z i-z j=γ*(sw-sj)) :
    normalizedTarget σ g z i-normalizedTarget σ g z j=γ*(sw-sj)/pool σ z := by
  unfold normalizedTarget
  rw [max_eq_left hi, max_eq_left hj]
  rw [← hdifference]
  ring

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : GroupsWorld.ObservedContinuation μ ℱ A N n V Λ J)

/-- The native record is that of the original complete continuing path.
The error, release, before-first, rival and deadline margins are separate
application hypotheses, not consequences of a calibrated field. -/
theorem native_response (H : ℝ≥0) (ω : Ω) (a : A) (k : ℕ)
    (w : Fin (N a)) (L U ε : ℝ) (reference : ℝ → Fin (N a) → ℝ)
    (hL : 0 ≤ L) (hLU : L ≤ U)
    (hrelease : r.nativeRelease H ω a false k ≤ U) (hdeadline : U ≤ H)
    (hw : (r.member a).reads.outputs w=true)
    (herror : ∀ t ∈ Icc (0:ℝ) H, ∀ j, |r.nativeScore H ω a false t j-reference t j| ≤ ε)
    (hbefore : ∀ t, r.nativeRelease H ω a false k ≤ t → t < L →
      ∀ j, (r.member a).reads.outputs j=true → reference t j+ε < (r.member a).reads.actionBar)
    (hqualifies : (r.member a).reads.actionBar ≤ reference U w-ε)
    (hdominates : ∀ t ∈ Icc L U, ∀ j, j ≠ w → (r.member a).reads.outputs j=true →
      (r.member a).reads.actionBar ≤ reference t j+ε → reference t j+ε < reference t w-ε) :
    ∃ t ∈ Icc L U, (r.records H ω a false).val.val k=(t,Sum.inl w) := by
  have hg (t j) : r.nativeGuard H ω a false t j =
      if (r.member a).reads.outputs j then
        r.nativeScore H ω a false t j-(r.member a).reads.actionBar else -1 := by
    rfl
  have hr0 : (0:ℝ) ≤ r.nativeRelease H ω a false k :=
    (r.release a ω false).coe_nonneg.trans (le_max_right _ _)
  apply GroupsWorld.ObservedContinuation.RaceMargin.native_mark
    (r := r) (H := H) (ω := ω) (a := a) (c := false) (k := k) (w := w)
    (L := L) (U := U)
  refine ⟨hrelease,hdeadline,?_,?_,?_⟩
  · intro t hrt ht j
    rw [hg]
    split_ifs with ho
    · have he := (abs_le.mp (herror t ⟨hr0.trans hrt,by linarith⟩ j)).2
      have hb := hbefore t hrt ht j ho
      linarith
    · norm_num
  · rw [hg, ite_eq_left hw]
    linarith [(abs_le.mp (herror U ⟨hL.trans hLU,hdeadline⟩ w)).1]
  · intro t ht j hj hgj
    rw [hg] at hgj
    have ho : (r.member a).reads.outputs j=true := by
      split_ifs at hgj with ho
      · exact ho
      · norm_num at hgj
    rw [ite_eq_left ho] at hgj
    have htH : t ∈ Icc (0:ℝ) H := ⟨hL.trans ht.1,ht.2.trans hdeadline⟩
    have hd := hdominates t ht j hj ho (by linarith [(abs_le.mp (herror t htH j)).2])
    constructor
    · rw [hg, ite_eq_left hw]
      linarith [(abs_le.mp (herror t htH w)).1, (abs_le.mp (herror t htH j)).2]
    · linarith [(abs_le.mp (herror t htH w)).1, (abs_le.mp (herror t htH j)).2]

/-- Universal implication from explicit native margins to the actual mark;
the proposition contains no assumed winner or supplied race certificate. -/
def ResponseClaims : Prop := ∀ (H : ℝ≥0) (ω : Ω) (a : A) (k : ℕ)
    (w : Fin (N a)) (L U ε : ℝ) (reference : ℝ → Fin (N a) → ℝ),
    0 ≤ L → L ≤ U → r.nativeRelease H ω a false k ≤ U → U ≤ H →
    (r.member a).reads.outputs w=true →
    (∀ t ∈ Icc (0:ℝ) H, ∀ j, |r.nativeScore H ω a false t j-reference t j| ≤ ε) →
    (∀ t, r.nativeRelease H ω a false k ≤ t → t < L → ∀ j,
      (r.member a).reads.outputs j=true → reference t j+ε < (r.member a).reads.actionBar) →
    (r.member a).reads.actionBar ≤ reference U w-ε →
    (∀ t ∈ Icc L U, ∀ j, j ≠ w → (r.member a).reads.outputs j=true →
      (r.member a).reads.actionBar ≤ reference t j+ε → reference t j+ε < reference t w-ε) →
    ∃ t ∈ Icc L U, (r.records H ω a false).val.val k=(t,Sum.inl w)

theorem response_claims : ResponseClaims r := native_response r

end
end MindFormal.ChoiceCurvature
