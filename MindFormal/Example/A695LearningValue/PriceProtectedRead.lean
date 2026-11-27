import MindFormal.Example.A695LearningValue.PriceOutcomes
import MindFormal.Example.A695LearningValue.PriceProtectedMargins

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Complete input and state margins for a protected control. The
entering and original-noise budgets imply the native read, rather than
postulating a preserved winner or an observed state corridor. -/
theorem protected_read_certificate (view : Fin 2) {δ : ℝ}
    (hmarg : ∀ u z, ‖u - queryInput false false view‖ < δ →
      ‖z - queryCenter false false view‖ < δ → ∀ i : Fin 3,
      if winner false false view=some i then 1/4000 < target false u z (concept i)
      else target false u z (concept i)=0)
    (P : ReadBudget false) (hC : P.C ≤ δ)
    (Z : PhysicalGlobalData 7 2 Unit Unit) {a : ℝ} (ha : 0 ≤ a)
    (hdata : Z.data=slowDrift false P.s)
    (hq : ∀ t ∈ Icc a (a+P.H), Z.pulse t=heldMode none)
    (hu : ∀ t ∈ Icc a (a+P.H), ‖Z.input t‖ ≤ 20 ∧ 0 ≤ Z.input t)
    (hprice : ∀ t ∈ Ioc a (a+P.H), ‖Z.input t-queryInput false false view‖ < δ)
    (henter : ‖Z.state a-queryCenter false false view‖ ≤
      pulseError false P.s P.d P.b+P.v)
    (hstart : ∀ i : Fin 3, mindActivity (Z.state a) (concept i) ≤ pulseError false P.s P.d P.b)
    (hξ : ∀ t ∈ Icc a (a+P.H), ‖Z.driver t.toNNReal-Z.driver a.toNNReal‖ ≤ 2*P.b) :
    activityLabel Z a P.H_positive.le P.α concept=labelCode (winner false false view) := by
  have hE : 0 ≤ pulseError false P.s P.d P.b := by
    unfold pulseError
    have hd := P.d_positive
    have hb := P.b_positive
    have hs : (0 : ℝ) < (P.s : ℝ) := Rat.cast_pos.mpr P.s_positive
    have hM := pulseM_nonnegative false
    have hT := pulseLength_positive
    positivity
  have hv := P.v_positive
  have hb := P.b_positive
  have hbox := global_short_box_uniform Z ha P.H_positive.le
    ⟨queryCenter false false view,queryCenter_physical false false view⟩ P.C_positive
    (add_nonneg hE hv.le) (show 0 ≤ 2*P.b by positivity) (queryCenter_norm false false view)
    henter hξ (readM false) (readM_nonnegative false)
    (by
      intro t ht z hz hzr
      rw [hdata]
      apply (slow_norm_bound false (Rat.cast_pos.mpr P.s_positive).le P.s_small _ _ _).trans
      apply physicalDrift_box_bound (drift false) (regular false)
        (by norm_num : (0:ℝ)≤20) (by norm_num : (0:ℝ)≤2)
      · exact (hu t ht).1
      · rw [hq t ht]
        change ‖(0:Fin 7 → ℝ)‖ ≤ 1
        norm_num
      · exact hz.trans (by linarith [P.C_small])
      · exact (hu t ht).2
      · rw [hq t ht]
        intros
        simp [heldMode]
      · exact hzr)
    P.read_box
  apply activity_label_from_bounds Z ha P.H_positive.le
    (by rw [hdata]; exact native_nu false)
    P.α (1/4000) (pulseError false P.s P.d P.b) (2*P.b)
    (by positivity) (by norm_num) (by norm_num) concept (winner false false view)
    (by nlinarith [P.rivals]) (by nlinarith [P.arrival])
  · intro i _
    exact hstart i
  · intro t ht i
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      (norm_le_pi_norm (Z.driver t.toNNReal-Z.driver a.toNNReal)
        (.inr (.inl (concept i)))).trans (hξ t ht)
  · intro t ht i
    have hti : t ∈ Icc a (a+P.H) := ⟨ht.1.le,ht.2⟩
    have hm := hmarg (Z.input t) (Z.state t) (hprice t ht)
      ((hbox t hti).trans_le hC) i
    have he : Z.target (concept i) t=target false (Z.input t) (Z.state t) (concept i) := by
      unfold PhysicalGlobalData.target
      rw [hdata,hq t hti]
      rfl
    rw [he]
    split_ifs with hi
    · rw [ite_eq_left hi] at hm
      exact ⟨hm.le,((assembledTarget_bounds (drift false) (Z.input t) (heldMode none)
        (Z.state t) (concept i)).2.le).trans (by linarith [(drift false).activity.g_pos])⟩
    · simpa only [ite_eq_right hi] using hm

/-- A positive displayed price fits the protected control's complete
input budget; its additional learned-state effects are charged separately
by the preceding native certificate. -/
theorem protected_price_input (view : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ‖(fun i ↦ queryInput false false view i+
      if i=hub then ρ else 0)-queryInput false false view‖ < δ := by
  refine ⟨δ/2,half_pos hδ,?_⟩
  have hn : ‖(fun i ↦ queryInput false false view i+if i=hub then δ/2 else 0)-
      queryInput false false view‖ ≤ δ/2 := by
    apply (pi_norm_le_iff_of_nonneg (half_pos hδ).le).mpr
    intro i
    change |(queryInput false false view i+(if i=hub then δ/2 else 0))-
      queryInput false false view i| ≤ δ/2
    split_ifs <;> simp [abs_of_pos (half_pos hδ),(half_pos hδ).le]
  exact hn.trans_lt (by linarith)

end
end MindFormal.A695LearningValue.Price
