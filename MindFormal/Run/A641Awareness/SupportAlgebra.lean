import MindFormal.Equations.AwarenessBudget
import MindFormal.Equations.Writing
import MindFormal.Equations.AssembledDrift
import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {C : Type*} [Fintype C]

theorem rival_price (P : ActivityParameters) (J : C → ℝ) (hJ : ∀ i,0 ≤ J i)
    {bar : ℝ} (hb : 0 < bar) (i : C) :
    (bar < 1-P.g →
      (bar ≤ normalizedTarget P.σ P.g J i ↔
        ((bar+P.g)/(1-bar-P.g))*(pool P.σ J-J i) ≤ J i)) ∧
    (1-P.g ≤ bar → ¬bar ≤ normalizedTarget P.σ P.g J i) := by
  have hp := pool_pos P.σ J P.σ_pos hJ
  constructor
  · intro hcap
    have he : J i+(pool P.σ J-J i)=pool P.σ J := by ring
    simpa only [he,normalizedTarget] using SupportRead.rival_load_price
      (own:=J i) (other:=pool P.σ J-J i) (g:=P.g) (bar:=bar)
      (by rw [he];exact hp) hb (by linarith)
  · intro hcap h
    exact (not_lt_of_ge (hcap.trans h))
      (normalizedTarget_bounds P.σ P.g J i P.σ_pos P.g_pos P.g_lt_one hJ).2

theorem target_count (P : ActivityParameters) (J : C → ℝ) (hJ : ∀ i,0 ≤ J i)
    {bar : ℝ} (hb : 0 < bar) :
    (Finset.univ.filter (fun i ↦ bar ≤ normalizedTarget P.σ P.g J i)).card ≤
      min (Fintype.card C) (Nat.ceil (1/(bar+P.g))-1) := by
  classical
  let S := Finset.univ.filter (fun i ↦ bar ≤ normalizedTarget P.σ P.g J i)
  have hS := SupportRead.supported_target_budget P.σ P.g bar J P.σ_pos hJ hb S
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
  have hpos : 0 < bar+P.g := add_pos hb P.g_pos
  have hc : S.card < Nat.ceil (1/(bar+P.g)) :=
    Nat.lt_ceil.mpr ((lt_div_iff₀ hpos).mpr hS)
  change S.card ≤ min (Fintype.card C) (Nat.ceil (1/(bar+P.g))-1)
  exact le_min (Finset.card_le_univ S) (by omega)

theorem relation_raw_change [DecidableEq C] (e R x : C → ℝ)
    (W : C → C → ℝ) (i j : C) (δ : ℝ) :
    rawInput e R (fun a b ↦ W a b+if a=i ∧ b=j then δ else 0) x i-
      rawInput e R W x i=x j*δ := by
  simp [rawInput,add_mul,Finset.sum_add_distrib]
  ring

theorem sender_raw_change [DecidableEq C] (e R x : C → ℝ)
    (W : C → C → ℝ) (j : C) (δ : ℝ) :
    ∀ i,rawInput e R W (fun a ↦ x a+if a=j then δ else 0) i-
      rawInput e R W x i=W i j*δ := by
  intro i
  simp [rawInput,mul_add,Finset.sum_add_distrib]

theorem offset_target_antitone (σ : ℝ) (J : C → ℝ) {g g' : ℝ}
    (hg : g ≤ g') (i : C) :
    normalizedTarget σ g' J i ≤ normalizedTarget σ g J i :=
  max_le_max (sub_le_sub_left hg _) le_rfl

theorem target_history_order {ν x x' t : ℝ} {T T' : ℝ → ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) (hx : x ≤ x')
    (hT : IntervalIntegrable T volume 0 t) (hT' : IntervalIntegrable T' volume 0 t)
    (hle : ∀ s ∈ Icc 0 t,T s ≤ T' s) : expConv ν x T t ≤ expConv ν x' T' t :=
  expConv_mono hν ht hx hT hT' hle

theorem support_drift_sign (P : ActivityParameters) (J : C → ℝ) (hJ : ∀ i,0 ≤ J i)
    {bar : ℝ} (hb : 0 < bar) (i : C) :
    (0 < P.ν*(normalizedTarget P.σ P.g J i-bar) ↔
      0 < SupportRead.excess P.σ P.g J bar i) ∧
    (P.ν*(normalizedTarget P.σ P.g J i-bar)=0 ↔
      SupportRead.excess P.σ P.g J bar i=0) ∧
    (P.ν*(normalizedTarget P.σ P.g J i-bar)<0 ↔
      SupportRead.excess P.σ P.g J bar i<0) := by
  have hp := pool_pos P.σ J P.σ_pos hJ
  rw [SupportRead.clipped_excess P.σ P.g J bar i hp.ne']
  have hn : -bar < 0 := neg_neg_of_pos hb
  constructor
  · rw [mul_pos_iff_of_pos_left P.ν_pos,lt_max_iff]
    simp only [not_lt_of_ge hn.le,or_false]
    exact div_pos_iff_of_pos_right hp
  · constructor
    · rw [mul_eq_zero]
      simp only [P.ν_pos.ne',false_or]
      constructor
      · intro h
        have ha : SupportRead.excess P.σ P.g J bar i/pool P.σ J=0 := by
          rcases le_total (SupportRead.excess P.σ P.g J bar i/pool P.σ J) (-bar) with ha | ha
          · rw [max_eq_right ha] at h
            linarith
          · rwa [max_eq_left ha] at h
        exact (div_eq_zero_iff).mp ha |>.resolve_right hp.ne'
      · intro h
        simp only [h,zero_div,max_eq_left hn.le]
    · have hm (a : ℝ) : P.ν*a < 0 ↔ a < 0 := by
        constructor
        · intro h
          by_contra hn
          exact (not_le_of_gt h) (mul_nonneg P.ν_pos.le (le_of_not_gt hn))
        · exact mul_neg_of_pos_of_neg P.ν_pos
      rw [hm,max_lt_iff]
      simp only [hn,and_true]
      simpa only [zero_mul] using (div_lt_iff₀ hp :
        SupportRead.excess P.σ P.g J bar i/pool P.σ J < 0 ↔
          SupportRead.excess P.σ P.g J bar i < 0*pool P.σ J)

theorem beta_writer_direction (p x error w β β' : ℝ) :
    writerFactor β' p x error w-writerFactor β p x error w=
      (β'-β)*(x*(p-w)-p*error) := by
  unfold writerFactor
  ring

end
end MindFormal.A641Awareness
