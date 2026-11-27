import MindFormal.Tools.MarketComparisonMath.Variance

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! Finite laws including the rejected/no-trade mass. None of these
identities prescribes the outcome of an encounter. -/
namespace MindFormal.A617Market
noncomputable section
open scoped BigOperators
open MarketComparisonMath
variable {K : Type*} [Fintype K]

def tv (P Q : K → ℝ) : ℝ := (∑ k, |P k-Q k|)/2

theorem tv_nonneg (P Q : K → ℝ) : 0 ≤ tv P Q :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

theorem tv_symm (P Q : K → ℝ) : tv P Q=tv Q P := by
  unfold tv
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

theorem tv_triangle (P Q R : K → ℝ) : tv P R ≤ tv P Q+tv Q R := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ abs_sub_le (P k) (Q k) (R k))
  simp only [Finset.sum_add_distrib] at h
  dsimp [tv]
  linarith

theorem tv_le_one (P Q : K → ℝ) (hP : ∀ k, 0 ≤ P k) (hQ : ∀ k, 0 ≤ Q k)
    (sP : ∑ k, P k=1) (sQ : ∑ k, Q k=1) : tv P Q ≤ 1 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
    (show |P k-Q k| ≤ P k+Q k from
      abs_le.mpr ⟨by linarith [hP k,hQ k],by linarith [hP k,hQ k]⟩)
  change (∑ k, |P k-Q k|) ≤ ∑ k, (P k+Q k) at h
  rw [Finset.sum_add_distrib,sP,sQ] at h
  dsimp [tv]
  linarith

/-- The sharp range-times-TV estimate includes arbitrary zero-mass atoms. -/
theorem expectation_range (P Q f : K → ℝ) (sP : ∑ k, P k=1)
    (sQ : ∑ k, Q k=1) (lo hi : ℝ) (hf : ∀ k, lo ≤ f k ∧ f k ≤ hi) :
    |(∑ k, P k*f k)-(∑ k, Q k*f k)| ≤ (hi-lo)*tv P Q := by
  have hz : (∑ k, (P k-Q k))=0 := by rw [Finset.sum_sub_distrib,sP,sQ]; ring
  have he : (∑ k, P k*f k)-(∑ k, Q k*f k)=
      ∑ k, (P k-Q k)*(f k-(lo+hi)/2) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hz,zero_mul,sub_zero]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ k, |(P k-Q k)*(f k-(lo+hi)/2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |P k-Q k| * ((hi-lo)/2) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [(hf k).1],by linarith [(hf k).2]⟩
    _ = (hi-lo)*tv P Q := by rw [← Finset.sum_mul]; dsimp [tv]; ring

theorem mean_range (P price : K → ℝ) (hP : ∀ k, 0 ≤ P k)
    (sP : ∑ k, P k=1) (lo hi : ℝ) (hp : ∀ k, lo ≤ price k ∧ price k ≤ hi) :
    lo ≤ priceMean P price ∧ priceMean P price ≤ hi := by
  have hl := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
    mul_le_mul_of_nonneg_left (hp k).1 (hP k)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
    mul_le_mul_of_nonneg_left (hp k).2 (hP k)
  rw [← Finset.sum_mul,sP,one_mul] at hl
  rw [← Finset.sum_mul,sP,one_mul] at hh
  exact ⟨hl,hh⟩

theorem centered_second (P price : K → ℝ) (sP : ∑ k, P k=1) (c : ℝ) :
    (∑ k, P k*(price k-c)^2)=priceVariance P price+(priceMean P price-c)^2 := by
  have he k : P k*(price k-c)^2=P k*(price k-priceMean P price)^2+
      2*(priceMean P price-c)*(P k*price k)+
      (c^2-(priceMean P price)^2)*P k := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sP]
  change priceVariance P price+2*(priceMean P price-c)*priceMean P price+
      (c^2-(priceMean P price)^2)*1=_
  ring

theorem variance_range (P Q price : K → ℝ) (hP : ∀ k, 0 ≤ P k)
    (hQ : ∀ k, 0 ≤ Q k) (sP : ∑ k, P k=1) (sQ : ∑ k, Q k=1)
    (lo hi : ℝ) (hlh : lo ≤ hi) (hp : ∀ k, lo ≤ price k ∧ price k ≤ hi) :
    |priceVariance P price-priceVariance Q price| ≤ (hi-lo)^2*tv P Q := by
  have hbounded (c : ℝ) (hc : lo ≤ c ∧ c ≤ hi) (k : K) :
      0 ≤ (price k-c)^2 ∧ (price k-c)^2 ≤ (hi-lo)^2 := by
    refine ⟨sq_nonneg _,?_⟩
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (sub_nonneg.mpr hlh)]
    exact abs_le.mpr ⟨by linarith [(hp k).1],by linarith [(hp k).2]⟩
  have hbQ := expectation_range P Q (fun k ↦ (price k-priceMean Q price)^2) sP sQ
    0 ((hi-lo)^2) (hbounded _ (mean_range Q price hQ sQ lo hi hp))
  have hbP := expectation_range P Q (fun k ↦ (price k-priceMean P price)^2) sP sQ
    0 ((hi-lo)^2) (hbounded _ (mean_range P price hP sP lo hi hp))
  rw [centered_second P price sP,centered_second Q price sQ] at hbQ hbP
  simp only [sub_self,zero_pow (by decide : 2≠0),add_zero,sub_zero] at hbQ hbP
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hbP).1,sq_nonneg (priceMean Q price-priceMean P price)],
    by linarith [(abs_le.mp hbQ).2,sq_nonneg (priceMean P price-priceMean Q price)]⟩

def markedTV (f g : K → ℝ) : ℝ :=
  ((∑ k, |f k-g k|)+|(∑ k, f k)-(∑ k, g k)|)/2

theorem conditional_tv (f g : K → ℝ) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (eps : ℝ) (he : markedTV f g ≤ eps) (reserve : eps < ∑ k, g k) :
    0 < ∑ k, f k ∧
      tv (acceptedProbability f) (acceptedProbability g) ≤
        min 1 (2*eps/((∑ k, g k)-eps)) := by
  let a := ∑ k, f k
  let b := ∑ k, g k
  let d := ∑ k, |f k-g k|
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hab : |a-b| ≤ d := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have he' : d+|a-b| ≤ 2*eps := by dsimp [markedTV] at he; linarith
  have habeps : |a-b| ≤ eps := by linarith
  have heps : 0 ≤ eps := by linarith [abs_nonneg (a-b)]
  have ha : 0 < a := by linarith [(abs_le.mp habeps).1]
  have hb : 0 < b := lt_of_le_of_lt heps reserve
  have hdelta : 0 < b-eps := sub_pos.mpr reserve
  have hbound : (∑ k, |f k/a-g k/b|) ≤ (d+|a-b|)/a := by
    calc
      _ ≤ ∑ k, (|f k-g k|/a+g k*|b-a|/(a*b)) := by
        apply Finset.sum_le_sum
        intro k _
        have hx : f k/a-g k/b=(f k-g k)/a+g k*(b-a)/(a*b) := by field_simp; ring
        rw [hx]
        calc
          _ ≤ |(f k-g k)/a|+|g k*(b-a)/(a*b)| := abs_add_le _ _
          _ = _ := by rw [abs_div,abs_of_pos ha,abs_div,abs_mul,abs_of_nonneg (hg k),
            abs_of_pos (mul_pos ha hb)]
      _ = (d+|a-b|)/a := by
        simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,abs_sub_comm b a]
        change d/a+b*|a-b|/(a*b)=_
        field_simp
  refine ⟨ha,le_min (tv_le_one _ _
    (fun k ↦ div_nonneg (hf k) ha.le) (fun k ↦ div_nonneg (hg k) hb.le)
    (accepted_normalization f ha) (accepted_normalization g hb)) ?_⟩
  have hfirst : tv (acceptedProbability f) (acceptedProbability g) ≤ eps/a := by
    dsimp [tv,acceptedProbability]
    change (∑ k, |f k/a-g k/b|)/2 ≤ eps/a
    have hdiv := (div_le_div_iff_of_pos_right ha).mpr he'
    rw [mul_div_assoc] at hdiv
    linarith
  calc
    _ ≤ eps/a := hfirst
    _ ≤ eps/(b-eps) := div_le_div_of_nonneg_left heps hdelta (by linarith [(abs_le.mp habeps).1])
    _ ≤ 2*eps/(b-eps) := div_le_div_of_nonneg_right (by linarith) hdelta.le

theorem variance_zero_iff_one_price (mass price : K → ℝ)
    (hm : ∀ k, 0 ≤ mass k) (ha : 0 < ∑ k, mass k) :
    priceVariance (acceptedProbability mass) price=0 ↔
      ∃ c : ℝ, ∀ k, 0 < mass k → price k=c := by
  constructor
  · intro hv
    obtain ⟨i,_,hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun k _ ↦ hm k)).mp ha
    refine ⟨price i,fun j hj ↦ ?_⟩
    by_contra hne
    have hp := (accepted_variance_positive_iff mass price hm ha).mpr
      (show ∃ i j, price i < price j ∧ 0 < mass i*mass j from by
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨j,i,h,mul_pos hj hi⟩
        · exact ⟨i,j,h,mul_pos hi hj⟩)
    linarith
  · rintro ⟨c,hc⟩
    exact one_price_variance mass price ha c
      (fun k hk ↦ hc k (lt_of_le_of_ne (hm k) hk.symm))

theorem markedTV_option (mass reference : Option K → ℝ)
    (hm : ∑ z, mass z=1) (hr : ∑ z, reference z=1) :
    markedTV (fun k ↦ mass (some k)) (fun k ↦ reference (some k))=tv mass reference := by
  have hm' : mass none+(∑ k, mass (some k))=1 := by simpa only [Fintype.sum_option] using hm
  have hr' : reference none+(∑ k, reference (some k))=1 := by
    simpa only [Fintype.sum_option] using hr
  have he : (∑ k, mass (some k))-(∑ k, reference (some k))=
      -(mass none-reference none) := by linarith
  simp only [markedTV,tv,Fintype.sum_option,he,abs_neg]
  ring

theorem tv_positive_part (P Q : K → ℝ) (hs : (∑ k, P k)=(∑ k, Q k)) :
    tv P Q=∑ k, if Q k ≤ P k then P k-Q k else 0 := by
  classical
  have hz : (∑ k, (P k-Q k))=0 := by rw [Finset.sum_sub_distrib,hs,sub_self]
  have he k : |P k-Q k|=2*(if Q k ≤ P k then P k-Q k else 0)-(P k-Q k) := by
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
  simp only [tv,he,Finset.sum_sub_distrib,← Finset.mul_sum,hz,sub_zero]
  ring

end
end MindFormal.A617Market
