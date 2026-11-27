import MindFormal.Example.PageReductions.QueryMap
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.PageConsequences
noncomputable section
open Set
open scoped NNReal BigOperators

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- P2's full-pool crossing, including fixed points with inactive partners.
The sum equation is the four-coordinate fixed-point equation, not an
all-active-branch premise. The stricter N-content contraction implies 20w<σ. -/
theorem symmetric_threshold {σ g α V w Z : ℝ}
    (hσ : 0 < σ) (hg : 0 < g) (hα : 0 < α) (hV : 0 ≤ V) (hw : 0 ≤ w)
    (hθ : 4*(g+α) < 1) (contract : 20*w < σ) (hZ : 0 ≤ Z)
    (fixed : Z=max ((V+w*Z)/(σ+V+4*w*Z)-g) 0+
      3*max (w*Z/(σ+V+4*w*Z)-g) 0) :
    let θ := g+α
    let Pstar := (σ+V)/(1-4*θ)
    let Zstar := 4*α+V/Pstar
    let wstar := θ*Pstar/Zstar
    (wstar < w ↔ α < max (w*Z/(σ+V+4*w*Z)-g) 0) := by
  intro θ Pstar Zstar wstar
  have hden : 0 < 1-4*θ := by dsimp [θ]; linarith
  have hPstar : 0 < Pstar := div_pos (by linarith) hden
  have hZstar : 0 < Zstar := by dsimp [Zstar]; positivity
  have hwstar : 0 < wstar := by dsimp [wstar,θ]; positivity
  have cross : wstar*Zstar=θ*Pstar := by dsimp [wstar]; field_simp
  have poolstar : σ+V+4*wstar*Zstar=Pstar := by
    have hp : Pstar*(1-4*θ)=σ+V := by dsimp [Pstar]; field_simp
    nlinarith only [cross,hp]
  have allstar : Zstar=1-σ/Pstar-4*g := by
    have hp : Pstar*(1-4*θ)=σ+V := by dsimp [Pstar]; field_simp
    dsimp [Zstar,θ] at *
    apply (mul_right_cancel₀ hPstar.ne')
    field_simp
    nlinarith
  let P := σ+V+4*w*Z
  let Q := σ+V+4*w*Zstar
  let F := fun z : ℝ ↦ 1-σ/(σ+V+4*w*z)-4*g
  have hP : σ ≤ P := by dsimp [P]; nlinarith only [hV,mul_nonneg hw hZ]
  have hQ : σ ≤ Q := by dsimp [Q]; nlinarith only [hV,mul_nonneg hw hZstar.le]
  have hP0 : 0 < P := hσ.trans_le hP
  have hQ0 : 0 < Q := hσ.trans_le hQ
  have prod : σ*σ ≤ P*Q := mul_le_mul hP hQ hσ.le hP0.le
  have fac : 0 < 1-4*σ*w/(P*Q) := by
    apply sub_pos.mpr
    apply (div_lt_one (mul_pos hP0 hQ0)).mpr
    nlinarith
  have difference : (Z-F Z)-(Zstar-F Zstar)=(Z-Zstar)*(1-4*σ*w/(P*Q)) := by
    dsimp [F,P,Q]
    field_simp
    ring
  have sumLower : F Z ≤ Z := by
    have h1 := le_max_left ((V+w*Z)/P-g) 0
    have h2 := le_max_left (w*Z/P-g) 0
    have hs : (V+w*Z)/P-g+3*(w*Z/P-g)=F Z := by
      dsimp [F,P]
      field_simp
      ring
    change Z=max ((V+w*Z)/P-g) 0+3*max (w*Z/P-g) 0 at fixed
    linarith
  have starSign : (F Zstar-Zstar)*Q*Pstar=4*σ*Zstar*(w-wstar) := by
    change (1-σ/Q-4*g-Zstar)*Q*Pstar=_
    have hQeq : Q-Pstar=4*Zstar*(w-wstar) := by dsimp [Q]; nlinarith [poolstar]
    have ha : Zstar*Pstar=Pstar-σ-4*g*Pstar := by rw [allstar]; field_simp
    field_simp
    linear_combination -Q*ha+σ*hQeq
  constructor
  · intro hww
    have hFs : 0 < F Zstar-Zstar := by
      have hh : 0 < 4*σ*Zstar*(w-wstar) := by positivity
      rw [← starSign] at hh
      exact (mul_pos_iff_of_pos_right hQ0).mp
        ((mul_pos_iff_of_pos_right hPstar).mp hh)
    have hz : Zstar < Z := by
      by_contra hn
      have hzle := le_of_not_gt hn
      have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hzle) fac.le
      linarith only [difference,hh,hFs,sumLower]
    have hzmul : wstar*Zstar < w*Z := by
      have hh := mul_lt_mul_of_pos_right hww hZstar
      have hh' := mul_le_mul_of_nonneg_left hz.le hw
      linarith
    have ratio : θ < w*Z/P := by
      apply (lt_div_iff₀ hP0).mpr
      have hbase : (1-4*θ)*(wstar*Zstar)=θ*(σ+V) := by
        have hp : Pstar*(1-4*θ)=σ+V := by dsimp [Pstar]; field_simp
        rw [cross]; linear_combination θ*hp
      have hm := mul_lt_mul_of_pos_left hzmul hden
      change θ*(σ+V+4*w*Z) < w*Z
      nlinarith only [hm,hbase]
    exact lt_max_of_lt_left (by dsimp [θ] at ratio; linarith)
  · intro aware
    have ratio : α < w*Z/P-g := (lt_max_iff.mp aware).resolve_right (not_lt.mpr hα.le)
    have active : 0 < w*Z/P-g := hα.trans ratio
    have activeCue : 0 ≤ (V+w*Z)/P-g := by
      have hh : 0 ≤ V/P := div_nonneg hV hP0.le
      rw [add_div]; linarith
    have exactSum : Z=F Z := by
      rw [max_eq_left active.le,max_eq_left activeCue] at fixed
      change Z=(V+w*Z)/P-g+3*(w*Z/P-g) at fixed
      apply fixed.trans
      change (V+w*Z)/P-g+3*(w*Z/P-g)=1-σ/P-4*g
      field_simp
      dsimp [P]
      ring
    by_contra hn
    have hww : w ≤ wstar := le_of_not_gt hn
    have hFs : F Zstar-Zstar ≤ 0 := by
      have hh : 4*σ*Zstar*(w-wstar) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (by positivity) (sub_nonpos.mpr hww)
      rw [← starSign] at hh
      by_contra hn
      have positive := mul_pos (mul_pos (lt_of_not_ge hn) hQ0) hPstar
      linarith only [positive,hh]
    have hz : Z ≤ Zstar := by
      by_contra hz
      have hh := mul_pos (sub_pos.mpr (lt_of_not_ge hz)) fac
      linarith only [difference,hh,hFs,exactSum]
    have hm : w*Z ≤ wstar*Zstar := mul_le_mul hww hz hZ hwstar.le
    have hbase : (1-4*θ)*(wstar*Zstar)=θ*(σ+V) := by
      have hp : Pstar*(1-4*θ)=σ+V := by dsimp [Pstar]; field_simp
      rw [cross]; linear_combination θ*hp
    have hh := mul_le_mul_of_nonneg_left hm hden.le
    have rle : w*Z/P ≤ θ := by
      apply (div_le_iff₀ hP0).mpr
      change w*Z ≤ θ*(σ+V+4*w*Z)
      nlinarith only [hh,hbase]
    dsimp [θ] at rle
    linarith

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- The full N-content comparison for an arbitrary query intensity is
constructed by contraction. The external cue does not enter its Lipschitz
constant; the pool still contains every receiver. -/
theorem query_fixed {N : ℕ} {σ g V M : ℝ} (hσ : 0 < σ) (hg : 0 < g)
    (hg1 : g < 1) (hM : 0 ≤ M) (W : Fin N → Fin N → ℝ) (p : Fin N)
    (rows : ∀ i, ∑ j, |W i j| ≤ M) (hL : (N+1)*M/σ < 1) :
    ∃ x : Fin N → ℝ,
      normalizedTarget σ g (PageReductions.Query.raw V W p x)=x ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ 1-g) ∧
      ∀ y, normalizedTarget σ g (PageReductions.Query.raw V W p y)=y → y=x := by
  let F := fun x ↦ normalizedTarget σ g (PageReductions.Query.raw V W p x)
  have hnon : 0 ≤ (N+1)*M/σ := by positivity
  have lip (x y : Fin N → ℝ) : ‖F x-F y‖ ≤ ((N+1)*M/σ)*‖x-y‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hnon (norm_nonneg _))).mpr
    intro i
    rw [Real.norm_eq_abs]
    have hh := normalizedTarget_lipschitz (g := g) hσ
      (PageReductions.Query.raw V W p x) (PageReductions.Query.raw V W p y)
      (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) i
    have hs : ∑ j, |PageReductions.Query.raw V W p x j-PageReductions.Query.raw V W p y j| ≤
        N*(M*‖x-y‖) := by
      simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦
        PageReductions.Query.raw_lipschitz V W p rows x y j)
    apply hh.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
    have extra : 0 ≤ M*‖x-y‖/σ := by positivity
    convert (le_add_of_nonneg_right extra :
      (N:ℝ)*(M*‖x-y‖/σ) ≤ (N:ℝ)*(M*‖x-y‖/σ)+M*‖x-y‖/σ) using 1 <;> ring
  have hc : ContractingWith ⟨(N+1)*M/σ,hnon⟩ F :=
    ⟨hL,LipschitzWith.of_dist_le_mul (fun x y ↦ by
      change dist (F x) (F y) ≤ ((N+1)*M/σ)*dist x y
      simpa only [dist_eq_norm] using lip x y)⟩
  let x := hc.fixedPoint F
  have hx : F x=x := hc.fixedPoint_isFixedPt
  refine ⟨x,hx,?_,fun y hy ↦ hc.fixedPoint_unique hy⟩
  intro i
  rw [← hx]
  have h := normalizedTarget_bounds σ g (PageReductions.Query.raw V W p x) i hσ hg hg1
    (fun _ ↦ le_max_right _ _)
  exact ⟨h.1,h.2.le⟩

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- P2 on the complete N-content matrix: four symmetric receivers and
predictors, all other rows and columns zero. Inactive partners and arbitrary
nonnegative cue intensity are included; their fixed point is constructed. -/
theorem four_pool_threshold {N : ℕ} (S : Finset (Fin N)) (p : Fin N)
    (hp : p ∈ S) (hcard : S.card=4) {σ g α V w : ℝ}
    (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1) (hα : 0 < α)
    (hV : 0 ≤ V) (hw : 0 ≤ w) (hθ : 4*(g+α) < 1)
    (hL : (N+1)*(4*w)/σ < 1) :
    let W := fun i j ↦ if i ∈ S ∧ j ∈ S then w else 0
    let Pstar := (σ+V)/(1-4*(g+α))
    let Zstar := 4*α+V/Pstar
    let wstar := (g+α)*Pstar/Zstar
    ∃ x : Fin N → ℝ, normalizedTarget σ g (PageReductions.Query.raw V W p x)=x ∧
      (∀ y, normalizedTarget σ g (PageReductions.Query.raw V W p y)=y → y=x) ∧
      (∀ i, i ∉ S → x i=0) ∧
      ∀ q ∈ S, q ≠ p → (wstar < w ↔ α < x q) := by
  classical
  intro W Pstar Zstar wstar
  have rows (i) : ∑ j, |W i j| ≤ 4*w := by
    by_cases hi : i ∈ S
    · simp only [W,hi,true_and,abs_ite,abs_of_nonneg hw,abs_zero]
      simp [Finset.sum_ite_mem,hcard]
    · simp [W,hi,hw]
  obtain ⟨x,hx,hxb,unique⟩ := query_fixed (V := V) hσ hg hg1 (by positivity : 0 ≤ 4*w) W p rows hL
  let Z := ∑ j ∈ S, x j
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun j _ ↦ (hxb j).1)
  have raw (i) : PageReductions.Query.raw V W p x i =
      if i ∈ S then (if i=p then V else 0)+w*Z else 0 := by
    have sum (hi : i ∈ S) : ∑ j, W i j*x j=w*Z := by
      simp only [W,hi,true_and,ite_mul,zero_mul]
      simp only [Finset.sum_ite_mem,Finset.univ_inter,← Finset.mul_sum,Z]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      unfold PageReductions.Query.raw
      rw [sum hi,max_eq_left]
      split_ifs <;> positivity
    · have hip : i ≠ p := by rintro rfl; contradiction
      simp [PageReductions.Query.raw,W,hi,hip]
  have sumRaw : ∑ i, PageReductions.Query.raw V W p x i=V+4*w*Z := by
    simp only [raw,Finset.sum_ite_mem,Finset.sum_add_distrib]
    simp [hp,hcard]
    ring
  have xi (i) (hi : i ∈ S) : x i=
      max (((if i=p then V else 0)+w*Z)/(σ+V+4*w*Z)-g) 0 := by
    have hh := congrFun hx i
    unfold normalizedTarget pool at hh
    rw [sumRaw,raw,ite_eq_left hi] at hh
    simpa only [add_assoc] using hh.symm
  have sumFixed : Z=max ((V+w*Z)/(σ+V+4*w*Z)-g) 0+
      3*max (w*Z/(σ+V+4*w*Z)-g) 0 := by
    have he : (S.erase p).card=3 := by rw [Finset.card_erase_of_mem hp,hcard]
    have hh : ∀ i ∈ S.erase p, x i=max (w*Z/(σ+V+4*w*Z)-g) 0 := by
      intro i hi
      rw [xi i (Finset.mem_of_mem_erase hi),ite_eq_right (Finset.ne_of_mem_erase hi),zero_add]
    calc
      Z = (∑ i ∈ S.erase p,x i)+x p := (Finset.sum_erase_add _ _ hp).symm
      _ = 3*max (w*Z/(σ+V+4*w*Z)-g) 0+
          max ((V+w*Z)/(σ+V+4*w*Z)-g) 0 := by
        rw [Finset.sum_congr rfl hh]
        simp [Finset.sum_const,he,nsmul_eq_mul,xi p hp]
      _ = _ := by ring
  have hN : 4 ≤ N := by simpa only [hcard,Finset.card_univ,Fintype.card_fin] using S.card_le_univ
  have hc : 20*w < σ := by
    have hh := (div_lt_one hσ).mp hL
    have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hn) hw]
  have threshold := symmetric_threshold hσ hg hα hV hw hθ hc hZ sumFixed
  refine ⟨x,hx,unique,?_,?_⟩
  · intro i hi
    have hh := congrFun hx i
    simpa only [normalizedTarget,raw,ite_eq_right hi,zero_div,zero_sub,
      max_eq_right (neg_nonpos.mpr hg.le)] using hh.symm
  · intro q hq hqp
    rw [xi q hq,ite_eq_right hqp,zero_add]
    exact threshold

end
end MindFormal.PageConsequences
