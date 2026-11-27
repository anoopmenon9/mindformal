import MindFormal.Chapters.Ch07.LogarithmicPractice
import MindFormal.Chapters.Ch07.RateSpectra
import Mathlib.Analysis.Calculus.MeanValue
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! LI2.4--5: finite components, sharp logarithmic remainder and a fixed
midpoint/tail quadrature on the whole practice window. -/
namespace MindFormal.FinitePracticePower
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem log_remainder {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    0 ≤ -Real.log (1-v)-v ∧ -Real.log (1-v)-v ≤ v^2/(2*(1-v)) := by
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1-v by linarith)
  refine ⟨by linarith, ?_⟩
  let B : ℝ → ℝ := fun u ↦ u^2/(2*(1-u))+Real.log (1-u)+u
  have hd u (hu : u ∈ Icc 0 v) : HasDerivAt B (u^2/(2*(1-u)^2)) u := by
    have hn : 1-u ≠ 0 := by linarith [hu.2]
    have hden : 2*(1-u) ≠ 0 := mul_ne_zero (by norm_num) hn
    convert ((((hasDerivAt_id u).pow 2).div
      (((hasDerivAt_id u).const_sub 1).const_mul 2) hden).add
      (((hasDerivAt_id u).const_sub 1).log hn)).add (hasDerivAt_id u) using 1
    · rfl
    · dsimp only [id_eq,Pi.pow_apply]
      field_simp
      ring
  have hm : MonotoneOn B (Icc 0 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    · intro u hu
      exact (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    intro u hu
    rw [(hd u (interior_subset hu)).deriv]
    positivity
  have h := hm (show (0:ℝ) ∈ Icc 0 v from ⟨le_rfl,hv⟩) ⟨hv,le_rfl⟩ hv
  simp [B] at h
  linarith

def deficit {L : Type*} [Fintype L] (nu A : ℝ) (w rate : L → ℝ) (N : ℝ) :=
  ∑ j, LogarithmicPractice.curve nu 0 (nu*A*w j) (rate j) N

def linear {L : Type*} [Fintype L] (A : ℝ) (w rate : L → ℝ) (N : ℝ) :=
  A*∑ j, w j*Real.exp (-rate j*N)

def logBill {L : Type*} [Fintype L] (nu A wmax : ℝ) (w : L → ℝ) :=
  nu*A^2*(∑ j, (w j)^2)/(2*(1-nu*A*wmax))

theorem components {L : Type*} [Fintype L] {nu A wmax N : ℝ} (w rate : L → ℝ)
    (hn : 0 < nu) (hA : 0 < A) (hw : ∀ j, 0 ≤ w j) (hm : ∀ j, w j ≤ wmax)
    (hamp : nu*A*wmax < 1) (hr : ∀ j, 0 ≤ rate j) (hN : 0 ≤ N) :
    0 ≤ deficit nu A w rate N-linear A w rate N ∧
    deficit nu A w rate N-linear A w rate N ≤ logBill nu A wmax w := by
  have he j : 0 < Real.exp (-rate j*N) ∧ Real.exp (-rate j*N) ≤ 1 :=
    ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by nlinarith [hr j])⟩
  have hz j : 0 ≤ nu*A*w j := mul_nonneg (mul_pos hn hA).le (hw j)
  have hzm j : nu*A*w j ≤ nu*A*wmax := mul_le_mul_of_nonneg_left (hm j) (mul_pos hn hA).le
  have hv j : 0 ≤ nu*A*w j*Real.exp (-rate j*N) ∧
      nu*A*w j*Real.exp (-rate j*N) ≤ nu*A*wmax :=
    ⟨mul_nonneg (hz j) (he j).1.le,(mul_le_of_le_one_right (hz j) (he j).2).trans (hzm j)⟩
  have hterm j : 0 ≤ LogarithmicPractice.curve nu 0 (nu*A*w j) (rate j) N-
        A*w j*Real.exp (-rate j*N) ∧
      LogarithmicPractice.curve nu 0 (nu*A*w j) (rate j) N-
        A*w j*Real.exp (-rate j*N) ≤ nu*A^2*(w j)^2/(2*(1-nu*A*wmax)) := by
    let v := nu*A*w j*Real.exp (-rate j*N)
    have hv0 := (hv j).1
    have hv1 : v < 1 := (hv j).2.trans_lt hamp
    have h := log_remainder hv0 hv1
    have hid : LogarithmicPractice.curve nu 0 (nu*A*w j) (rate j) N-
        A*w j*Real.exp (-rate j*N)=(-Real.log (1-v)-v)/nu := by
      dsimp [LogarithmicPractice.curve,LogarithmicPractice.retained,v]
      field_simp
      ring
    rw [hid]
    refine ⟨div_nonneg h.1 hn.le,?_⟩
    have hvz : v ≤ nu*A*w j := mul_le_of_le_one_right (hz j) (he j).2
    have hsq : v^2 ≤ (nu*A*w j)^2 := sq_le_sq₀ hv0 (hz j) |>.mpr hvz
    have hq : v^2/(2*(1-v)) ≤ (nu*A*w j)^2/(2*(1-nu*A*wmax)) :=
      (div_le_div_of_nonneg_right hsq (by linarith : 0 ≤ 2*(1-v))).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith : 0 < 2*(1-nu*A*wmax))
          (by dsimp [v]; linarith [(hv j).2]))
    calc _ ≤ ((nu*A*w j)^2/(2*(1-nu*A*wmax)))/nu :=
        div_le_div_of_nonneg_right (h.2.trans hq) hn.le
      _ = _ := by field_simp
  have hid : deficit nu A w rate N-linear A w rate N =
      ∑ j, (LogarithmicPractice.curve nu 0 (nu*A*w j) (rate j) N-
        A*w j*Real.exp (-rate j*N)) := by
    simp [deficit,linear,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  rw [hid]
  refine ⟨Finset.sum_nonneg (fun j _ ↦ (hterm j).1),?_⟩
  calc _ ≤ ∑ j, nu*A^2*(w j)^2/(2*(1-nu*A*wmax)) :=
      Finset.sum_le_sum fun j _ ↦ (hterm j).2
    _ = logBill nu A wmax w := by simp [logBill,Finset.sum_div,Finset.mul_sum]

/-- The rate derivative bound, including rate zero, costs exactly N. -/
theorem kernel_lipschitz {N x y : ℝ} (hN : 0 ≤ N) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-y*N)-Real.exp (-x*N)| ≤ N*|y-x| := by
  have hd u : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (-r*N))
      (-N*Real.exp (-u*N)) (Ici 0) u := by
    convert (((hasDerivAt_id u).neg.mul_const N).exp).hasDerivWithinAt using 1 <;>
      first | rfl | (dsimp;ring)
  have hb u (hu : u ∈ Ici (0:ℝ)) : ‖-N*Real.exp (-u*N)‖ ≤ N := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hN,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right hN (Real.exp_le_one_iff.mpr (by have hu0 : 0 ≤ u := hu; nlinarith))
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun u _ ↦ hd u) hb hx hy

def binWeight {L : Type*} (p b : ℝ) (cell : ℝ → L) (j : L) :=
  ∫ r in Ioi (0:ℝ), if cell r=j then gammaDensity p b r else 0

theorem quadrature {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (cell : ℝ → L) (hcell : Measurable cell) (rate : L → ℝ)
    {p b h R N : ℝ} (hp : 0 < p) (hb : 0 < b) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hrate : ∀ j, 0 ≤ rate j)
    (midpoint : ∀ r, 0 < r → r < R → |rate (cell r)-r| ≤ h/2)
    (tail : ∀ r, R ≤ r → rate (cell r)=R) (hN : 6 ≤ N) (hN60 : N ≤ 60) :
    (∀ j, 0 ≤ binWeight p b cell j) ∧ (∑ j, binWeight p b cell j)=1 ∧
    |(∑ j, binWeight p b cell j*Real.exp (-rate j*N))-(b/(b+N))^p| ≤
      30*h+Real.exp (-6*R) := by
  classical
  let rho := gammaDensity p b
  have hpos r (hr : r ∈ Ioi (0:ℝ)) : 0 < rho r := by
    dsimp [rho,gammaDensity]
    exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos hr _))
      (Real.exp_pos _)) (Real.Gamma_pos_of_pos hp)
  have hi0 : IntegrableOn rho (Ioi 0) :=
    integrableOn_of_integral_ne_zero ((gamma_cohort (d := 0) (π0 := 0) (π1 := 0) hp hb le_rfl).1 ▸ one_ne_zero)
  have hint : (∫ r in Ioi (0:ℝ),rho r)=1 := (gamma_cohort (d := 0) (π0 := 0) (π1 := 0) hp hb le_rfl).1
  have hbin j : IntegrableOn (fun r ↦ if cell r=j then rho r else 0) (Ioi 0) := by
    exact hi0.indicator ((hcell (measurableSet_singleton j)))
  have hnon j : 0 ≤ binWeight p b cell j := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro r hr
    split_ifs <;> [exact (hpos r hr).le;exact le_rfl]
  have hsum : (∑ j, binWeight p b cell j)=1 := by
    unfold binWeight
    rw [← integral_finsetSum _ (fun j _ ↦ hbin j)]
    convert hint using 1
    congr 1
    funext r
    simp
  have hrepr : (∑ j, binWeight p b cell j*Real.exp (-rate j*N))=
      ∫ r in Ioi (0:ℝ), Real.exp (-rate (cell r)*N)*rho r := by
    simp_rw [binWeight,← integral_mul_const]
    rw [← integral_finsetSum _ (fun j _ ↦ (hbin j).mul_const _)]
    congr 1
    funext r
    simp [ite_mul]
    ring
  have hmeas : AEStronglyMeasurable (fun r ↦ Real.exp (-rate (cell r)*N)*rho r)
      (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · exact ((measurable_of_countable rate).comp hcell).neg.mul_const N |>.exp
    · dsimp only [rho]; unfold gammaDensity; fun_prop
  have hi : IntegrableOn (fun r ↦ Real.exp (-rate (cell r)*N)*rho r) (Ioi 0) := by
    apply hi0.mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (Real.exp_pos _) (hpos r hr))]
    exact mul_le_of_le_one_left (hpos r hr).le
      (Real.exp_le_one_iff.mpr (by nlinarith [hrate (cell r)]))
  have hLap : (∫ r in Ioi (0:ℝ),Real.exp (-r*N)*rho r)=(b/(b+N))^p := by
    simpa only [rho,neg_mul] using gamma_laplace (k := p) (a := b) (d := N) hp hb (by linarith)
  have hi' : IntegrableOn (fun r ↦ Real.exp (-r*N)*rho r) (Ioi 0) :=
    integrableOn_of_integral_ne_zero (hLap ▸
      (Real.rpow_pos_of_pos (div_pos hb (by linarith : 0 < b+N)) p).ne')
  have hpoint r (hr : r ∈ Ioi (0:ℝ)) :
      |(Real.exp (-rate (cell r)*N)-Real.exp (-r*N))*rho r| ≤
      (30*h+Real.exp (-6*R))*rho r := by
    rw [abs_mul,abs_of_pos (hpos r hr)]
    apply mul_le_mul_of_nonneg_right _ (hpos r hr).le
    by_cases hrR : r < R
    · have hk := kernel_lipschitz (by linarith : 0 ≤ N) hr.le (hrate (cell r))
      have he : 0 ≤ Real.exp (-6*R) := (Real.exp_pos _).le
      have hm := midpoint r hr hrR
      have hn := mul_le_mul_of_nonneg_left hm (show 0 ≤ N by linarith)
      have ht := mul_le_mul_of_nonneg_right hN60 hh
      linarith
    · have hRr := le_of_not_gt hrR
      rw [tail r hRr]
      have ha : Real.exp (-r*N) ≤ Real.exp (-R*N) := Real.exp_le_exp.mpr (by nlinarith)
      rw [abs_of_nonneg (sub_nonneg.mpr ha)]
      have he : Real.exp (-R*N) ≤ Real.exp (-6*R) := Real.exp_le_exp.mpr (by nlinarith)
      have hp' := Real.exp_pos (-r*N)
      linarith
  have hbound := norm_integral_le_of_norm_le
    (f := fun r ↦ Real.exp (-rate (cell r)*N)*rho r-Real.exp (-r*N)*rho r)
    (hi0.const_mul (30*h+Real.exp (-6*R)))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        simpa only [Real.norm_eq_abs,sub_mul] using hpoint r hr)
  rw [integral_sub hi hi',Real.norm_eq_abs,integral_const_mul,hint,mul_one] at hbound
  refine ⟨hnon,hsum,?_⟩
  rw [hrepr]
  rw [hLap] at hbound
  exact hbound

/-- The fixed finite partition and its computed weights work for every
practice count in the whole window, with LI2.5's exact error constant. -/
theorem power {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (cell : ℝ → L) (hcell : Measurable cell) (rate : L → ℝ)
    {p b h R nu A wmax : ℝ} (hp : 0 < p) (hb : 0 < b) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hn : 0 < nu) (hA : 0 < A) (hrate : ∀ j, 0 ≤ rate j)
    (midpoint : ∀ r, 0 < r → r < R → |rate (cell r)-r| ≤ h/2)
    (tail : ∀ r, R ≤ r → rate (cell r)=R)
    (hmax : ∀ j, binWeight p b cell j ≤ wmax) (hamp : nu*A*wmax < 1) :
    let w := binWeight p b cell
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j)=1 ∧
    (∀ N ∈ Icc (6:ℝ) 60,
      |deficit nu A w rate N-A*(b/(b+N))^p| ≤
        A*(30*h+Real.exp (-6*R))+logBill nu A wmax w) := by
  intro w
  have q := quadrature cell hcell rate hp hb hh hR hrate midpoint tail (N := 6) le_rfl (by norm_num)
  refine ⟨q.1,q.2.1,fun N hN ↦ ?_⟩
  have hq := (quadrature cell hcell rate hp hb hh hR hrate midpoint tail hN.1 hN.2).2.2
  have hc := components w rate hn hA q.1 hmax hamp hrate (by have hN0 : (6:ℝ) ≤ N := hN.1; linarith)
  have he : |linear A w rate N-A*(b/(b+N))^p| ≤ A*(30*h+Real.exp (-6*R)) := by
    rw [linear,← mul_sub,abs_mul,abs_of_pos hA]
    exact mul_le_mul_of_nonneg_left hq hA.le
  calc |deficit nu A w rate N-A*(b/(b+N))^p| ≤
        |deficit nu A w rate N-linear A w rate N|+|linear A w rate N-A*(b/(b+N))^p| :=
          abs_sub_le _ _ _
    _ ≤ logBill nu A wmax w+A*(30*h+Real.exp (-6*R)) := by
      rw [abs_of_nonneg hc.1]
      exact add_le_add hc.2 he
    _ = _ := add_comm _ _

/-- Apply the fixed score before taking the average of the central scores.
This theorem covers a single central individual by taking a=b, and the two
central individuals in an even group by taking their two rank indices. -/
theorem central_scores {I : Type*} (value : I → ℝ) (a b : I) (F : ℝ → ℝ)
    (branch : Set ℝ) {center eps L : ℝ} (hL : 0 ≤ L)
    (score : ∀ x ∈ branch, ∀ y ∈ branch, |F x-F y| ≤ L*|x-y|)
    (ha_branch : value a ∈ branch) (hb_branch : value b ∈ branch) (hc_branch : center ∈ branch)
    (ha : |value a-center| ≤ eps) (hb : |value b-center| ≤ eps) :
    |(F (value a)+F (value b))/2-F center| ≤ L*eps := by
  have h1 := (score (value a) ha_branch center hc_branch).trans (mul_le_mul_of_nonneg_left ha hL)
  have h2 := (score (value b) hb_branch center hc_branch).trans (mul_le_mul_of_nonneg_left hb hL)
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  apply abs_le.mpr
  constructor <;> linarith

/-- Uniform individual bands imply the same median band for every odd or
even group. The supplied rank map orders the actual already-scored data;
there is no population-mean-to-median inference. -/
theorem median {I : Type*} (value : I → ℝ) (F : ℝ → ℝ) {center eps L : ℝ}
    (hL : 0 ≤ L) (score : ∀ x y, |F x-F y| ≤ L*|x-y|)
    (band : ∀ i, |value i-center| ≤ eps) {K : ℕ} (rank : Fin K → I)
    (ordered : Monotone (fun q ↦ F (value (rank q)))) (a b : Fin K) :
    Monotone (fun q ↦ F (value (rank q))) ∧
      |(F (value (rank a))+F (value (rank b)))/2-F center| ≤ L*eps :=
  ⟨ordered,central_scores value (rank a) (rank b) F univ hL
    (fun x _ y _ ↦ score x y) (mem_univ _) (mem_univ _) (mem_univ _) (band _) (band _)⟩

end
end MindFormal.FinitePracticePower
