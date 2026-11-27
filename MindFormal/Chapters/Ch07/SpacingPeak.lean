import MindFormal.Chapters.Ch07.SpacingSpectrum
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! SP10--SP11: the global maximum for every finite positive slow-rate mixture,
and the strict movement of its interior root as residual activity decays. -/
namespace MindFormal
noncomputable section
open Set Filter
open scoped BigOperators
namespace SpacingPeak
variable {L : Type*} [Fintype L]

def score (K0 p D P : ℝ) (rate A : L → ℝ) (ell : ℝ) :=
  K0+P*Real.exp p+(∑ l, A l*Real.exp (-rate l*ell))-(D-P)*Real.exp (-ell)
def balance (D P : ℝ) (rate A : L → ℝ) (ell : ℝ) :=
  D-P-∑ l, rate l*A l*Real.exp ((1-rate l)*ell)

theorem score_deriv (K0 p D P : ℝ) (rate A : L → ℝ) (ell : ℝ) :
    HasDerivAt (score K0 p D P rate A) (Real.exp (-ell)*balance D P rate A ell) ell := by
  have hs := HasDerivAt.fun_sum (fun l (_ : l ∈ (Finset.univ : Finset L)) ↦
    (((hasDerivAt_id ell).const_mul (-rate l)).exp).const_mul (A l))
  convert ((hs.const_add (K0+P*Real.exp p)).sub
    (((hasDerivAt_id ell).neg.exp).const_mul (D-P))) using 1
  · rfl
  · dsimp only [balance,id_eq,Pi.neg_apply]
    have he (l : L) : Real.exp (-ell)*Real.exp ((1-rate l)*ell)=
        Real.exp (-rate l*ell) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [mul_one]
    rw [mul_sub,Finset.mul_sum]
    have hs' : (∑ l, A l*(Real.exp (-rate l*ell)*(-rate l)))=
        -(∑ l, Real.exp (-ell)*(rate l*A l*Real.exp ((1-rate l)*ell))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [show -(Real.exp (-ell)*(rate l*A l*Real.exp ((1-rate l)*ell)))=
        -(rate l*A l*(Real.exp (-ell)*Real.exp ((1-rate l)*ell))) by ring,he]
      ring
    rw [hs']
    ring

theorem balance_antitone [Nonempty L] (D P : ℝ) (rate A : L → ℝ)
    (hrate : ∀ l, 0 < rate l ∧ rate l < 1) (hA : ∀ l, 0 < A l) :
    StrictAnti (balance D P rate A) := by
  intro x y hxy
  have hs : (∑ l, rate l*A l*Real.exp ((1-rate l)*x)) <
      ∑ l, rate l*A l*Real.exp ((1-rate l)*y) := by
    apply Finset.sum_lt_sum
    · intro l _
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        nlinarith [(hrate l).2])) (mul_pos (hrate l).1 (hA l)).le
    · let l := Classical.choice (inferInstance : Nonempty L)
      exact ⟨l,Finset.mem_univ l,mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.mpr (by nlinarith [(hrate l).2])) (mul_pos (hrate l).1 (hA l))⟩
  unfold balance
  linarith

/-- Existence and uniqueness of the interior stationary gap use a finite
bracket, not an assumed root or optimizer. -/
theorem root [Nonempty L] {D P : ℝ} (rate A : L → ℝ)
    (hrate : ∀ l, 0 < rate l ∧ rate l < 1) (hA : ∀ l, 0 < A l)
    (interior : ∑ l, rate l*A l < D-P) :
    ∃! ell : ℝ, 0 < ell ∧ balance D P rate A ell=0 := by
  classical
  let l := Classical.choice (inferInstance : Nonempty L)
  let c := rate l*A l
  let k := 1-rate l
  have hc : 0 < c := mul_pos (hrate l).1 (hA l)
  have hk : 0 < k := by dsimp only [k]; linarith [(hrate l).2]
  let B := (|D-P|+1)/(c*k)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hbig : D-P < c*Real.exp (k*B) := by
    have he := Real.add_one_le_exp (k*B)
    have hi := mul_le_mul_of_nonneg_left he hc.le
    have heq : c*(k*B)=|D-P|+1 := by dsimp only [B]; field_simp
    have hab := le_abs_self (D-P)
    nlinarith
  have hs : c*Real.exp (k*B) ≤ ∑ l, rate l*A l*Real.exp ((1-rate l)*B) := by
    change rate l*A l*Real.exp ((1-rate l)*B) ≤ _
    exact Finset.single_le_sum (f := fun j ↦ rate j*A j*Real.exp ((1-rate j)*B)) (fun j _ ↦
      mul_nonneg (mul_pos (hrate j).1 (hA j)).le (Real.exp_pos _).le) (Finset.mem_univ l)
  have hzero : 0 < balance D P rate A 0 := by simpa [balance] using sub_pos.mpr interior
  have hneg : balance D P rate A B < 0 := by unfold balance; linarith
  have hcont : Continuous (balance D P rate A) := by unfold balance; fun_prop
  obtain ⟨ell,hell,heq⟩ := intermediate_value_Icc' hB.le hcont.continuousOn
    ⟨hneg.le,hzero.le⟩
  have hell0 : 0 < ell := by
    rcases hell.1.eq_or_lt with he | he
    · rw [← he] at heq
      linarith
    · exact he
  refine ⟨ell,⟨hell0,heq⟩,fun x hx ↦ ?_⟩
  exact (balance_antitone D P rate A hrate hA).injective (hx.2.trans heq.symm)

/-- On the two sides of its unique stationary gap the explicit score
strictly increases then strictly decreases, proving global uniqueness. -/
theorem global_peak [Nonempty L] {D P K0 p ell : ℝ} (rate A : L → ℝ)
    (hrate : ∀ l, 0 < rate l ∧ rate l < 1) (hA : ∀ l, 0 < A l)
    (hell : 0 < ell) (hroot : balance D P rate A ell=0) :
    ∀ x, 0 ≤ x → x ≠ ell → score K0 p D P rate A x < score K0 p D P rate A ell := by
  have hb := balance_antitone D P rate A hrate hA
  have hi : StrictMonoOn (score K0 p D P rate A) (Icc 0 ell) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold score;fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    rw [(score_deriv K0 p D P rate A x).deriv]
    exact mul_pos (Real.exp_pos _) (by have h := hb hx.2; rw [hroot] at h;exact h)
  have hd : StrictAntiOn (score K0 p D P rate A) (Ici ell) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (by unfold score;fun_prop)
    intro x hx
    rw [interior_Ici] at hx
    rw [(score_deriv K0 p D P rate A x).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by have h := hb hx;rw [hroot] at h;exact h)
  intro x hx hne
  rcases lt_or_gt_of_ne hne with he | he
  · exact hi ⟨hx,he.le⟩ ⟨hell.le,le_rfl⟩ he
  · exact hd (by simp : ell ∈ Ici ell) he.le he

theorem zero_peak [Nonempty L] {D P K0 p : ℝ} (rate A : L → ℝ)
    (hrate : ∀ l, 0 < rate l ∧ rate l < 1) (hA : ∀ l, 0 < A l)
    (boundary : D-P ≤ ∑ l, rate l*A l) :
    ∀ x, 0 < x → score K0 p D P rate A x < score K0 p D P rate A 0 := by
  have hb := balance_antitone D P rate A hrate hA
  have hzero : balance D P rate A 0 ≤ 0 := by simpa [balance] using sub_nonpos.mpr boundary
  have hd : StrictAntiOn (score K0 p D P rate A) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (by unfold score;fun_prop)
    intro x hx
    rw [interior_Ici] at hx
    rw [(score_deriv K0 p D P rate A x).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) ((hb hx).trans_le hzero)
  intro x hx
  exact hd (by simp : (0:ℝ) ∈ Ici 0) hx.le hx

/-- For any two delays, positive residual activity decays strictly; the
unique interior root then moves strictly later. No optimizer is supplied. -/
theorem later [Nonempty L] {D P0 delta1 delta2 ell1 ell2 : ℝ} (rate A : L → ℝ)
    (hrate : ∀ l, 0 < rate l ∧ rate l < 1) (hA : ∀ l, 0 < A l)
    (hP : 0 < P0) (hdelay : delta1 < delta2)
    (root1 : balance D (P0*Real.exp (-delta1)) rate A ell1=0)
    (root2 : balance D (P0*Real.exp (-delta2)) rate A ell2=0) : ell1 < ell2 := by
  have hres := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith : -delta2 < -delta1)) hP
  have hb := balance_antitone D (P0*Real.exp (-delta2)) rate A hrate hA
  have hpos : 0 < balance D (P0*Real.exp (-delta2)) rate A ell1 := by
    unfold balance at *
    linarith
  by_contra hn
  have he := hb.antitone (le_of_not_gt hn)
  rw [root2] at he
  linarith

/-- The interior test is necessary as well as sufficient for a strict
unique global best gap, on the entire nonnegative design domain. -/
theorem interior_iff [Nonempty L] {D P K0 p : ℝ} (rate A : L → ℝ)
    (hrate : ∀ l, 0 < rate l ∧ rate l < 1) (hA : ∀ l, 0 < A l) :
    (∃ ell, 0 < ell ∧ ∀ x, 0 ≤ x → x ≠ ell →
      score K0 p D P rate A x < score K0 p D P rate A ell) ↔
      (∑ l, rate l*A l < D-P) := by
  constructor
  · rintro ⟨ell,hell,hbest⟩
    by_contra hn
    have h0 := zero_peak (K0 := K0) (p := p) rate A hrate hA (le_of_not_gt hn) ell hell
    have he := hbest 0 le_rfl hell.ne
    linarith
  · intro hi
    obtain ⟨ell,⟨hell,hroot⟩,_⟩ := root rate A hrate hA hi
    exact ⟨ell,hell,global_peak rate A hrate hA hell hroot⟩

/-- The two interior maxima themselves are derived before their order. -/
theorem later_maxima [Nonempty L] {D P0 K0 p delta1 delta2 : ℝ} (rate A : L → ℝ)
    (hrate : ∀ l, 0 < rate l ∧ rate l < 1) (hA : ∀ l, 0 < A l)
    (hP : 0 < P0) (hdelay : delta1 < delta2)
    (interior : ∑ l, rate l*A l < D-P0*Real.exp (-delta1)) :
    ∃ ell1 ell2, 0 < ell1 ∧ ell1 < ell2 ∧
      balance D (P0*Real.exp (-delta1)) rate A ell1=0 ∧
      balance D (P0*Real.exp (-delta2)) rate A ell2=0 ∧
      (∀ x, 0 ≤ x → x ≠ ell1 → score K0 p D (P0*Real.exp (-delta1)) rate A x <
        score K0 p D (P0*Real.exp (-delta1)) rate A ell1) ∧
      (∀ x, 0 ≤ x → x ≠ ell2 → score K0 p D (P0*Real.exp (-delta2)) rate A x <
        score K0 p D (P0*Real.exp (-delta2)) rate A ell2) := by
  have hres := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith : -delta2 < -delta1)) hP
  obtain ⟨ell1,⟨h1,r1⟩,_⟩ := root rate A hrate hA interior
  obtain ⟨ell2,⟨h2,r2⟩,_⟩ := root rate A hrate hA (by linarith :
    ∑ l, rate l*A l < D-P0*Real.exp (-delta2))
  exact ⟨ell1,ell2,h1,later rate A hrate hA hP hdelay r1 r2,r1,r2,
    global_peak rate A hrate hA h1 r1,global_peak rate A hrate hA h2 r2⟩

end SpacingPeak
end
end MindFormal
