import Mathlib
import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9 tools: rational bounds on `e^{-x}` decided by the kernel (a degree-16 Taylor
sum at `x/16` with its remainder, raised to the 16th power), outward rounding, interval
products and convex mixtures, the band of an exponential convolution, continuous induction
and a one-sided barrier whose sign condition is needed only on the open interval. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory Finset

/-- Rounding down to the grid `2^{-64}`. -/
def rdn (q : ℚ) : ℚ := (⌊q * 2 ^ 64⌋ : ℚ) / 2 ^ 64

/-- Rounding up to the grid `2^{-64}`. -/
def rup (q : ℚ) : ℚ := (⌈q * 2 ^ 64⌉ : ℚ) / 2 ^ 64

theorem rdn_le (q : ℚ) : rdn q ≤ q := by
  unfold rdn
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem le_rup (q : ℚ) : q ≤ rup q := by
  unfold rup
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

theorem rdn_nonneg {q : ℚ} (hq : 0 ≤ q) : 0 ≤ rdn q := by
  unfold rdn
  apply div_nonneg _ (by positivity)
  exact_mod_cast Int.floor_nonneg.mpr (by positivity)

/-- The degree-16 Taylor sum of `exp` at `y`. -/
def tq (y : ℚ) : ℚ := ∑ m ∈ range 16, y ^ m / (m.factorial : ℚ)

/-- Its remainder bound for `|y| ≤ 1`. -/
def rq (y : ℚ) : ℚ := |y| ^ 16 * (17 / ((Nat.factorial 16 : ℚ) * 16))

theorem exp_taylor {y : ℚ} (hy : |y| ≤ 1) :
    ((tq y - rq y : ℚ) : ℝ) ≤ Real.exp y ∧ Real.exp y ≤ ((tq y + rq y : ℚ) : ℝ) := by
  have hy' : |(y : ℝ)| ≤ 1 := by exact_mod_cast hy
  have h := Real.exp_bound hy' (n := 16) (by norm_num)
  have ht : ((tq y : ℚ) : ℝ) = ∑ m ∈ range 16, (y : ℝ) ^ m / (m.factorial : ℝ) := by
    simp [tq]
  have hr : ((rq y : ℚ) : ℝ) = |(y : ℝ)| ^ 16 * ((Nat.succ 16 : ℕ) / ((Nat.factorial 16 : ℕ) * 16)) := by
    simp only [rq]; push_cast; norm_num
  rw [abs_le] at h
  push_cast
  rw [ht, hr]
  constructor <;> linarith [h.1, h.2]

/-- Lower base `≤ e^{-x/16}`. -/
def eBaseLo (x : ℚ) : ℚ := max (rdn (tq (-x / 16) - rq (-x / 16))) 0

/-- Upper base `≥ e^{-x/16}`. -/
def eBaseHi (x : ℚ) : ℚ := rup (tq (-x / 16) + rq (-x / 16))

/-- A kernel-decidable lower bound on `e^{-x}` for `x ≥ 0`. -/
def eLo (x : ℚ) : ℚ := if x ≤ 16 then rdn (eBaseLo x ^ 16) else 0

/-- The upper bound at `16`. -/
def eHi16 : ℚ := rup (eBaseHi 16 ^ 16)

/-- A kernel-decidable upper bound on `e^{-x}` for `x ≥ 0`. -/
def eHi (x : ℚ) : ℚ := if x ≤ 16 then rup (eBaseHi x ^ 16) else if x < 64 then eHi16 else rup (eHi16 ^ 4)

theorem exp_sixteenth (x : ℝ) : Real.exp (-x) = Real.exp (-x / 16) ^ 16 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem base_bounds {x : ℚ} (h0 : 0 ≤ x) (h16 : x ≤ 16) :
    ((eBaseLo x : ℚ) : ℝ) ≤ Real.exp (-(x : ℝ) / 16) ∧ Real.exp (-(x : ℝ) / 16) ≤ eBaseHi x := by
  have hy : |(-x / 16 : ℚ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have h := exp_taylor hy
  have hc : ((-x / 16 : ℚ) : ℝ) = -(x : ℝ) / 16 := by push_cast; ring
  rw [hc] at h
  constructor
  · unfold eBaseLo
    push_cast
    apply max_le _ (Real.exp_pos _).le
    exact (by exact_mod_cast rdn_le _ : ((rdn (tq (-x / 16) - rq (-x / 16)) : ℚ) : ℝ) ≤
      ((tq (-x / 16) - rq (-x / 16) : ℚ) : ℝ)).trans h.1
  · unfold eBaseHi
    exact h.2.trans (by exact_mod_cast le_rup _)

theorem eLo_le {x : ℚ} (h0 : 0 ≤ x) : ((eLo x : ℚ) : ℝ) ≤ Real.exp (-(x : ℝ)) := by
  unfold eLo
  split_ifs with h16
  · have hb := (base_bounds h0 h16).1
    have hb0 : (0 : ℝ) ≤ eBaseLo x := by
      have : (0 : ℚ) ≤ eBaseLo x := le_max_right _ _
      exact_mod_cast this
    rw [exp_sixteenth]
    have h1 : ((rdn (eBaseLo x ^ 16) : ℚ) : ℝ) ≤ ((eBaseLo x ^ 16 : ℚ) : ℝ) := by
      exact_mod_cast rdn_le _
    push_cast at h1
    exact h1.trans (pow_le_pow_left₀ hb0 hb 16)
  · push_cast; exact (Real.exp_pos _).le

theorem eLo_nonneg (x : ℚ) : 0 ≤ eLo x := by
  unfold eLo
  split_ifs
  · exact rdn_nonneg (pow_nonneg (le_max_right _ _) 16)
  · exact le_rfl

theorem le_eHi {x : ℚ} (h0 : 0 ≤ x) : Real.exp (-(x : ℝ)) ≤ ((eHi x : ℚ) : ℝ) := by
  have h16 : Real.exp (-(16 : ℝ)) ≤ ((eHi16 : ℚ) : ℝ) := by
    have hb := (base_bounds (x := 16) (by norm_num) le_rfl).2
    rw [exp_sixteenth]
    unfold eHi16
    have h1 : ((eBaseHi 16 ^ 16 : ℚ) : ℝ) ≤ ((rup (eBaseHi 16 ^ 16) : ℚ) : ℝ) := by
      exact_mod_cast le_rup _
    push_cast at h1 hb ⊢
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hb 16).trans h1
  unfold eHi
  split_ifs with ha hb
  · have hb := (base_bounds h0 ha).2
    rw [exp_sixteenth]
    have h1 : ((eBaseHi x ^ 16 : ℚ) : ℝ) ≤ ((rup (eBaseHi x ^ 16) : ℚ) : ℝ) := by
      exact_mod_cast le_rup _
    push_cast at h1
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hb 16).trans h1
  · have : (16 : ℝ) ≤ x := by exact_mod_cast (not_le.mp ha).le
    exact (Real.exp_le_exp.mpr (by linarith)).trans h16
  · have : (64 : ℝ) ≤ x := by exact_mod_cast not_lt.mp hb
    have h64 : Real.exp (-(x : ℝ)) ≤ Real.exp (-(16 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
    have h1 : ((eHi16 ^ 4 : ℚ) : ℝ) ≤ ((rup (eHi16 ^ 4) : ℚ) : ℝ) := by exact_mod_cast le_rup _
    push_cast at h1
    exact h64.trans ((pow_le_pow_left₀ (Real.exp_pos _).le h16 4).trans h1)

/-- The four corner products. -/
def pmin (al ah bl bh : ℚ) : ℚ := min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh))
def pmax (al ah bl bh : ℚ) : ℚ := max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh))

theorem mul_between {c b l h : ℝ} (hl : l ≤ b) (hh : b ≤ h) :
    min (c * l) (c * h) ≤ c * b ∧ c * b ≤ max (c * l) (c * h) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hc),
      (mul_le_mul_of_nonneg_left hh hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hh hc),
      (mul_le_mul_of_nonpos_left hl hc).trans (le_max_left _ _)⟩

theorem prod_mem {a b : ℝ} {al ah bl bh : ℚ} (ha : (al : ℝ) ≤ a ∧ a ≤ ah) (hb : (bl : ℝ) ≤ b ∧ b ≤ bh) :
    ((pmin al ah bl bh : ℚ) : ℝ) ≤ a * b ∧ a * b ≤ ((pmax al ah bl bh : ℚ) : ℝ) := by
  have h1 := mul_between (c := b) ha.1 ha.2
  have h2 := mul_between (c := (al : ℝ)) hb.1 hb.2
  have h3 := mul_between (c := (ah : ℝ)) hb.1 hb.2
  simp only [pmin, pmax]
  push_cast
  rw [mul_comm a b]
  rw [mul_comm b (al : ℝ), mul_comm b (ah : ℝ)] at h1
  constructor
  · exact le_trans (le_min ((min_le_left _ _).trans h2.1) ((min_le_right _ _).trans h3.1)) h1.1
  · exact h1.2.trans (max_le (h2.2.trans (le_max_left _ _)) (h3.2.trans (le_max_right _ _)))

/-- A convex mixture `E m + (1-E) T`. -/
def mix (E m T : ℚ) : ℚ := E * m + (1 - E) * T

theorem mix_lo {E m T El Eh ml Tl : ℝ} (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hEl : El ≤ E) (hEh : E ≤ Eh)
    (hm : ml ≤ m) (hT : Tl ≤ T) :
    min (El * ml + (1 - El) * Tl) (Eh * ml + (1 - Eh) * Tl) ≤ E * m + (1 - E) * T := by
  have h1 : E * ml + (1 - E) * Tl ≤ E * m + (1 - E) * T := by nlinarith
  have h2 := mul_between (c := ml - Tl) hEl hEh
  refine le_trans ?_ h1
  have e1 : El * ml + (1 - El) * Tl = Tl + (ml - Tl) * El := by ring
  have e2 : Eh * ml + (1 - Eh) * Tl = Tl + (ml - Tl) * Eh := by ring
  have e3 : E * ml + (1 - E) * Tl = Tl + (ml - Tl) * E := by ring
  rw [e1, e2, e3, min_add_add_left]
  linarith [h2.1]

theorem mix_hi {E m T El Eh mh Th : ℝ} (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hEl : El ≤ E) (hEh : E ≤ Eh)
    (hm : m ≤ mh) (hT : T ≤ Th) :
    E * m + (1 - E) * T ≤ max (El * mh + (1 - El) * Th) (Eh * mh + (1 - Eh) * Th) := by
  have h1 : E * m + (1 - E) * T ≤ E * mh + (1 - E) * Th := by nlinarith
  have h2 := mul_between (c := mh - Th) hEl hEh
  refine le_trans h1 ?_
  have e1 : El * mh + (1 - El) * Th = Th + (mh - Th) * El := by ring
  have e2 : Eh * mh + (1 - Eh) * Th = Th + (mh - Th) * Eh := by ring
  have e3 : E * mh + (1 - E) * Th = Th + (mh - Th) * E := by ring
  rw [e1, e2, e3, max_add_add_left]
  linarith [h2.2]

/-- A target between `lo` and `hi` on `(0,s)` keeps the convolution between the two
exponential mixtures of its start with `lo` and `hi`. -/
theorem expConv_band {ν x₀ s lo hi : ℝ} {T : ℝ → ℝ} (hν : 0 < ν) (hs : 0 ≤ s)
    (hT : IntervalIntegrable T volume 0 s) (hlo : ∀ w ∈ Ioo 0 s, lo ≤ T w)
    (hhi : ∀ w ∈ Ioo 0 s, T w ≤ hi) :
    Real.exp (-ν * s) * x₀ + (1 - Real.exp (-ν * s)) * lo ≤ expConv ν x₀ T s ∧
      expConv ν x₀ T s ≤ Real.exp (-ν * s) * x₀ + (1 - Real.exp (-ν * s)) * hi := by
  have hk := expKernel_integral hν s
  have hcont : Continuous fun w ↦ Real.exp (-ν * (s - w)) := by fun_prop
  have hTi : IntervalIntegrable (fun w ↦ Real.exp (-ν * (s - w)) * T w) volume 0 s :=
    hT.continuousOn_mul hcont.continuousOn
  have hc (c : ℝ) : ν * ∫ w in (0:ℝ)..s, Real.exp (-ν * (s - w)) * c =
      (1 - Real.exp (-ν * s)) * c := by
    rw [intervalIntegral.integral_mul_const, ← mul_assoc, hk]
  have hci (c : ℝ) : IntervalIntegrable (fun w ↦ Real.exp (-ν * (s - w)) * c) volume 0 s :=
    (hcont.mul continuous_const).intervalIntegrable _ _
  have h1 : ∫ w in (0:ℝ)..s, Real.exp (-ν * (s - w)) * lo ≤
      ∫ w in (0:ℝ)..s, Real.exp (-ν * (s - w)) * T w :=
    intervalIntegral.integral_mono_on_of_le_Ioo hs (hci lo) hTi fun w hw ↦
      mul_le_mul_of_nonneg_left (hlo w hw) (Real.exp_pos _).le
  have h2 : ∫ w in (0:ℝ)..s, Real.exp (-ν * (s - w)) * T w ≤
      ∫ w in (0:ℝ)..s, Real.exp (-ν * (s - w)) * hi :=
    intervalIntegral.integral_mono_on_of_le_Ioo hs hTi (hci hi) fun w hw ↦
      mul_le_mul_of_nonneg_left (hhi w hw) (Real.exp_pos _).le
  rw [expConv_eq]
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hν.le
    rw [hc] at this; linarith
  · have := mul_le_mul_of_nonneg_left h2 hν.le
    rw [hc] at this; linarith

/-- Continuous induction: when the failure set of `Q` is closed and `Q` at each time
of `[a,b]` follows from `Q` on the half-open interval before it, `Q` holds on `[a,b]`. -/
theorem bootstrap_Icc {a b : ℝ} (Q : ℝ → Prop) (hc : IsClosed {s | ¬ Q s})
    (hstep : ∀ σ ∈ Icc a b, (∀ s ∈ Ico a σ, Q s) → Q σ) : ∀ s ∈ Icc a b, Q s := by
  by_contra hne
  push Not at hne
  obtain ⟨t0, ht0, hq0⟩ := hne
  have hBc : IsClosed (Icc a b ∩ {s | ¬ Q s}) := isClosed_Icc.inter hc
  have hne : (Icc a b ∩ {s | ¬ Q s}).Nonempty := ⟨t0, ht0, hq0⟩
  have hbdd : BddBelow (Icc a b ∩ {s | ¬ Q s}) := ⟨a, fun s hs ↦ hs.1.1⟩
  have hσ := hBc.csInf_mem hne hbdd
  apply hσ.2
  apply hstep _ hσ.1
  intro s hs
  by_contra hq
  have : sInf (Icc a b ∩ {s | ¬ Q s}) ≤ s := csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans hσ.1.2⟩, hq⟩
  linarith [hs.2]

/-- A continuous path `w` on `[t0,t1]` starting nonpositive, whose increment from any `a`
to `t1` is the integral of `D`, with `D ≤ 0` wherever `w > 0` on the open interval, ends
nonpositive. -/
theorem barrier_nonpos {t0 t1 : ℝ} (h01 : t0 ≤ t1) (w D : ℝ → ℝ)
    (hw : ContinuousOn w (Icc t0 t1)) (hD : IntervalIntegrable D volume t0 t1)
    (hinc : ∀ a ∈ Icc t0 t1, w t1 - w a = ∫ s in a..t1, D s)
    (hpos : ∀ s ∈ Ioo t0 t1, 0 < w s → D s ≤ 0) (hw0 : w t0 ≤ 0) : w t1 ≤ 0 := by
  by_contra hend
  rw [not_le] at hend
  set S := Icc t0 t1 ∩ w ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨t0, ⟨le_rfl, h01⟩, hw0⟩
  have hSb : BddAbove S := ⟨t1, fun s hs ↦ hs.1.2⟩
  set τ := sSup S with hτ
  have hτS : τ ∈ S := hSc.csSup_mem hSne hSb
  have hτ0 : t0 ≤ τ := le_csSup hSb ⟨⟨le_rfl, h01⟩, hw0⟩
  have hτ1 : τ ≤ t1 := hτS.1.2
  have hwτ : w τ ≤ 0 := hτS.2
  have hafter (s : ℝ) (hs : s ∈ Ioc τ t1) : 0 < w s := by
    rcases eq_or_lt_of_le hs.2 with he | hlt
    · rw [he]; exact hend
    · by_contra hns
      rw [not_lt] at hns
      have : s ≤ τ := le_csSup hSb ⟨⟨hτ0.trans hs.1.le, hs.2⟩, hns⟩
      linarith [hs.1]
  have hDsub : IntervalIntegrable D volume τ t1 := hD.mono_set (by
    rw [uIcc_of_le hτ1, uIcc_of_le h01]
    exact Icc_subset_Icc hτ0 le_rfl)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hτ1 hDsub
    (intervalIntegrable_const (c := (0 : ℝ))) (fun s hs ↦
      hpos s ⟨hτ0.trans_lt hs.1, hs.2⟩ (hafter s ⟨hs.1, hs.2.le⟩))
  have hi := hinc τ ⟨hτ0, hτ1⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hmono
  linarith

end
end MindFormal.A705SupportChoices
