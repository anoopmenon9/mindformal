import MindFormal.Run.A910SearchReturns.CueData
import MindFormal.Tools.CompanionNoisePilot.Bootstrap
set_option linter.style.header false
set_option linter.style.longLine false

/-! The cue family's global box on [0,218], from the original innovations
within b ≤ 10⁻⁷: activity in [0,1), so no focus and q = 0; traces in [0,1];
every link, self-links included, within 1/200 (a bootstrap on the full II
writer). The two-content target in terms of the transformed inputs, with
its elementary lower and upper bounds. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

variable {G : PhysicalGlobalData 2 1 Unit Unit} {κ b : ℝ}

/-- A constant lower bound on an open interval bounds the interval integral. -/
theorem integral_ge_of_Ioo {f : ℝ → ℝ} {a c L : ℝ} (hac : a ≤ c)
    (hf : IntervalIntegrable f volume a c) (h : ∀ s ∈ Ioo a c, L ≤ f s) :
    L * (c - a) ≤ ∫ s in a..c, f s := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo hac intervalIntegrable_const hf h
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this

/-- Lower target bound: J_i ≥ a ≥ 0 and J₀ + J₁ ≤ S. -/
theorem tgt_lower {J : Fin 2 → ℝ} {i : Fin 2} {a S g : ℝ} (ha : 0 ≤ a) (hi : a ≤ J i)
    (h0 : 0 ≤ J 0) (h1 : 0 ≤ J 1) (hS : J 0 + J 1 ≤ S) :
    a / (1 + S) - g ≤ max (J i / (1 + J 0 + J 1) - g) 0 := by
  have hP : 0 < 1 + J 0 + J 1 := by linarith
  have hS' : 0 < 1 + S := by linarith
  have hd : a / (1 + S) ≤ J i / (1 + J 0 + J 1) := by
    rw [div_le_div_iff₀ hS' hP]; nlinarith
  exact (sub_le_sub_right hd g).trans (le_max_left _ _)

/-- Upper target bound: J_i ≤ U and J₀ + J₁ ≥ L ≥ 0. -/
theorem tgt_upper {J : Fin 2 → ℝ} {i : Fin 2} {U L g : ℝ} (hi0 : 0 ≤ J i) (hi : J i ≤ U)
    (h0 : 0 ≤ J 0) (h1 : 0 ≤ J 1) (hL0 : 0 ≤ L) (hL : L ≤ J 0 + J 1) :
    max (J i / (1 + J 0 + J 1) - g) 0 ≤ max (U / (1 + L) - g) 0 := by
  have hP : 0 < 1 + J 0 + J 1 := by linarith
  have hL' : 0 < 1 + L := by linarith
  have hd : J i / (1 + J 0 + J 1) ≤ U / (1 + L) := by
    rw [div_le_div_iff₀ hP hL']; nlinarith
  exact max_le_max (sub_le_sub_right hd g) le_rfl

/-- The target vanishes when the own transformed input is below g. -/
theorem tgt_zero {J : Fin 2 → ℝ} {i : Fin 2} {g : ℝ} (hi0 : 0 ≤ J i) (hi : J i < g)
    (h0 : 0 ≤ J 0) (h1 : 0 ≤ J 1) : max (J i / (1 + J 0 + J 1) - g) 0 = 0 := by
  have hP : 1 ≤ 1 + J 0 + J 1 := by linarith
  have hd : J i / (1 + J 0 + J 1) ≤ J i := div_le_self hi0 hP
  exact max_eq_right (by linarith)

/-- The target is at most the own transformed input. -/
theorem tgt_le_own {J : Fin 2 → ℝ} {i : Fin 2} {g : ℝ} (hg : 0 ≤ g) (hi0 : 0 ≤ J i)
    (h0 : 0 ≤ J 0) (h1 : 0 ≤ J 1) : max (J i / (1 + J 0 + J 1) - g) 0 ≤ J i := by
  have hP : 1 ≤ 1 + J 0 + J 1 := by linarith
  have hd : J i / (1 + J 0 + J 1) ≤ J i := div_le_self hi0 hP
  exact max_le (by linarith) hi0

/-- The prediction is at most the link bound times the total activity. -/
theorem pred_abs_le {s : CueState} {i : Fin 2} {w : ℝ}
    (hW : ∀ j, |mindRelation s i j| ≤ w) (hx : ∀ j, 0 ≤ mindActivity s j) :
    |cuePred s i| ≤ w * (mindActivity s 0 + mindActivity s 1) := by
  unfold cuePred
  have h0 : |mindRelation s i 0 * mindActivity s 0| ≤ w * mindActivity s 0 := by
    rw [abs_mul, abs_of_nonneg (hx 0)]; exact mul_le_mul_of_nonneg_right (hW 0) (hx 0)
  have h1 : |mindRelation s i 1 * mindActivity s 1| ≤ w * mindActivity s 1 := by
    rw [abs_mul, abs_of_nonneg (hx 1)]; exact mul_le_mul_of_nonneg_right (hW 1) (hx 1)
  have := abs_add_le (mindRelation s i 0 * mindActivity s 0) (mindRelation s i 1 * mindActivity s 1)
  linarith

/-- The transformed input of content k at time s, with q = 0. -/
def cueJ (G : PhysicalGlobalData 2 1 Unit Unit) (κ s : ℝ) (k : Fin 2) : ℝ :=
  max (cueSched κ s k + cuePred (G.state s) k) 0

theorem cueSched_bounds (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (s : ℝ) (k : Fin 2) :
    0 ≤ cueSched κ s k ∧ cueSched κ s k ≤ 1 := by
  unfold cueSched
  split_ifs <;> constructor <;> linarith

theorem cueJ_nonneg (s : ℝ) (k : Fin 2) : 0 ≤ cueJ G κ s k := le_max_right _ _

variable (S : CueSetup G κ)
include S

/-- Activity lies in [0,1) on [0,218]. -/
theorem CueSetup.activity_box (hn : CueNoise G b) (hb : b ≤ 1 / 10 ^ 7) :
    ∀ t ∈ Icc (0 : ℝ) 218, ∀ i, 0 ≤ mindActivity (G.state t) i ∧
      mindActivity (G.state t) i < 1 := by
  intro t ht i
  refine ⟨(G.realPath t).property.1 i, ?_⟩
  have hnear := G.activity_near_targetConv i (t1 := 218) (fun s hs ↦ hn s hs _) t ht
  have hle := G.targetConv_le i ht.1
  rw [S.start, S.g] at hle
  have hm : max (mindActivity (0 : CueState) i) (1 - 1 / 20000) = 1 - 1 / 20000 :=
    max_eq_right (by simp [mindActivity]; norm_num)
  rw [hm] at hle
  have := abs_le.mp hnear
  linarith

/-- No focus on [0,218]: q = 0. -/
theorem CueSetup.pulse0 (hn : CueNoise G b) (hb : b ≤ 1 / 10 ^ 7) :
    ∀ t ∈ Icc (0 : ℝ) 218, G.pulse t = 0 :=
  S.pulse_zero 218 (fun t ht i ↦ (S.activity_box hn hb t (by simpa using ht) i).2)

/-- Traces lie in [0,1] on [0,218]. -/
theorem CueSetup.trace_box (hn : CueNoise G b) (hb : b ≤ 1 / 10 ^ 7) :
    ∀ t ∈ Icc (0 : ℝ) 218, ∀ i, 0 ≤ mindTrace (G.state t) i () ∧
      mindTrace (G.state t) i () ≤ 1 := by
  intro t ht i
  rw [S.trace i ht.1]
  have hc : Continuous (fun s ↦ mindActivity (G.state s) i) :=
    (continuous_apply _).comp G.state.continuous
  have h := expConv_bounds (ν := 1) (x₀ := 0) (M := 1) one_pos ht.1 le_rfl
    (hc.intervalIntegrable _ _) (fun w hw ↦ (S.activity_box hn hb w
      ⟨hw.1, hw.2.trans ht.2⟩ i).1)
    (fun w hw ↦ (S.activity_box hn hb w ⟨hw.1, hw.2.trans ht.2⟩ i).2.le)
  exact ⟨h.1, h.2.trans (max_le (by norm_num) le_rfl)⟩

/-- The target with q = 0, through the transformed inputs. -/
theorem CueSetup.target_J (hn : CueNoise G b) (hb : b ≤ 1 / 10 ^ 7) (i : Fin 2)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 218) :
    G.target i s = max (cueJ G κ s i / (1 + cueJ G κ s 0 + cueJ G κ s 1) - 1 / 20000) 0 := by
  rw [S.target i hs.1, S.pulse0 hn hb s hs]
  simp [cueJ]

/-- The transformed input lies within the prediction bound of the world input. -/
theorem CueSetup.J_bounds {s w : ℝ}
    (hW : ∀ i j, |mindRelation (G.state s) i j| ≤ w)
    (hx : ∀ j, 0 ≤ mindActivity (G.state s) j) (k : Fin 2) :
    cueSched κ s k - w * (mindActivity (G.state s) 0 + mindActivity (G.state s) 1) ≤
        cueJ G κ s k ∧
      cueJ G κ s k ≤ cueSched κ s k +
        w * (mindActivity (G.state s) 0 + mindActivity (G.state s) 1) := by
  have hp := abs_le.mp (pred_abs_le (hW k) hx)
  have hu := (cueSched_bounds S.κ_nonneg S.κ_le s k).1
  unfold cueJ
  constructor
  · exact (by linarith : cueSched κ s k - w * _ ≤ cueSched κ s k + cuePred (G.state s) k).trans
      (le_max_left _ _)
  · apply max_le (by linarith)
    have : 0 ≤ w * (mindActivity (G.state s) 0 + mindActivity (G.state s) 1) := by
      have := abs_nonneg (cuePred (G.state s) k); linarith
    linarith

/-- Every link stays within 1/200 on [0,218]: the full II writer is at most
(1/50000)·1.0075 there while the box holds. -/
theorem CueSetup.link_box (hn : CueNoise G b) (hb : b ≤ 1 / 10 ^ 7) :
    ∀ t ∈ Icc (0 : ℝ) 218, ∀ i j, |mindRelation (G.state t) i j| < 1 / 200 := by
  let f : ℝ → ℝ := fun t ↦ max (max |mindRelation (G.state t) 0 0| |mindRelation (G.state t) 0 1|)
    (max |mindRelation (G.state t) 1 0| |mindRelation (G.state t) 1 1|)
  have hc (i j : Fin 2) : Continuous (fun t ↦ mindRelation (G.state t) i j) :=
    (continuous_apply _).comp G.state.continuous
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have hcomp (t : ℝ) (i j : Fin 2) : |mindRelation (G.state t) i j| ≤ f t := by
    fin_cases i <;> fin_cases j <;> simp [f]
  have h0 : f 0 < 1 / 200 := by
    simp [f, S.start, mindRelation]
  have key : ∀ t ∈ Icc (0 : ℝ) 218, (∀ s ∈ Icc (0 : ℝ) t, f s ≤ 1 / 200) →
      ∀ i j, |mindRelation (G.state t) i j| < 1 / 200 := by
    intro t ht hprev i j
    rw [S.link i j ht.1]
    have hdrift : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖assembledDrift G.data (G.input s) (G.pulse s)
        (G.state s) (.inl (i, j))‖ ≤ 1 / 50000 * (1.0075 : ℝ) := by
      intro s hs
      rw [uIoc_of_le ht.1] at hs
      have hs' : s ∈ Icc (0 : ℝ) 218 := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hW (a c : Fin 2) : |mindRelation (G.state s) a c| ≤ 1 / 200 :=
        (hcomp s a c).trans (hprev s ⟨hs.1.le, hs.2⟩)
      have hx := S.activity_box hn hb s hs'
      have hr := S.trace_box hn hb s hs'
      rw [S.data, S.input s hs'.1, S.pulse0 hn hb s hs', cue_link_drift]
      have hp := abs_le.mp (pred_abs_le (hW i) (fun c ↦ (hx c).1))
      have hu := cueSched_bounds S.κ_nonneg S.κ_le s i
      have hx0 := hx 0
      have hx1 := hx 1
      have hxi := hx i
      have hrj := hr j
      have hWij := abs_le.mp (hW i j)
      have e1 : |cueSched κ s i + (0 : Fin 2 → ℝ) i - cuePred (G.state s) i| ≤ 101 / 100 := by
        simp only [Pi.zero_apply, add_zero]
        rw [abs_le]; constructor <;> nlinarith
      have e2 : |mindTrace (G.state s) j () - mindRelation (G.state s) i j| ≤ 201 / 200 := by
        rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 50000)]
      have t1 : |1 / 2 * mindTrace (G.state s) j () * (cueSched κ s i + (0 : Fin 2 → ℝ) i -
          cuePred (G.state s) i)| ≤ 1 / 2 * (101 / 100) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hrj.1]
        have := mul_le_mul hrj.2 e1 (abs_nonneg _) (by norm_num)
        nlinarith
      have t2 : |1 / 2 * mindActivity (G.state s) i * (mindTrace (G.state s) j () -
          mindRelation (G.state s) i j)| ≤ 1 / 2 * (201 / 200) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hxi.1]
        have := mul_le_mul hxi.2.le e2 (abs_nonneg _) (by norm_num)
        nlinarith
      have := abs_add_le (1 / 2 * mindTrace (G.state s) j () * (cueSched κ s i +
        (0 : Fin 2 → ℝ) i - cuePred (G.state s) i)) (1 / 2 * mindActivity (G.state s) i *
          (mindTrace (G.state s) j () - mindRelation (G.state s) i j))
      have : (1 : ℝ) / 2 * (101 / 100) + 1 / 2 * (201 / 200) = 1.0075 := by norm_num
      nlinarith
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hdrift
    rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at hI
    have hξ := abs_le.mp (hn t ht (.inl (i, j)))
    have hI' := abs_le.mp hI
    rw [abs_lt]
    constructor <;> nlinarith [ht.2]
  have hboot := strict_bootstrap f hf.continuousOn h0 (fun t ht hprev ↦ by
    have hk := key t ht hprev
    dsimp only [f]
    exact max_lt (max_lt (hk 0 0) (hk 0 1)) (max_lt (hk 1 0) (hk 1 1)))
  intro t ht i j
  exact (hcomp t i j).trans_lt (hboot t ht)

end
end MindFormal.A910SearchReturns
