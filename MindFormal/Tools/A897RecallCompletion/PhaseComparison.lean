import MindFormal.Tools.A881NativeBudgets.Convolution

set_option linter.style.header false
set_option linter.style.longLine false

/-! The printed 05.24.3 inversion and its two error cutoffs. These are
comparison arithmetic; native event and preparation premises are separate. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory

def listTrajectory (ν x b t : ℝ) : ℝ :=
  x * Real.exp (-ν * t) + b * (1 - Real.exp (-ν * t))

theorem listTrajectory_expConv {ν : ℝ} (hν : 0 < ν) (x b t : ℝ) :
    expConv ν x (fun _ ↦ b) t = listTrajectory ν x b t := by
  rw [expConv_eq, intervalIntegral.integral_mul_const]
  unfold listTrajectory
  linear_combination b * expKernel_integral hν t

/-- A constant-target path can decrease. Its endpoint or its entering
value, whichever is larger, bounds every intermediate value. -/
theorem listTrajectory_le_endpoints {ν x b u h : ℝ}
    (hν : 0 ≤ ν) (hu : 0 ≤ u) (huh : u ≤ h) :
    listTrajectory ν x b u ≤ max x (listTrajectory ν x b h) := by
  have he : Real.exp (-ν * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hh : Real.exp (-ν * h) ≤ Real.exp (-ν * u) :=
    Real.exp_le_exp.mpr (by nlinarith)
  unfold listTrajectory
  by_cases hxb : b ≤ x
  · apply le_trans _ (le_max_left _ _)
    nlinarith
  · apply le_trans _ (le_max_right _ _)
    nlinarith

def listCutoff (S g t : ℝ) : ℝ := S * (g + t) / (1 - g - t)

/-- Invert the positive-part, full-pool comparison without removing the
self term from its denominator. -/
theorem listCutoff_le_iff {S J g t : ℝ} (hS : 0 < S) (hJ : 0 < J)
    (ht : 0 < t) (htg : t < 1 - g) :
    listCutoff S g t ≤ J ↔ t ≤ max (J / (S + J) - g) 0 := by
  rw [le_max_iff, or_iff_left (not_le.mpr ht)]
  unfold listCutoff
  rw [div_le_iff₀ (by linarith : 0 < 1 - g - t)]
  have he : t ≤ J / (S + J) - g ↔ (t + g) * (S + J) ≤ J := by
    rw [← le_div_iff₀ (add_pos hS hJ)]
    constructor <;> intro h <;> linarith
  rw [he]
  constructor <;> intro h <;> nlinarith

def listEndpoint (q x B S K p g : ℝ) : ℝ :=
  q * x + (1 - q) * max ((B + K * p) / (S + B + K * p) - g) 0

theorem listEndpoint_threshold {q x B S K p g w : ℝ}
    (hq : q < 1) (hS : 0 < S) (hJ : 0 < B + K * p)
    (ht : 0 < (w - q * x) / (1 - q))
    (htg : (w - q * x) / (1 - q) < 1 - g) :
    w ≤ listEndpoint q x B S K p g ↔
      listCutoff S g ((w - q * x) / (1 - q)) - B ≤ K * p := by
  have hi := listCutoff_le_iff hS hJ ht htg
  rw [div_le_iff₀ (by linarith : 0 < 1 - q)] at hi
  unfold listEndpoint
  rw [show S + B + K * p = S + (B + K * p) by ring]
  constructor
  · intro h
    have hh := hi.mpr (by nlinarith)
    linarith
  · intro h
    have hh := hi.mp (by linarith)
    nlinarith

/-- The same symmetric input price is valid for the unequal inverse
cutoff shifts at the two activity error levels. -/
theorem listCutoff_error_price {J Jlo Jhi B K p Δ : ℝ}
    (hΔ : Δ = max (Jhi - J) (J - Jlo)) :
    (J - B ≤ K * p - Δ → Jhi - B ≤ K * p) ∧
      (Jlo - B ≤ K * p → J - B ≤ K * p + Δ) := by
  have hlo : J - Jlo ≤ Δ := by rw [hΔ]; exact le_max_right _ _
  have hhi : Jhi - J ≤ Δ := by rw [hΔ]; exact le_max_left _ _
  constructor <;> intro h <;> linarith

theorem listCutoff_monotone {S g u v : ℝ} (hS : 0 ≤ S) (huv : u ≤ v)
    (hv : v < 1 - g) : listCutoff S g u ≤ listCutoff S g v := by
  unfold listCutoff
  rw [div_le_div_iff₀ (by linarith : 0 < 1 - g - u) (by linarith : 0 < 1 - g - v)]
  nlinarith

/-- Fixed preparation-stratum data. Only the complete remaining input B
and the randomized point label vary. The two perturbed inverse levels are
inside the positive-part range, as required in the printed argument. -/
structure ListPhaseModel where
  ν : ℝ
  x : ℝ
  S : ℝ
  g : ℝ
  w : ℝ
  h : ℝ
  e₀ : ℝ
  dT : ℝ
  bx : ℝ
  ν_positive : 0 < ν
  S_positive : 0 < S
  h_positive : 0 < h
  e₀_nonnegative : 0 ≤ e₀
  dT_nonnegative : 0 ≤ dT
  bx_nonnegative : 0 ≤ bx
  initial_below : x + (e₀ + dT + 4 * bx) < w
  minus_positive : 0 < (w - (e₀ + dT + 4 * bx) - Real.exp (-ν * h) * x) /
    (1 - Real.exp (-ν * h))
  plus_range : (w + (e₀ + dT + 4 * bx) - Real.exp (-ν * h) * x) /
    (1 - Real.exp (-ν * h)) < 1 - g

def ListPhaseModel.error (D : ListPhaseModel) : ℝ := D.e₀ + D.dT + 4 * D.bx
def ListPhaseModel.q (D : ListPhaseModel) : ℝ := Real.exp (-D.ν * D.h)
def ListPhaseModel.level (D : ListPhaseModel) (v : ℝ) : ℝ := (v - D.q * D.x) / (1 - D.q)
def ListPhaseModel.cutoff (D : ListPhaseModel) (v : ℝ) : ℝ := listCutoff D.S D.g (D.level v)
def ListPhaseModel.Δ (D : ListPhaseModel) : ℝ :=
  max (D.cutoff (D.w + D.error) - D.cutoff D.w)
    (D.cutoff D.w - D.cutoff (D.w - D.error))
def ListPhaseModel.Z (D : ListPhaseModel) (B : ℝ) : ℝ := D.cutoff D.w - B
def ListPhaseModel.target (D : ListPhaseModel) (B K p : ℝ) : ℝ :=
  max ((B + K * p) / (D.S + B + K * p) - D.g) 0

theorem ListPhaseModel.q_lt_one (D : ListPhaseModel) : D.q < 1 := by
  exact Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos D.ν_positive D.h_positive])

theorem ListPhaseModel.error_nonnegative (D : ListPhaseModel) : 0 ≤ D.error := by
  dsimp [ListPhaseModel.error]
  linarith [D.e₀_nonnegative, D.dT_nonnegative, D.bx_nonnegative]

theorem ListPhaseModel.level_monotone (D : ListPhaseModel) : Monotone D.level := by
  intro u v h
  exact div_le_div_of_nonneg_right (sub_le_sub_right h _) (by linarith [D.q_lt_one])

theorem ListPhaseModel.Δ_nonnegative (D : ListPhaseModel) : 0 ≤ D.Δ := by
  have hlevel := D.level_monotone (show D.w ≤ D.w + D.error by linarith [D.error_nonnegative])
  have hm := listCutoff_monotone D.S_positive.le hlevel D.plus_range
  exact (sub_nonneg.mpr hm).trans (le_max_left _ _)

theorem ListPhaseModel.endpoint (D : ListPhaseModel) (B K p : ℝ) :
    listTrajectory D.ν D.x (D.target B K p) D.h =
      listEndpoint D.q D.x B D.S K p D.g := by
  unfold listTrajectory ListPhaseModel.target listEndpoint ListPhaseModel.q
  ring

theorem ListPhaseModel.cutoff_implications (D : ListPhaseModel) (B K p : ℝ)
    (hJ : 0 < B + K * p) :
    (D.Z B ≤ K * p - D.Δ → D.w + D.error ≤ listTrajectory D.ν D.x (D.target B K p) D.h) ∧
    (D.w - D.error ≤ listTrajectory D.ν D.x (D.target B K p) D.h → D.Z B ≤ K * p + D.Δ) := by
  have he := D.error_nonnegative
  have hl : D.level (D.w - D.error) ≤ D.level D.w := D.level_monotone (by linarith)
  have hh : D.level D.w ≤ D.level (D.w + D.error) := D.level_monotone (by linarith)
  have hp := listEndpoint_threshold D.q_lt_one D.S_positive hJ
    (D.minus_positive.trans_le (hl.trans hh)) D.plus_range
  have hm := listEndpoint_threshold D.q_lt_one D.S_positive hJ
    D.minus_positive (hl.trans_lt (hh.trans_lt D.plus_range))
  have hprice := listCutoff_error_price (B := B) (K := K) (p := p)
    (J := D.cutoff D.w) (Jlo := D.cutoff (D.w - D.error))
    (Jhi := D.cutoff (D.w + D.error)) (Δ := D.Δ) rfl
  rw [D.endpoint]
  exact ⟨fun h ↦ hp.mpr (hprice.1 h), fun h ↦ hprice.2 (hm.mp h)⟩

end
end MindFormal.A897RecallCompletion
