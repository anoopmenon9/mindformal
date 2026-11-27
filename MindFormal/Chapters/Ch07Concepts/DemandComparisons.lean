import MindFormal.Chapters.Ch07Concepts.TargetAlgebra
import MindFormal.Equations.FirstCrossing
import MindFormal.Equations.ReportIllustrations
set_option linter.style.header false
set_option linter.style.whitespace false

/-! The held read and held race of 10.26. These are comparison functions,
not a second run or an assertion about the mean of the moving learner. -/
namespace MindFormal.Concepts
noncomputable section
open Set

/-- VN3.2's finite read, with its complete other charge as argument. -/
def demandRead (ν H x₀ J g h : ℝ) : ℝ :=
  x₀ * Real.exp (-ν * H) + (1 - Real.exp (-ν * H)) * max (J / (h + J) - g) 0

/-- The unclipped difference, also used only on its stated positive branches. -/
def demandGap (ν H J₇ J₉ h : ℝ) : ℝ :=
  (1 - Real.exp (-ν * H)) * (h * (J₇ - J₉) / ((h + J₇) * (h + J₉)))

theorem demandRead_gap {ν H x₀ J₇ J₉ g h : ℝ}
    (h₇ : h + J₇ ≠ 0) (h₉ : h + J₉ ≠ 0)
    (positive₇ : g ≤ J₇ / (h + J₇)) (positive₉ : g ≤ J₉ / (h + J₉)) :
    demandRead ν H x₀ J₇ g h - demandRead ν H x₀ J₉ g h =
      demandGap ν H J₇ J₉ h := by
  simp only [demandRead, max_eq_left (sub_nonneg.mpr positive₇),
    max_eq_left (sub_nonneg.mpr positive₉), demandGap]
  field_simp
  ring

theorem demandGap_derivative {ν H J₇ J₉ h : ℝ}
    (h₇ : h + J₇ ≠ 0) (h₉ : h + J₉ ≠ 0) :
    HasDerivAt (demandGap ν H J₇ J₉)
      ((1 - Real.exp (-ν * H)) * (J₇ - J₉) * (J₇ * J₉ - h ^ 2) /
        ((h + J₇) ^ 2 * (h + J₉) ^ 2)) h := by
  have hd := ((((hasDerivAt_id h).mul_const (J₇ - J₉)).div
    (((hasDerivAt_id h).add_const J₇).mul ((hasDerivAt_id h).add_const J₉))
      (mul_ne_zero h₇ h₉)).const_mul (1 - Real.exp (-ν * H)))
  convert hd using 1
  · rfl
  · dsimp
    field_simp
    ring

theorem demandGap_derivative_sign {ν H J₇ J₉ h : ℝ}
    (hν : 0 < ν) (hH : 0 < H) (hJ : 0 < J₉) (horder : J₉ < J₇) (hh : 0 < h) :
    let D := (1 - Real.exp (-ν * H)) * (J₇ - J₉) * (J₇ * J₉ - h ^ 2) /
      ((h + J₇) ^ 2 * (h + J₉) ^ 2)
    (0 < D ↔ h < Real.sqrt (J₇ * J₉)) ∧
      (D = 0 ↔ h = Real.sqrt (J₇ * J₉)) ∧
      (D < 0 ↔ Real.sqrt (J₇ * J₉) < h) := by
  dsimp only
  have he : 0 < 1 - Real.exp (-ν * H) := by
    have := Real.exp_lt_one_iff.mpr (show -ν * H < 0 by nlinarith)
    linarith
  have hp : 0 < J₇ * J₉ := mul_pos (hJ.trans horder) hJ
  have hs := Real.sq_sqrt hp.le
  have hsn := Real.sqrt_nonneg (J₇ * J₉)
  have hc : 0 < (1 - Real.exp (-ν * H)) * (J₇ - J₉) := mul_pos he (sub_pos.mpr horder)
  have h₇ : 0 < h + J₇ := by linarith
  have h₉ : 0 < h + J₉ := by linarith
  have hd : 0 < (h + J₇) ^ 2 * (h + J₉) ^ 2 :=
    mul_pos (sq_pos_of_pos h₇) (sq_pos_of_pos h₉)
  constructor
  · rw [div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left hc]
    constructor <;> intro ht <;> nlinarith
  · constructor
    · rw [div_eq_zero_iff]
      simp only [hd.ne', or_false, mul_eq_zero, hc.ne', false_or]
      constructor <;> intro ht <;> nlinarith
    · rw [div_lt_iff₀ hd, zero_mul]
      constructor
      · intro ht
        have hn : J₇ * J₉ - h ^ 2 < 0 := by nlinarith
        nlinarith
      · intro ht
        have hn : J₇ * J₉ - h ^ 2 < 0 := by nlinarith
        exact mul_neg_of_pos_of_neg hc hn

theorem demandRead_antitone {ν H x₀ J g : ℝ} (hνH : 0 ≤ ν * H)
    (hJ : 0 ≤ J) {h₀ h₁ : ℝ} (hpos : 0 < h₀ + J) (hload : h₀ ≤ h₁) :
    demandRead ν H x₀ J g h₁ ≤ demandRead ν H x₀ J g h₀ := by
  have he : 0 ≤ 1 - Real.exp (-ν * H) := by
    have := Real.exp_le_one_iff.mpr (show -ν * H ≤ 0 by linarith)
    linarith
  unfold demandRead
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ he
  exact max_le_max (sub_le_sub_right
    (div_le_div_of_nonneg_left hJ hpos (by linarith)) g) le_rfl

/-- The exact six reads in VN3's arithmetic comparison. The exponential
factor is an argument, so rational evaluation needs no transcendental fit. -/
def doseRead (J h : ℝ) : ℝ :=
  (1 / 5 : ℝ) * (1 / 2) + (1 - (1 / 2 : ℝ)) * max (J / (h + J) - 1 / 20) 0

theorem doseRead_table :
    doseRead 4 (1/2) = 187/360 ∧ doseRead 1 (1/2) = 49/120 ∧
    doseRead 4 2 = 49/120 ∧ doseRead 1 2 = 29/120 ∧
    doseRead 4 40 = 53/440 ∧ doseRead 1 40 = 1/10 := by
  norm_num [doseRead]

/-- VN3.5's held zero-start clock. Outside the finite branch this real
expression is not interpreted as a passage time. -/
def demandTime (ν J g need P : ℝ) : ℝ :=
  Real.log ((J - g * P) / (J - (g + need) * P)) / ν

theorem demandTime_eq_passage {ν J g need P : ℝ} (hP : P ≠ 0) :
    demandTime ν J g need P = passageTime ν (J / P - g) 0 need := by
  unfold demandTime passageTime
  apply congrArg (fun z : ℝ ↦ Real.log z / ν)
  simp only [sub_zero]
  field_simp
  ring

theorem demandTime_first {ν J g need P : ℝ} (hν : 0 < ν) (hP : 0 < P)
    (hn : 0 < need) (hfinite : need < J / P - g) :
    0 < demandTime ν J g need P ∧
    referenceActivity ν (J / P - g) 0 (demandTime ν J g need P) = need ∧
    ∀ t, t < demandTime ν J g need P → referenceActivity ν (J / P - g) 0 t < need := by
  rw [demandTime_eq_passage hP.ne']
  refine ⟨passageTime_pos hν hn hfinite, referenceActivity_at_passage hν hn hfinite, ?_⟩
  intro t ht
  exact lt_of_not_ge (fun h ↦ not_le_of_gt ht ((qualification_iff hν hn hfinite).mp h))

theorem demandTime_crossover {ν g Jₐ Jᵦ needₐ needᵦ P : ℝ}
    (hν : 0 < ν) (hg : 0 < g) (hP : 0 < P)
    (hneed : 0 < needₐ) (horder : needₐ < needᵦ)
    (hfiniteₐ : needₐ < Jₐ / P - g) (hfiniteᵦ : needᵦ < Jᵦ / P - g) :
    demandTime ν Jᵦ g needᵦ P < demandTime ν Jₐ g needₐ P ↔
      (needᵦ * Jₐ - needₐ * Jᵦ) / (g * (needᵦ - needₐ)) < P := by
  rw [demandTime_eq_passage hP.ne', demandTime_eq_passage hP.ne']
  have hnᵦ : 0 < needᵦ := hneed.trans horder
  have hf := passageTime_le_iff_fraction hν hneed hfiniteₐ hnᵦ hfiniteᵦ
  rw [lt_iff_not_ge, hf, not_le]
  unfold climbFraction
  simp only [sub_zero]
  rw [div_lt_div_iff₀ (by linarith : 0 < Jᵦ / P - g)
    (by linarith : 0 < Jₐ / P - g), div_lt_iff₀ (mul_pos hg (sub_pos.mpr horder))]
  have hid : (needₐ * (Jᵦ / P - g) - needᵦ * (Jₐ / P - g)) * P =
      P * (g * (needᵦ - needₐ)) - (needᵦ * Jₐ - needₐ * Jᵦ) := by
    field_simp
    ring
  constructor <;> intro h <;> nlinarith

theorem demandTime_delay {ν J lowPool highPool g need : ℝ}
    (hν : 0 < ν) (hJ : 0 < J) (hP : 0 < lowPool) (hload : lowPool < highPool)
    (hn : 0 < need) (hfinite : need < J / highPool - g) :
    demandTime ν J g need lowPool < demandTime ν J g need highPool := by
  rw [demandTime_eq_passage hP.ne', demandTime_eq_passage (hP.trans hload).ne']
  exact distractor_reference_delay hν hJ hP hload hn hfinite

/-- The complete parametric held rating comparison, VN3.2–VN3.3. The
positive-branch conditions belong to each evaluated load, and clipping is
retained in the monotonicity conclusion. No fixed numerical pair replaces
the family of useful inputs, doses, starts, intervals or offsets. -/
theorem held_demand_curve {ν H x₀ J₇ J₉ g : ℝ}
    (hν : 0<ν) (hH : 0<H) (hJ : 0<J₉) (horder : J₉<J₇) :
    (∀ h : ℝ, 0<h → g≤J₉/(h+J₉) → g≤J₇/(h+J₇) →
      demandRead ν H x₀ J₇ g h-demandRead ν H x₀ J₉ g h=demandGap ν H J₇ J₉ h) ∧
    (∀ h : ℝ, 0<h →
      HasDerivAt (demandGap ν H J₇ J₉)
        ((1-Real.exp (-ν*H))*(J₇-J₉)*(J₇*J₉-h^2)/((h+J₇)^2*(h+J₉)^2)) h ∧
      let D := (1-Real.exp (-ν*H))*(J₇-J₉)*(J₇*J₉-h^2)/((h+J₇)^2*(h+J₉)^2)
      (0<D ↔ h<Real.sqrt (J₇*J₉)) ∧ (D=0 ↔ h=Real.sqrt (J₇*J₉)) ∧
        (D<0 ↔ Real.sqrt (J₇*J₉)<h)) ∧
    (∀ h₀ h₁ : ℝ, 0<h₀ → h₀≤h₁ →
      demandRead ν H x₀ J₇ g h₁≤demandRead ν H x₀ J₇ g h₀ ∧
      demandRead ν H x₀ J₉ g h₁≤demandRead ν H x₀ J₉ g h₀) := by
  have hJ₇ : 0<J₇ := hJ.trans horder
  refine ⟨?_,?_,?_⟩
  · intro h hh hp₉ hp₇
    exact demandRead_gap (by positivity) (by positivity) hp₇ hp₉
  · intro h hh
    exact ⟨demandGap_derivative (by positivity) (by positivity),
      demandGap_derivative_sign hν hH hJ horder hh⟩
  · intro h₀ h₁ hh hload
    have hνH : 0≤ν*H := (mul_pos hν hH).le
    exact ⟨demandRead_antitone hνH (hJ.trans horder).le (by positivity) hload,
      demandRead_antitone hνH hJ.le (by positivity) hload⟩

/-- VN3.5 with the complete other charge explicit. Its starts, transformed
inputs, values and target are held only in this comparison. The complete
moving application has separate native source margins and error charges. -/
theorem held_demand_race {ν g σ Jₐ Jᵦ needₐ needᵦ other : ℝ}
    (hν : 0<ν) (hg : 0<g) (hσ : 0<σ) (hJₐ : 0<Jₐ) (hJᵦ : 0<Jᵦ)
    (ho : 0≤other) (hn : 0<needₐ) (horder : needₐ<needᵦ)
    (hfₐ : needₐ<Jₐ/(σ+Jₐ+Jᵦ+other)-g)
    (hfᵦ : needᵦ<Jᵦ/(σ+Jₐ+Jᵦ+other)-g) :
    let P := σ+Jₐ+Jᵦ+other
    (0<demandTime ν Jₐ g needₐ P ∧
      referenceActivity ν (Jₐ/P-g) 0 (demandTime ν Jₐ g needₐ P)=needₐ ∧
      ∀ t, t<demandTime ν Jₐ g needₐ P → referenceActivity ν (Jₐ/P-g) 0 t<needₐ) ∧
    (0<demandTime ν Jᵦ g needᵦ P ∧
      referenceActivity ν (Jᵦ/P-g) 0 (demandTime ν Jᵦ g needᵦ P)=needᵦ ∧
      ∀ t, t<demandTime ν Jᵦ g needᵦ P → referenceActivity ν (Jᵦ/P-g) 0 t<needᵦ) ∧
    (demandTime ν Jᵦ g needᵦ P<demandTime ν Jₐ g needₐ P ↔
      (needᵦ*Jₐ-needₐ*Jᵦ)/(g*(needᵦ-needₐ))<P) ∧
    (∀ Δ : ℝ, 0<Δ → needₐ<Jₐ/(P+Δ)-g → needᵦ<Jᵦ/(P+Δ)-g →
      demandTime ν Jₐ g needₐ P<demandTime ν Jₐ g needₐ (P+Δ) ∧
      demandTime ν Jᵦ g needᵦ P<demandTime ν Jᵦ g needᵦ (P+Δ)) := by
  intro P
  have hp : 0<P := by dsimp [P]; positivity
  have hnᵦ : 0<needᵦ := hn.trans horder
  refine ⟨demandTime_first hν hp hn hfₐ,demandTime_first hν hp hnᵦ hfᵦ,
    demandTime_crossover hν hg hp hn horder hfₐ hfᵦ,?_⟩
  intro Δ hΔ ha hb
  exact ⟨demandTime_delay hν hJₐ hp (by linarith) hn ha,
    demandTime_delay hν hJᵦ hp (by linarith) hnᵦ hb⟩

end
end MindFormal.Concepts
