import MindFormal.Example.AstraCarried.BankScale
import MindFormal.Example.AstraCarried.CalendarBudget

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N : ℕ} {J : Type*} [Fintype J]

/-- Fixed trace/ramp rates suffice. A unit-dose step bank is constructed
by `measurable_bank_exists`; this theorem constructs the continuous full-II
bank from zero and charges every ramp and trace tail. Its endpoint error
is linear in the chosen positive gain, with a gain-independent constant. -/
theorem smooth_bank_from_step (P : Parameters) (hrate : P.rate = 1)
    (m : ℚ) (hm : 0 < m) {T X K : ℝ} (hT : 0 ≤ T) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (cut : J → ℝ) (jump : J → Fin N → ℝ) (hc : ∀ j, 0 ≤ cut j)
    (haB : ∀ t ∈ Icc 0 T, ∀ i, Page.stepSignal cut jump t i ∈ Icc 0 X)
    (Z : ℝ → RelationBank N) (hZ : Continuous Z) (hZ0 : Z 0 = 0)
    (hZB : ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ K)
    (hZI : IntervalIntegrable (fun t ↦ calendarRelation (P.withGain 1 (by norm_num))
      (Page.stepSignal cut jump) (Page.stepSignal cut jump) (fun _ ↦ 0) t (Z t)) volume 0 T)
    (hZe : ∀ t ∈ Icc 0 T, Z t = ∫ s in (0 : ℝ)..t,
      calendarRelation (P.withGain 1 (by norm_num))
        (Page.stepSignal cut jump) (Page.stepSignal cut jump) (fun _ ↦ 0) s (Z s)) :
    let Q := P.withGain m hm
    let x := smoothCalendar 1 (fun j ↦ cut j / (m : ℝ)) jump
    let V := Page.jumpVariation cut jump T
    ∃ W : ℝ → RelationBank N, Continuous W ∧ W 0 = 0 ∧
      (∀ t ∈ Icc 0 (T / m), W t = ∫ s in (0 : ℝ)..t,
        calendarRelation Q x (calendarTrace Q x) (fun _ ↦ 0) s (W s)) ∧
      ‖W (T / m) - Z T‖ ≤ (m : ℝ) *
        (calendarDefect (N := N) (P.withGain 1 (by norm_num)) X K (N * V) (N * (V + V)) *
          Real.exp (calendarRelationL N (P.withGain 1 (by norm_num)) X X * T)) := by
  let Q := P.withGain m hm
  let P₁ := P.withGain 1 (by norm_num)
  let H := T / (m : ℝ)
  let cuts := fun j ↦ cut j / (m : ℝ)
  let x := smoothCalendar 1 cuts jump
  let r := calendarTrace Q x
  let a := Page.stepSignal cuts jump
  let Zm := fun t ↦ Z (m * t)
  let V := Page.jumpVariation cut jump T
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hH : 0 ≤ H := div_nonneg hT hmR.le
  have hcuts (j : J) : 0 ≤ cuts j := div_nonneg (hc j) hmR.le
  have hscaled (t : ℝ) (ht : t ∈ Icc 0 H) : (m : ℝ) * t ∈ Icc 0 T :=
    ⟨mul_nonneg hmR.le ht.1, by simpa only [mul_comm] using (le_div_iff₀ hmR).mp ht.2⟩
  have ha (t : ℝ) : a t = Page.stepSignal cut jump (m * t) :=
    stepSignal_rescale hmR cut jump t
  have hafun : a = fun t ↦ Page.stepSignal cut jump (m * t) := funext ha
  have haB' (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin N) : a t i ∈ Icc 0 X := by
    rw [ha]
    exact haB _ (hscaled t ht) i
  have hxc : Continuous x := continuous_pi fun i ↦
    (smoothCalendar_lipschitz (by norm_num : (0 : ℝ) ≤ 1) cuts jump i).continuous
  have hr : Continuous r := calendarTrace_continuous Q hxc
  have hxB (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin N) : x t i ∈ Icc 0 X :=
    smoothCalendar_bounds (by norm_num) hX cuts jump hcuts haB' ht i
  have hrB (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin N) : r t i ∈ Icc 0 X :=
    calendarTrace_bounds Q hxc hX ht hxB i
  have hxabs (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin N) : |x t i| ≤ X := by
    rw [abs_of_nonneg (hxB t ht i).1]; exact (hxB t ht i).2
  have hrabs (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin N) : |r t i| ≤ X := by
    rw [abs_of_nonneg (hrB t ht i).1]; exact (hrB t ht i).2
  obtain ⟨W, hW, hW0, hWe, _, _⟩ := calendar_bank_exists Q hH hX hX (le_rfl : (0 : ℝ) ≤ 0)
    x r (fun _ ↦ 0) hxc hr continuous_const hxabs hrabs (by intro t ht i; simp) 0
  have hWI : IntervalIntegrable (fun t ↦ calendarRelation Q x r (fun _ ↦ 0) t (W t))
      volume 0 H := ((calendarRelation_continuous Q hxc hr continuous_const).comp
        (continuous_id.prodMk hW)).intervalIntegrable _ _
  have hstep := bank_time_scale P m hm (Page.stepSignal cut jump) Z hZ hZI (by
    intro t ht
    rw [hZ0, zero_add]
    exact hZe t ht)
  have hZme : ∀ t ∈ Icc 0 H, Zm t = Zm 0 + ∫ s in (0 : ℝ)..t,
      calendarRelation Q a a (fun _ ↦ 0) s (Zm s) := by
    rw [hafun]
    exact hstep.2.1
  have hZmI : IntervalIntegrable
      (fun t ↦ calendarRelation Q a a (fun _ ↦ 0) t (Zm t)) volume 0 H := by
    rw [hafun]
    exact hstep.2.2.1
  have hbudget := smooth_calendar_defect_budget Q (by norm_num : (0 : ℝ) < 1)
    hH hX hK cuts jump hcuts
  have hvar : Page.jumpVariation cuts jump H = V := jumpVariation_rescale hmR cut jump T
  have hl : (Q.rate : ℝ) = 1 := by simp [Q, Parameters.withGain, hrate]
  have hbill : ∀ t ∈ Icc 0 H, (∫ s in (0 : ℝ)..t,
      calendarDefect (N := N) Q X K (l1Difference (x s) (a s))
        (l1Difference (r s) (a s))) ≤ calendarDefect (N := N) Q X K (N * V) (N * (V + V)) := by
    simpa only [hvar, hl, div_one] using hbudget.2
  have hcmp := calendar_bank_comparison Q hX hK x r a W Zm hW hstep.1 hxabs hrabs
    (fun t ht i ↦ by rw [abs_of_nonneg (haB' t ht i).1]; exact (haB' t ht i).2)
    (fun t ht ↦ hZB _ (hscaled t ht)) hWI hZmI hbudget.1
    (by intro t ht; rw [hW0]; exact hWe t ht) hZme hbill H ⟨hH, le_rfl⟩
  have hZm0 : Zm 0 = 0 := by simp [Zm, hZ0]
  have hend : Zm H = Z T := hstep.2.2.2
  rw [hW0, hZm0, sub_self, norm_zero, zero_add, hend] at hcmp
  refine ⟨W, hW, hW0, ?_, ?_⟩
  · intro t ht
    simpa only [zero_add] using hWe t ht
  · convert hcmp using 1
    dsimp only [calendarDefect, calendarRelationL, Q, P₁, Parameters.withGain, H]
    norm_num only [Rat.cast_one]
    field_simp
    dsimp only [V]
    ring

end
end MindFormal.AstraCarried
