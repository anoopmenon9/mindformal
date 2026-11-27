import MindFormal.Chapters.Ch02.MatchedSaving.NativeComparison
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- The admitted output read remains monotone when extended to real
activity by its already declared positive part. Values are not collapsed. -/
theorem output_mono (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (v : Fin n → T → ℝ) : Monotone (fun x ↦ physicalReadReal I.reads.output x v) := by
  intro x y hxy
  exact A.output_activity_monotone v
    (show (⟨max x 0, le_max_right _ _⟩ : ℝ≥0) ≤ ⟨max y 0, le_max_right _ _⟩ from
      max_le_max hxy le_rfl)

/-- M8's error conversion uses the norm of the complete horizon/element
bank. Elementwise III bounds give that norm bound. -/
theorem bank_error {v v0 : Fin n → T → ℝ} {Ev : ℝ} (he : 0 ≤ Ev)
    (hv : ∀ b a, |v b a - v0 b a| ≤ Ev) : ‖v - v0‖ ≤ Ev := by
  rw [pi_norm_le_iff_of_nonneg he]
  intro b
  rw [pi_norm_le_iff_of_nonneg he]
  intro a
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using hv b a

/-- M8's local strict read margins at the two required barrier points.
All premises concern read coefficients and the already derived activity and
value errors. Monotonicity propagates these local tests to either side;
no globally linear read or silently held live bank is required. -/
theorem activity_unit_barriers (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (s : PhysicalState N n T Λ) (i : Fin N) (v0 : Fin n → T → ℝ)
    {xb h e Ex Ev m Lv : ℝ} (hm : 0 < m) (hLv : 0 ≤ Lv)
    (hx : |mindActivity s.val i - xb| ≤ Ex)
    (hv : ‖mindValue s.val i - v0‖ ≤ Ev)
    (readLip : |I.reads.output (physicalReadState i s) -
      physicalReadReal I.reads.output (mindActivity s.val i) v0| ≤
        Lv * ‖mindValue s.val i - v0‖)
    (budget : Ex + Lv * Ev / m < e)
    (lowerMargin : physicalReadReal I.reads.output (h - e + Ex) v0 ≤
      I.reads.actionBar - m * (e - Ex))
    (upperMargin : I.reads.actionBar + m * (e - Ex) ≤
      physicalReadReal I.reads.output (h + e - Ex) v0) :
    (xb ≤ h - e → I.reads.output (physicalReadState i s) < I.reads.actionBar) ∧
    (h + e ≤ xb → I.reads.actionBar < I.reads.output (physicalReadState i s)) := by
  have hpay : Lv * Ev < m * (e - Ex) := by
    have he : Lv * Ev / m < e - Ex := by linarith
    have hm' := (div_lt_iff₀ hm).mp he
    nlinarith
  have hr := readLip.trans (mul_le_mul_of_nonneg_left hv hLv)
  have hr' := abs_le.mp hr
  have hx' := abs_le.mp hx
  constructor
  · intro hlow
    have hmono := output_mono I A v0 (show mindActivity s.val i ≤ h - e + Ex by
      linarith [hx'.2])
    linarith [hr'.2]
  · intro hhigh
    have hmono := output_mono I A v0 (show h + e - Ex ≤ mindActivity s.val i by
      linarith [hx'.1])
    linarith [hr'.1]

/-- The source's strict activity-unit budget is enough even if the read
modulus is zero. It does not identify value units with money or minutes. -/
theorem activity_budget_positive {Ex Ev m Lv e : ℝ} (hx : 0 ≤ Ex)
    (hv : 0 ≤ Ev) (hm : 0 < m) (hl : 0 ≤ Lv)
    (budget : Ex + Lv * Ev / m < e) : 0 < e ∧ Ex < e := by
  have hn : 0 ≤ Lv * Ev / m := div_nonneg (mul_nonneg hl hv) hm.le
  constructor <;> linarith

end
end MindFormal.MatchedSaving
