import MindFormal.Tools.A617Judgment.EpisodeExposure
import MindFormal.Tools.A617Judgment.EpisodeProbabilityUnits
set_option linter.style.header false

/-! The balanced presentation table fixes the numerical unit before a
query. Neither balance nor the unit is fitted to the acquired activity. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E] [DecidableEq H]
namespace Table
variable (R : Table E H)

def Balanced : Prop :=
  (∀ e, R.π e = 1/(Fintype.card E : ℝ)) ∧
    (∀ h, R.marginal h = 1/(Fintype.card H : ℝ))

def calibrationCoefficient (A rate : ℝ) : ℝ :=
  A*R.b*rate*Fintype.card H/((Fintype.card E : ℝ)*(rate+R.a)*(rate+R.b))

def calibrationBackground (A rate : ℝ) : ℝ :=
  A*R.a*R.b^2/((Fintype.card E : ℝ)*(rate+R.a)*(rate+R.b)*(rate+R.a+R.b))

theorem balanced_forward (hbal : R.Balanced) {rate : ℝ} (hrate : 0 < rate)
    (A : ℝ) (e : E) (h : H) :
    R.association A rate (.inr h) (.inl e) =
      R.calibrationCoefficient A rate*R.P e h+R.calibrationBackground A rate := by
  have he : (Fintype.card E : ℝ) ≠ 0 := by
    have := Fintype.card_pos_iff.mpr (Nonempty.intro e)
    exact_mod_cast (Nat.ne_of_gt this)
  have hh : (Fintype.card H : ℝ) ≠ 0 := by
    have := Fintype.card_pos_iff.mpr (Nonempty.intro h)
    exact_mod_cast (Nat.ne_of_gt this)
  rw [R.association_forward hrate,hbal.1 e,hbal.2 h]
  dsimp [calibrationCoefficient,calibrationBackground]
  field_simp

variable [Nonempty E] [Nonempty H]

omit [DecidableEq E] [DecidableEq H] in
theorem calibrationCoefficient_pos {A rate : ℝ} (hA : 0 < A) (hrate : 0 < rate) :
    0 < R.calibrationCoefficient A rate := by
  have he : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha := R.a_pos
  have hb := R.b_pos
  dsimp [calibrationCoefficient]
  positivity

omit [DecidableEq E] [DecidableEq H] [Nonempty H] in
theorem calibrationBackground_pos {A rate : ℝ} (hA : 0 < A) (hrate : 0 < rate) :
    0 < R.calibrationBackground A rate := by
  have he : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha := R.a_pos
  have hb := R.b_pos
  dsimp [calibrationBackground]
  positivity

omit [DecidableEq E] [DecidableEq H] in
theorem background_ratio {A rate : ℝ} (hA : 0 < A) (hrate : 0 < rate) :
    R.calibrationBackground A rate/R.calibrationCoefficient A rate =
      R.a*R.b/((Fintype.card H : ℝ)*rate*(rate+R.a+R.b)) := by
  have he : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  have hh : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  have ha := ne_of_gt R.a_pos
  have hb := ne_of_gt R.b_pos
  have hz := ne_of_gt hrate
  have hA' := ne_of_gt hA
  have hza := ne_of_gt (add_pos hrate R.a_pos)
  have hzb := ne_of_gt (add_pos hrate R.b_pos)
  have hzs := ne_of_gt (add_pos (add_pos hrate R.a_pos) R.b_pos)
  dsimp [calibrationBackground,calibrationCoefficient]
  field_simp

omit [DecidableEq E] [DecidableEq H] [Nonempty E] [Nonempty H] in
theorem normalization_error (e : E) (x : H → ℝ) (ε : ℝ)
    (hx : ∀ h, |x h - R.P e h| ≤ ε) :
    |(∑ h, x h)-1| ≤ (Fintype.card H : ℝ)*ε := by
  calc
    _ = |∑ h, (x h-R.P e h)| := by rw [Finset.sum_sub_distrib,R.P_sum]
    _ ≤ ∑ h, |x h-R.P e h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : H, ε := Finset.sum_le_sum fun h _ ↦ hx h
    _ = _ := by simp

end Table
end
end MindFormal.A617Judgment.Episodes
