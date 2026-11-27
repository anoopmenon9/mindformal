import MindFormal.Example.A617Judgment.SupportActivity
import MindFormal.Example.PageBankBounds
import MindFormal.Tools.A617Judgment.SupportFiniteDrive
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory Episodes
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d) (D : Curriculum P)

omit [NeZero d]

theorem training_target_error {Kw X : ℝ} (hK : 0 ≤ Kw) (hX : 0 ≤ X)
    (hclear : (d + 3) * Kw * X < D.U * P.ε)
    (z : MindState (Port d) 2 Unit Unit) (hz : PhysicalMindState z)
    (hx : ∀ i, mindActivity z i ≤ X) (hW : ∀ i j, |mindRelation z i j| ≤ Kw)
    (s : Fin d) (i : Port d) :
    |normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData P.mind.drift) (D.level s) 0 z) i-
      (if i=optionPort s then 1-P.activity.g else 0)| ≤
      (P.activity.σ+(d+3)*((d+3)*Kw*X)+2*P.dp*D.Y0*(P.ε+P.Ls))/
        (D.U*P.ε-(d+3)*Kw*X) := by
  have hr (j : Port d) : |∑ k,mindRelation z j k*mindActivity z k| ≤ (d+3)*Kw*X := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (PageFamily.prediction_bound z
      (fun k ↦ by rw [abs_of_nonneg (hz.1 k)]; exact hx k) j (hW j))
  have ho : (∑ j ∈ Finset.univ.erase (optionPort s),D.level s j)*(P.ε+P.Ls) ≤
      2*P.dp*D.Y0*(P.ε+P.Ls) :=
    mul_le_mul_of_nonneg_right (D.level_other_sum s) (by linarith [P.ε_pos,P.Ls_pos])
  have hep : 0 ≤ 2*P.dp*D.Y0*(P.ε+P.Ls) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.dp_pos.le) D.Y0_pos.le)
      (add_nonneg P.ε_pos.le P.Ls_pos.le)
  have he := rectified_training_target_error P.activity.σ_pos P.activity.g_pos.le
    P.activity.g_lt_one.le P.ε_pos.le P.Ls_pos.le (by positivity)
    hep hclear (D.level s) (fun j ↦ salience P.Ls (mindValue z j))
    (fun j ↦ ∑ k,mindRelation z j k*mindActivity z k) (D.level_nonneg s)
    (fun j ↦ salience_bounds P.Ls_pos.le _) hr (optionPort s) (D.level_option s) ho i
  have hJ : assembledInputs (canonicalPresenceData P.mind.drift) (D.level s) 0 z=
      fun j ↦ max (D.level s j*(P.ε+salience P.Ls (mindValue z j))+
        ∑ k,mindRelation z j k*mindActivity z k) 0 := by
    funext j
    change max (drive P.ε P.Ls (D.level s j) 0 (mindValue z j)+0+
      ∑ k,mindRelation z j k*mindActivity z k) 0=_
    simp only [drive,zero_div,add_zero]
  rw [hJ]
  simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,normalizedTarget,pool] using he

end
end MindFormal.A617Judgment.SupportLearning.Parameters
