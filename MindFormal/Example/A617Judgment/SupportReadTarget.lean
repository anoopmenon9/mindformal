import MindFormal.Example.A617Judgment.SupportTarget
import MindFormal.Example.A617Judgment.SupportQueryInput
import MindFormal.Tools.A617Judgment.SupportDriveDistance
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d)

omit [NeZero d]

theorem read_target_error (z : MindState (Port d) 2 Unit Unit) (hz : PhysicalMindState z)
    (u v : Port d → ℝ) {Qu K X Δv : ℝ} (hQu : 0 ≤ Qu) (hK : 0 ≤ K)
    (hX : 0 ≤ X) (hΔ : 0 ≤ Δv)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ P.R * Qu) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ P.Ls)
    (hx : ∀ i, mindActivity z i ≤ X) (hW : ∀ i j, |mindRelation z i j| ≤ K)
    (hdv : ∀ i, |mindValue z i 0 () - v i| ≤ Δv) (i : Port d) :
    |normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData P.mind.drift) u 0 z) i-
      normalizedTarget P.activity.σ P.activity.g (fun j ↦ u j*(P.ε+v j)) i| ≤
      (d+3+1)/(P.activity.σ/P.R)*(Qu*Δv+(d+3)*K*X/P.R) := by
  let J := assembledInputs (canonicalPresenceData P.mind.drift) u 0 z
  let Jb := fun j ↦ u j*(P.ε+v j)
  have hε := P.ε_pos
  have hR := P.R_pos
  have hσ := P.activity.σ_pos
  have hJb (j : Port d) : 0 ≤ Jb j := mul_nonneg (hu j).1 (by linarith [(hv j).1])
  have hraw (j : Port d) : |J j-Jb j| ≤ P.R*Qu*Δv+(d+3)*K*X := by
    have hd := drive_distance_to_affine P.ε_pos.le P.Ls_pos.le (hu j).1 (hu j).2
      (by simp : (0 : ℝ) ≤ u j-u j) (by simp : u j-u j ≤ 0)
      (hv j).1 (hv j).2 hΔ (hdv j)
    simp only [zero_mul,add_zero] at hd
    have hp := PageFamily.prediction_bound z (fun k ↦ by
      rw [abs_of_nonneg (hz.1 k)]
      exact hx k) j (hW j)
    simp only [Nat.cast_add,Nat.cast_ofNat] at hp
    have hr := abs_max_sub_max_le_abs
      (u j*(P.ε+salience P.Ls (mindValue z j))+∑ k,mindRelation z j k*mindActivity z k)
      (Jb j) 0
    rw [max_eq_left (hJb j)] at hr
    have he : u j*(P.ε+salience P.Ls (mindValue z j))+
        (∑ k,mindRelation z j k*mindActivity z k)-Jb j=
        (u j*(P.ε+salience P.Ls (mindValue z j))-u j*(P.ε+v j))+
          ∑ k,mindRelation z j k*mindActivity z k := by dsimp only [Jb]; ring
    have hrr : J j=max (u j*(P.ε+salience P.Ls (mindValue z j))+
        ∑ k,mindRelation z j k*mindActivity z k) 0 := by
      change max (drive P.ε P.Ls (u j) 0 (mindValue z j)+0+_) 0=_
      simp only [drive,zero_div,add_zero]
    rw [hrr]
    apply hr.trans
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add hd hp)
  have hn := normalizedTarget_lipschitz (g:=P.activity.g) P.activity.σ_pos J Jb
    (fun _ ↦ le_max_right _ _) hJb i
  have hs : (∑ j,|J j-Jb j|) ≤ (d+3)*(P.R*Qu*Δv+(d+3)*K*X) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_ofNat] using
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hraw j)
  apply hn.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  have hbase : 0 ≤ P.R*Qu*Δv+(d+3)*K*X := by positivity
  have hi := mul_le_mul_of_nonneg_right
    (by linarith : (d+3 : ℝ) ≤ (d+3 : ℝ)+1) hbase
  have heq : (d+3+1)/(P.activity.σ/P.R)*(Qu*Δv+(d+3)*K*X/P.R)=
      ((d+3+1)/P.activity.σ)*(P.R*Qu*Δv+(d+3)*K*X) := by
    field_simp
  rw [heq]
  calc
    _ ≤ (1/P.activity.σ)*((d+3+1)*(P.R*Qu*Δv+(d+3)*K*X)) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

end
end MindFormal.A617Judgment.SupportLearning.Parameters
