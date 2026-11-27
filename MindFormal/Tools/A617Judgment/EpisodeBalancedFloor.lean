import MindFormal.Tools.A617Judgment.EpisodeBalance
import MindFormal.Tools.A617Judgment.EpisodeRelabel
set_option linter.style.header false

/-! A uniform positive floor over balanced finite presentation tables.
Zero conditional entries are retained. The floor depends only on the
dimensions, the two physical hold rates and the trace rate. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E] [DecidableEq H]
namespace Table
variable (R : Table E H)

theorem resolvent_evidence_evidence {z : ℝ} (hz : 0 < z) (e f : E) :
    R.generator.resolvent z (.inl f) (.inl e) =
      z*(if f=e then 1 else 0)/(z+R.a)+
        R.a*R.b*R.π e/((z+R.a)*(z+R.a+R.b)) := by
  have he := congrFun (R.evidence_column hz e) (.inl f)
  simp only [Generator.rateSolution,Matrix.mulVec,dotProduct,Pi.single_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true] at he
  change z*(R.generator.shifted z)⁻¹ (.inl f) (.inl e) = _
  rw [he]
  dsimp only [evidenceColumn]
  field_simp

theorem resolvent_hypothesis_hypothesis {z : ℝ} (hz : 0 < z) (h k : H) :
    R.generator.resolvent z (.inr k) (.inr h) =
      z*(if k=h then 1 else 0)/(z+R.b)+
        R.a*R.b*R.marginal h/((z+R.b)*(z+R.a+R.b)) := by
  have he := congrFun (R.hypothesis_column hz h) (.inr k)
  simp only [Generator.rateSolution,Matrix.mulVec,dotProduct,Pi.single_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true] at he
  change z*(R.generator.shifted z)⁻¹ (.inr k) (.inr h) = _
  rw [he]
  dsimp only [hypothesisColumn]
  field_simp

def balancedResolventFloor (z : ℝ) : ℝ :=
  min (R.a*R.b/((Fintype.card E : ℝ)*(z+R.a)*(z+R.a+R.b)))
    (min (R.b/((Fintype.card E : ℝ)*(z+R.a+R.b)))
      (min (R.a^2*R.b/((Fintype.card H : ℝ)*(z+R.a)*(z+R.b)*(z+R.a+R.b)))
        (R.a*R.b/((Fintype.card H : ℝ)*(z+R.b)*(z+R.a+R.b)))))

variable [Nonempty E] [Nonempty H]

omit [DecidableEq E] [DecidableEq H] in
theorem balancedResolventFloor_pos {z : ℝ} (hz : 0 < z) :
    0 < R.balancedResolventFloor z := by
  have he : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha := R.a_pos
  have hb := R.b_pos
  unfold balancedResolventFloor
  positivity

theorem balanced_resolvent_floor (hbal : R.Balanced) {z : ℝ} (hz : 0 < z)
    (i j : E ⊕ H) : R.balancedResolventFloor z ≤ R.generator.resolvent z i j := by
  have ha := R.a_pos
  have hb := R.b_pos
  have he : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (Fintype.card E))
  have hh : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (Fintype.card H))
  have hza : z+R.a ≠ 0 := ne_of_gt (add_pos hz ha)
  have hzb : z+R.b ≠ 0 := ne_of_gt (add_pos hz hb)
  have hzs : z+R.a+R.b ≠ 0 := ne_of_gt (add_pos (add_pos hz ha) hb)
  cases i with
  | inl e => cases j with
    | inl f =>
      rw [R.resolvent_evidence_evidence hz,hbal.1]
      have h0 : 0 ≤ z*(if e=f then 1 else 0)/(z+R.a) := by positivity
      have heq : R.a*R.b*(1/(Fintype.card E : ℝ))/((z+R.a)*(z+R.a+R.b)) =
          R.a*R.b/((Fintype.card E : ℝ)*(z+R.a)*(z+R.a+R.b)) := by field_simp [he,hh,hza,hzb,hzs]
      rw [heq]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left h0)
    | inr h =>
      rw [R.resolvent_evidence_hypothesis hz,hbal.2]
      have hp := R.P_nonneg e h
      have h0 : 0 ≤ z*R.a/((z+R.a)*(z+R.b))*R.P e h := by positivity
      have heq : z*R.a/((z+R.a)*(z+R.b))*
          (R.P e h+R.a*R.b*(1/(Fintype.card H : ℝ))/(z*(z+R.a+R.b))) =
          z*R.a/((z+R.a)*(z+R.b))*R.P e h+
            R.a^2*R.b/((Fintype.card H : ℝ)*(z+R.a)*(z+R.b)*(z+R.a+R.b)) := by
        field_simp [ne_of_gt hz,he,hh,hza,hzb,hzs]
      rw [heq]
      exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
        (le_add_of_nonneg_left h0)
  | inr h => cases j with
    | inl e =>
      rw [R.resolvent_hypothesis_evidence hz,hbal.1]
      have heq : R.b*(1/(Fintype.card E : ℝ))/(z+R.a+R.b) =
          R.b/((Fintype.card E : ℝ)*(z+R.a+R.b)) := by field_simp [he,hh,hza,hzb,hzs]
      rw [heq]
      exact (min_le_right _ _).trans (min_le_left _ _)
    | inr k =>
      rw [R.resolvent_hypothesis_hypothesis hz,hbal.2]
      have h0 : 0 ≤ z*(if h=k then 1 else 0)/(z+R.b) := by positivity
      have heq : R.a*R.b*(1/(Fintype.card H : ℝ))/((z+R.b)*(z+R.a+R.b)) =
          R.a*R.b/((Fintype.card H : ℝ)*(z+R.b)*(z+R.a+R.b)) := by field_simp [he,hh,hza,hzb,hzs]
      rw [heq]
      exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans
        (le_add_of_nonneg_left h0)

def balancedOccupancyFloor : ℝ :=
  min (R.b/((Fintype.card E : ℝ)*(R.a+R.b)))
    (R.a/((Fintype.card H : ℝ)*(R.a+R.b)))

omit [DecidableEq E] [DecidableEq H] in
theorem balancedOccupancyFloor_pos : 0 < R.balancedOccupancyFloor := by
  have he : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha := R.a_pos
  have hb := R.b_pos
  unfold balancedOccupancyFloor
  positivity

omit [DecidableEq E] [DecidableEq H] [Nonempty E] [Nonempty H] in
theorem balanced_occupancy_floor (hbal : R.Balanced) (i : E ⊕ H) :
    R.balancedOccupancyFloor ≤ R.occupancy i := by
  cases i with
  | inl e =>
    have heq : R.occupancy (.inl e) = R.b/((Fintype.card E : ℝ)*(R.a+R.b)) := by
      simp only [occupancy,Pi.smul_apply,smul_eq_mul,weight,hbal.1]
      simp only [div_eq_mul_inv,_root_.mul_inv_rev]
      ring
    rw [heq]
    exact min_le_left _ _
  | inr h =>
    have heq : R.occupancy (.inr h) = R.a/((Fintype.card H : ℝ)*(R.a+R.b)) := by
      simp only [occupancy,Pi.smul_apply,smul_eq_mul,weight,hbal.2]
      simp only [div_eq_mul_inv,_root_.mul_inv_rev]
      ring
    rw [heq]
    exact min_le_right _ _

theorem balanced_association_floor (hbal : R.Balanced) {A Alo z : ℝ}
    (hAlo : 0 < Alo) (hA : Alo ≤ A) (hz : 0 < z) (i j : E ⊕ H) :
    Alo*R.balancedOccupancyFloor*R.balancedResolventFloor z ≤ R.association A z i j := by
  have hdi := R.occupancy_pos i
  have hdj := R.occupancy_pos j
  have hdf := R.balancedOccupancyFloor_pos
  have hrf := R.balancedResolventFloor_pos hz
  have hR := R.balanced_resolvent_floor hbal hz j i
  have hi1 : R.occupancy i ≤ 1 := by
    have hh := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) ↦ (R.occupancy_pos k).le)
      (Finset.mem_univ i)
    rwa [R.occupancy_sum] at hh
  have hmult := mul_le_mul
    (mul_le_mul hA (R.balanced_occupancy_floor hbal j) hdf.le (hAlo.trans_le hA).le)
    hR hrf.le (mul_nonneg (hAlo.trans_le hA).le hdj.le)
  unfold association
  apply (le_div_iff₀ hdi).mpr
  exact (mul_le_of_le_one_right (by positivity) hi1).trans hmult

end Table
end
end MindFormal.A617Judgment.Episodes
