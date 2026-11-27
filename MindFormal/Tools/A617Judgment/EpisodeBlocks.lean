import MindFormal.Tools.A617Judgment.EpisodeMatrix
import MindFormal.Tools.A617Judgment.EpisodeResolvent
set_option linter.style.header false

/-! Direct block inversion of the actual two-stage generator. The formulas
retain zero entries of the presentation matrix and all receiver exposures. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E] [DecidableEq H]
namespace Table
variable (T : Table E H)

theorem Q_mul_evidence (v : E ⊕ H → ℝ) (e : E) :
    (T.generator.Q *ᵥ v) (.inl e) =
      -T.a*v (.inl e)+T.a*(∑ h, T.P e h*v (.inr h)) := by
  simp [generator,Q,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
    ite_mul,← Finset.mul_sum,mul_assoc]

theorem Q_mul_hypothesis (v : E ⊕ H → ℝ) (h : H) :
    (T.generator.Q *ᵥ v) (.inr h) =
      T.b*(∑ e, T.π e*v (.inl e))-T.b*v (.inr h) := by
  simp [generator,Q,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
    ite_mul,← Finset.mul_sum,mul_assoc,sub_eq_add_neg]

def evidenceColumn (z : ℝ) (e : E) : E ⊕ H → ℝ
  | .inl f => (if f=e then 1 else 0)/(z+T.a)+
      T.a*T.b*T.π e/((z+T.a)*z*(z+T.a+T.b))
  | .inr _ => T.b*T.π e/(z*(z+T.a+T.b))

def hypothesisColumn (z : ℝ) (h : H) : E ⊕ H → ℝ
  | .inl e => T.a/((z+T.a)*(z+T.b))*T.P e h+
      T.a^2*T.b*T.marginal h/((z+T.a)*(z+T.b)*z*(z+T.a+T.b))
  | .inr k => (if k=h then 1 else 0)/(z+T.b)+
      T.a*T.b*T.marginal h/((z+T.b)*z*(z+T.a+T.b))

theorem evidence_column {z : ℝ} (hz : 0 < z) (e : E) :
    T.generator.rateSolution z (Pi.single (.inl e) 1) = T.evidenceColumn z e := by
  have hza : z+T.a ≠ 0 := ne_of_gt (add_pos hz T.a_pos)
  have hzs : z+T.a+T.b ≠ 0 := ne_of_gt (add_pos (add_pos hz T.a_pos) T.b_pos)
  apply T.generator.rateSolution_unique hz
  intro i
  cases i with
  | inl f =>
    rw [T.Q_mul_evidence]
    simp only [evidenceColumn]
    rw [← Finset.sum_mul,T.P_sum,one_mul]
    by_cases hf : f=e
    · subst f
      simp only [ite_true,Pi.single_eq_same]
      field_simp [ne_of_gt hz,hza,hzs]; ring
    · simp only [hf,ite_false,Pi.single_eq_of_ne (fun he ↦ hf (Sum.inl.inj he))]
      field_simp [ne_of_gt hz,hza,hzs]; ring
  | inr h =>
    rw [T.Q_mul_hypothesis]
    have hs : (∑ f, T.π f*T.evidenceColumn z e (.inl f)) =
        T.π e/(z+T.a)+T.a*T.b*T.π e/((z+T.a)*z*(z+T.a+T.b)) := by
      calc
        _ = (∑ f, T.π f*((if f=e then 1 else 0)/(z+T.a)))+
            ∑ f, T.π f*(T.a*T.b*T.π e/((z+T.a)*z*(z+T.a+T.b))) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro f _
          dsimp only [evidenceColumn]
          ring
        _ = _ := by
          have h1 : (∑ f, T.π f*((if f=e then 1 else 0)/(z+T.a))) = T.π e/(z+T.a) := by
            simp [mul_ite,div_eq_mul_inv]
          rw [h1,← Finset.sum_mul,T.π_sum,one_mul]
    rw [hs]
    simp only [evidenceColumn,Pi.single_eq_of_ne Sum.inr_ne_inl]
    field_simp [ne_of_gt hz,hza,hzs]; ring

theorem hypothesis_column {z : ℝ} (hz : 0 < z) (h : H) :
    T.generator.rateSolution z (Pi.single (.inr h) 1) = T.hypothesisColumn z h := by
  have hza : z+T.a ≠ 0 := ne_of_gt (add_pos hz T.a_pos)
  have hzb : z+T.b ≠ 0 := ne_of_gt (add_pos hz T.b_pos)
  have hzs : z+T.a+T.b ≠ 0 := ne_of_gt (add_pos (add_pos hz T.a_pos) T.b_pos)
  apply T.generator.rateSolution_unique hz
  intro i
  cases i with
  | inl e =>
    rw [T.Q_mul_evidence]
    have hs : (∑ k, T.P e k*T.hypothesisColumn z h (.inr k)) =
        T.P e h/(z+T.b)+T.a*T.b*T.marginal h/((z+T.b)*z*(z+T.a+T.b)) := by
      calc
        _ = (∑ k, T.P e k*((if k=h then 1 else 0)/(z+T.b)))+
            ∑ k, T.P e k*(T.a*T.b*T.marginal h/((z+T.b)*z*(z+T.a+T.b))) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          dsimp only [hypothesisColumn]
          ring
        _ = _ := by
          have h1 : (∑ k, T.P e k*((if k=h then 1 else 0)/(z+T.b))) = T.P e h/(z+T.b) := by
            simp [mul_ite,div_eq_mul_inv]
          rw [h1,← Finset.sum_mul,T.P_sum,one_mul]
    rw [hs]
    simp only [hypothesisColumn,Pi.single_eq_of_ne Sum.inl_ne_inr]
    field_simp [ne_of_gt hz,hza,hzs]; ring
  | inr k =>
    rw [T.Q_mul_hypothesis]
    have hs : (∑ e, T.π e*T.hypothesisColumn z h (.inl e)) =
        T.a/((z+T.a)*(z+T.b))*T.marginal h+
        T.a^2*T.b*T.marginal h/((z+T.a)*(z+T.b)*z*(z+T.a+T.b)) := by
      calc
        _ = (T.a/((z+T.a)*(z+T.b)))*(∑ e, T.π e*T.P e h)+
            (∑ e, T.π e)*(T.a^2*T.b*T.marginal h/
              ((z+T.a)*(z+T.b)*z*(z+T.a+T.b))) := by
          rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro e _
          dsimp only [hypothesisColumn]
          ring
        _ = _ := by rw [T.π_sum,one_mul]; rfl
    rw [hs]
    simp only [hypothesisColumn]
    by_cases hk : k=h
    · subst k
      simp only [ite_true,Pi.single_eq_same]
      field_simp [ne_of_gt hz,hza,hzb,hzs]; ring
    · simp only [hk,ite_false,Pi.single_eq_of_ne (fun he ↦ hk (Sum.inr.inj he))]
      field_simp [ne_of_gt hz,hza,hzb,hzs]; ring

theorem resolvent_evidence_hypothesis {z : ℝ} (hz : 0 < z) (e : E) (h : H) :
    T.generator.resolvent z (.inl e) (.inr h) =
      z*T.a/((z+T.a)*(z+T.b))*
        (T.P e h+T.a*T.b*T.marginal h/(z*(z+T.a+T.b))) := by
  have he := congrFun (T.hypothesis_column hz h) (.inl e)
  simp only [Generator.rateSolution,Matrix.mulVec,dotProduct,Pi.single_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true] at he
  change z*(T.generator.shifted z)⁻¹ (.inl e) (.inr h) = _
  rw [he]
  dsimp only [hypothesisColumn]
  field_simp

theorem resolvent_hypothesis_evidence {z : ℝ} (hz : 0 < z) (h : H) (e : E) :
    T.generator.resolvent z (.inr h) (.inl e) =
      T.b*T.π e/(z+T.a+T.b) := by
  have he := congrFun (T.evidence_column hz e) (.inr h)
  simp only [Generator.rateSolution,Matrix.mulVec,dotProduct,Pi.single_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true] at he
  change z*(T.generator.shifted z)⁻¹ (.inr h) (.inl e) = _
  rw [he]
  dsimp only [evidenceColumn]
  field_simp

end Table
end
end MindFormal.A617Judgment.Episodes
