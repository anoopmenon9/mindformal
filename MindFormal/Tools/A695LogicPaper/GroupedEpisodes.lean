import MindFormal.Tools.A617Judgment.EpisodeFiniteCorner

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Grouped
noncomputable section
open Matrix A617Judgment.Episodes
open scoped BigOperators NNReal Topology
variable {G J : ℕ} [NeZero G] [NeZero J]

abbrev Port (G J : ℕ) := Fin (G*J)
def groupIndex (i : Port G J) : Fin G := (finProdFinEquiv.symm i).1

omit [NeZero G] [NeZero J] in
theorem sum_ports (f : Port G J → ℝ) :
    (∑ i,f i) = ∑ g : Fin G,∑ j : Fin J,f (finProdFinEquiv (g,j)) := by
  rw [← Equiv.sum_comp finProdFinEquiv f]
  exact Fintype.sum_prod_type _

def within : Matrix (Port G J) (Port G J) ℝ :=
  fun i j ↦ if groupIndex i=groupIndex j then 1/(J:ℝ) else 0

def all : Matrix (Port G J) (Port G J) ℝ := fun _ _ ↦ 1/(G*J:ℝ)

omit [NeZero G] [NeZero J] in
theorem within_symm (i j : Port G J) : within i j=within j i := by
  simp only [within,eq_comm]

omit [NeZero G] in
theorem within_row (i : Port G J) : (∑ j,within i j)=1 := by
  rw [sum_ports]
  simp [within,groupIndex,NeZero.ne J]

theorem all_row (i : Port G J) : (∑ j,all i j)=1 := by
  simp only [all,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp [NeZero.ne G,NeZero.ne J]

omit [NeZero G] in
theorem within_idem : (within (G := G) (J := J))*within=within := by
  ext i j
  rw [Matrix.mul_apply,sum_ports]
  simp only [within,groupIndex,Equiv.symm_apply_apply]
  by_cases h : (finProdFinEquiv.symm i).1=(finProdFinEquiv.symm j).1
  · simp [NeZero.ne J]
  · apply Eq.trans _ (ite_eq_right h).symm
    apply Finset.sum_eq_zero
    intro g _
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with h1 h2 h2
    · exact False.elim (h (h1.trans h2))
    all_goals ring

omit [NeZero G] in
theorem within_all : (within (G := G) (J := J))*all=all := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k,within i k*(1/(G*J:ℝ)))=1/(G*J:ℝ)
  rw [← Finset.sum_mul,within_row,one_mul]

omit [NeZero G] in
theorem all_within : (all (G := G) (J := J))*within=all := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [within_symm (j := j)]
  change (∑ k,(1/(G*J:ℝ))*within j k)=1/(G*J:ℝ)
  rw [← Finset.mul_sum,within_row,mul_one]

theorem all_idem : (all (G := G) (J := J))*all=all := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k,all i k*(1/(G*J:ℝ)))=1/(G*J:ℝ)
  rw [← Finset.sum_mul,all_row,one_mul]

def matrix (fast slow : ℝ) : Matrix (Port G J) (Port G J) ℝ :=
  fast • (within-1)+slow • (all-1)

def generator {fast slow : ℝ} (hf : 0 < fast) (hs : 0 < slow) :
    Generator (Port G J) where
  Q := matrix fast slow
  off_nonneg := by
    intro i j hij
    simp only [matrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.sub_apply,Matrix.one_apply_ne hij,sub_zero,all]
    have hw : 0 ≤ within (G := G) (J := J) i j := by
      unfold within; split_ifs <;> positivity
    have hg : (0:ℝ) < G := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne G))
    have hj : (0:ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne J))
    have hn : (0:ℝ) < G*J := mul_pos hg hj
    positivity
  row_zero := by
    intro i
    have hI : (∑ j : Port G J,(1 : Matrix (Port G J) (Port G J) ℝ) i j)=1 := by
      simp [Matrix.one_apply]
    simp only [matrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
      Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,within_row,all_row,
      hI,sub_self,mul_zero,add_zero]

theorem irreducible {fast slow : ℝ} (hf : 0 < fast) (hs : 0 < slow) :
    (generator (G := G) (J := J) hf hs).Irreducible := by
  intro i j
  by_cases hij : i=j
  · subst j; exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    change 0 < matrix fast slow i j
    simp only [matrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.sub_apply,Matrix.one_apply_ne hij,sub_zero,all]
    have hw : 0 ≤ within (G := G) (J := J) i j := by
      unfold within; split_ifs <;> positivity
    have hg : (0:ℝ) < G := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne G))
    have hj : (0:ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne J))
    have hn : (0:ℝ) < G*J := mul_pos hg hj
    positivity

theorem stationary {fast slow : ℝ} (hf : 0 < fast) (hs : 0 < slow) :
    (fun _ : Port G J ↦ (1/(G*J:ℝ))) ᵥ* (generator hf hs).Q=0 := by
  have hsym (i j : Port G J) : matrix fast slow i j=matrix fast slow j i := by
    simp only [matrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
    rw [within_symm]
    simp [all,Matrix.one_apply,eq_comm]
  ext i
  change (∑ k,(1/(G*J:ℝ))*matrix fast slow k i)=0
  simp_rw [hsym _ i]
  rw [← Finset.mul_sum]
  have hz := (generator (G := G) (J := J) hf hs).row_zero i
  change (∑ j,matrix fast slow i j)=0 at hz
  rw [hz,mul_zero]

theorem rate_cap {fast slow : ℝ} (hf : 0 < fast) (hs : 0 < slow) (i : Port G J) :
    -(fast+slow) ≤ (generator hf hs).Q i i := by
  change -(fast+slow) ≤ matrix fast slow i i
  simp only [matrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    Matrix.one_apply_eq,within,ite_true,all]
  have hg : (0:ℝ) < G := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne G))
  have hj : (0:ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne J))
  have hn : (0:ℝ) < G*J := mul_pos hg hj
  nlinarith [div_pos (by norm_num : (0:ℝ) < 1) hj,
    div_pos (by norm_num : (0:ℝ) < 1) hn]

def resolvent (fast slow z : ℝ) : Matrix (Port G J) (Port G J) ℝ :=
  all+(z/(z+slow)) • (within-all)+(z/(z+slow+fast)) • (1-within)

set_option maxHeartbeats 800000 in
-- Expanding the three projection components requires the larger algebra budget.
theorem resolvent_formula {fast slow z : ℝ} (hf : 0 < fast) (hs : 0 < slow)
    (hz : 0 < z) : (generator (G := G) (J := J) hf hs).resolvent z =
      resolvent fast slow z := by
  have hzs : z+slow ≠ 0 := ne_of_gt (by linarith)
  have hzsf : z+slow+fast ≠ 0 := ne_of_gt (by linarith)
  let Q := generator (G := G) (J := J) hf hs
  have hshift : Q.shifted z=(z+fast+slow) • (1 : Matrix (Port G J) (Port G J) ℝ)-
      fast • within-slow • all := by
    ext i j
    simp [Q,Generator.shifted,generator,matrix,Matrix.one_apply,Matrix.diagonal]
    split_ifs <;> ring
  have he : Q.shifted z * resolvent fast slow z =
      z • (1 : Matrix (Port G J) (Port G J) ℝ) := by
    rw [hshift]
    simp only [resolvent,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      within_idem,within_all,all_within,all_idem,smul_sub,smul_smul]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp
    ring
  have hi := congrArg (fun M : Matrix (Port G J) (Port G J) ℝ ↦ (Q.shifted z)⁻¹*M) he
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (Q.shifted_det_ne_zero hz)),Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one] at hi
  exact hi.symm

omit [NeZero G] [NeZero J] in
theorem within_nonneg (i j : Port G J) : 0 ≤ within i j := by
  unfold within
  split_ifs <;> positivity

omit [NeZero G] [NeZero J] in
theorem all_nonneg (i j : Port G J) : 0 ≤ all i j := by
  unfold all
  positivity

theorem row_difference {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i,0 ≤ p i) (hq : ∀ i,0 ≤ q i)
    (hps : ∑ i,p i=1) (hqs : ∑ i,q i=1) :
    (∑ i,|p i-q i|) ≤ 2 := by
  calc
    _ ≤ ∑ i,(p i+q i) := Finset.sum_le_sum fun i _ ↦
      (abs_sub _ _).trans (by rw [abs_of_nonneg (hp i),abs_of_nonneg (hq i)])
    _ = 2 := by rw [Finset.sum_add_distrib,hps,hqs]; norm_num

theorem mixing_error {fast slow z : ℝ} (hf : 0 < fast) (hs : 0 < slow)
    (hz : 0 < z) (i : Port G J) :
    (∑ j,|(generator hf hs).resolvent z i j-within i j|) ≤
      2*(slow/(z+slow)+z/(z+slow+fast)) := by
  rw [resolvent_formula hf hs hz]
  have ha : 0 ≤ slow/(z+slow) := by positivity
  have hb : 0 ≤ z/(z+slow+fast) := by positivity
  have h1 : (∑ j,|all i j-within i j|) ≤ 2 :=
    row_difference _ _ (all_nonneg i) (within_nonneg i) (all_row i) (within_row i)
  have h2 : (∑ j,|(1 : Matrix (Port G J) (Port G J) ℝ) i j-within i j|) ≤ 2 :=
    row_difference _ _ (fun j ↦ by simp only [Matrix.one_apply]; split_ifs <;> norm_num)
      (within_nonneg i) (by simp [Matrix.one_apply]) (within_row i)
  have he (j : Port G J) : resolvent fast slow z i j-within i j=
      slow/(z+slow)*(all i j-within i j)+
        z/(z+slow+fast)*((1 : Matrix (Port G J) (Port G J) ℝ) i j-within i j) := by
    simp only [resolvent,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    field_simp
    ring
  simp_rw [he]
  calc
    _ ≤ ∑ j,(|slow/(z+slow)*(all i j-within i j)|+
        |z/(z+slow+fast)*((1 : Matrix (Port G J) (Port G J) ℝ) i j-within i j)|) :=
      Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
    _ = slow/(z+slow)*(∑ j,|all i j-within i j|)+
        z/(z+slow+fast)*(∑ j,|(1 : Matrix (Port G J) (Port G J) ℝ) i j-within i j|) := by
      simp_rw [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    _ ≤ 2*(slow/(z+slow)+z/(z+slow+fast)) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 hb]

theorem finite_mixing {z ε : ℝ} (hz : 0 < z) (hε : 0 < ε) :
    ∃ fast slow : ℝ, 0 < fast ∧ 0 < slow ∧
      2*(slow/(z+slow)+z/(z+slow+fast)) < ε := by
  have hc : ContinuousAt (fun t : ℝ ↦ 2*(t/(z+t)+z*t/(z*t+t^2+1))) 0 := by
    fun_prop (disch := positivity)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      2*(t/(z+t)+z*t/(z*t+t^2+1)) < ε := by
    apply (hc.eventually (Iio_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    simpa using hε
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ),0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,he⟩ := (hpos.and he).exists
  refine ⟨1/t,t,by positivity,ht,?_⟩
  have hid : z/(z+t+1/t)=z*t/(z*t+t^2+1) := by
    field_simp
  rwa [hid]

end
end MindFormal.A695LogicPaper.Grouped
