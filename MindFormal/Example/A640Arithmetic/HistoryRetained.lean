import MindFormal.Example.A640Arithmetic.HistoryAcquisition

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def postLinks (taught : Bool) (i j : Fin 8) : ℝ := (links i j : ℝ)+teachingSlope taught i j

theorem post_rows (taught : Bool) (i : Fin 8) : ∑ j,|postLinks taught i j| ≤ 350 := by
  cases taught <;> fin_cases i <;>
    norm_num [postLinks,links,teachingSlope,checkingLinks,Fin.sum_univ_succ]

theorem post_trained : postLinks true=fun i j ↦ (checkingLinks (3/2) i j : ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [postLinks,links,teachingSlope,checkingLinks]

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} {taught : Bool} (C : Corridor G taught)
include C

theorem later_input {t : ℝ} (ht : t∈Ioc (1:ℝ) 111) (i : Fin 8) :
    G.input t i∈Icc (0:ℝ) (1/rootTiny) := by
  have ht' : t∈Icc (0:ℝ) 111 := ⟨by linarith [ht.1],ht.2⟩
  refine ⟨(C.input_bounds ht' i).1,?_⟩
  obtain ⟨mark,hm⟩ := C.input t ht'
  have hb := bonus_bounds 6 checkingCode checking_code mark i
  have hbase : baseline taught t i ≤ 99/(100*rootTiny) := by
    unfold baseline
    rw [ite_eq_right (not_le.mpr ht.1)]
    split_ifs <;> fin_cases i <;> norm_num [checkingReceived,rootTiny,tiny]
  rw [hm]
  change baseline taught t i+bonus 6 checkingCode mark i ≤ _
  have he : 99/(100*rootTiny)+2*tiny^2 ≤ 1/rootTiny := by norm_num [rootTiny,tiny]
  linarith

theorem later_field {t : ℝ} (ht : t∈Ioc (1:ℝ) 111) (i j : Fin 8) :
    |assembledDrift sourceMind.drift (G.input t) (G.pulse t) (G.state t) (.inl (i,j))| ≤
      3*rootTiny := by
  have ht' : t∈Icc (0:ℝ) 111 := ⟨by linarith [ht.1],ht.2⟩
  have hroot := rootTiny_pos
  have heps := tiny_pos
  let M := sourceMind.drift.gain
    (fun a b ↦ |assembledResidual sourceMind.drift (G.input t) (G.state t) a b|)
  have hr : |mindTrace (G.state t) j ()| ≤ 2 := by
    rw [abs_of_nonneg (C.trace t ht' j).1]
    exact (C.trace t ht' j).2
  have hu : |G.input t i| ≤ 1/rootTiny := by
    rw [abs_of_nonneg (C.later_input ht i).1]
    exact (C.later_input ht i).2
  have hg : |M| ≤ 2*tiny := gain _ _
  have hh := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr
    (by norm_num : (0:ℝ)≤1/2)) hu (abs_nonneg _) (by positivity)) hg
      (abs_nonneg _) (by positivity)
  have hmain : |(1/2)*mindTrace (G.state t) j ()*G.input t i*M| ≤ 2*rootTiny := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact hh.trans (by norm_num [rootTiny,tiny])
  have he := (abs_sub_le
    (assembledDrift sourceMind.drift (G.input t) (G.pulse t) (G.state t) (.inl (i,j)))
      ((1/2)*mindTrace (G.state t) j ()*G.input t i*M) 0)
  simp only [sub_zero] at he
  have he' := he.trans (add_le_add (C.relation_remainder ht' i j) hmain)
  have hsmall : 3000000*tiny ≤ rootTiny := by norm_num [rootTiny,tiny]
  linarith

/-- Every signed relation is physically retained through the full
preparation and query. The control keeps its unbalanced z/h column. -/
theorem retained_links {t : ℝ} (ht : t∈Icc (1:ℝ) 111) (i j : Fin 8) :
    |mindRelation (G.state t) i j-postLinks taught i j| ≤ 1000*rootTiny := by
  have hn : |G.driver t.toNNReal (.inl (i,j))-G.driver (1:ℝ).toNNReal (.inl (i,j))| ≤ 2*tiny := by
    have hn0 := C.noise 1 (by norm_num) (.inl (i,j))
    have hn1 := C.noise t ⟨by linarith [ht.1],ht.2⟩ (.inl (i,j))
    exact (abs_sub _ _).trans (by linarith)
  have hh := coordinate_affine G (.inl (i,j)) rfl (by norm_num : (0:ℝ)≤1) ht.1 hn
    (slope:=0) (fun r hr ↦ by
      rw [C.data,sub_zero]
      exact C.later_field ⟨hr.1,hr.2.le.trans ht.2⟩ i j)
  change |mindRelation (G.state t) i j-mindRelation (G.state 1) i j-0*(t-1)| ≤ _ at hh
  norm_num only [zero_mul,sub_zero] at hh
  have he : |mindRelation (G.state 1) i j-postLinks taught i j| ≤ 200000000*tiny := by
    simpa only [postLinks,mul_one,sub_add_eq_sub_sub] using C.teaching_links (t:=1) (by norm_num) i j
  have hb := (abs_sub_le (mindRelation (G.state t) i j) (mindRelation (G.state 1) i j)
    (postLinks taught i j)).trans (add_le_add hh he)
  have hm := mul_le_mul_of_nonneg_left (show t-1 ≤ 110 by linarith [ht.2])
    (show 0 ≤ 3*rootTiny by norm_num [rootTiny])
  have hs : 330*rootTiny+2*tiny+200000000*tiny ≤ 1000*rootTiny := by norm_num [rootTiny,tiny]
  linarith

theorem later_prediction {t : ℝ} (ht : t∈Icc (1:ℝ) 111) (i : Fin 8) :
    |∑ k,mindRelation (G.state t) i k*mindActivity (G.state t) k| ≤ 351 := by
  have ht' : t∈Icc (0:ℝ) 111 := ⟨by linarith [ht.1],ht.2⟩
  have hbase : |∑ k,postLinks taught i k*mindActivity (G.state t) k| ≤ 350*(1001/1000) := by
    calc
      _ ≤ ∑ k,|postLinks taught i k*mindActivity (G.state t) k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k,|postLinks taught i k| * (1001/1000) := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul,abs_of_nonneg (C.activity t ht' k).1]
        exact mul_le_mul_of_nonneg_left (C.activity t ht' k).2 (abs_nonneg _)
      _ = (∑ k,|postLinks taught i k|)*(1001/1000) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (post_rows taught i) (by norm_num)
  have he := sum_bound (fun k ↦ (mindRelation (G.state t) i k-postLinks taught i k)*mindActivity (G.state t) k)
    (A:=1001*rootTiny) (fun k ↦ by
      rw [abs_mul,abs_of_nonneg (C.activity t ht' k).1]
      have hh := mul_le_mul (C.retained_links ht i k) (C.activity t ht' k).2
        (C.activity t ht' k).1 (show 0 ≤ 1000*rootTiny by norm_num [rootTiny])
      nlinarith)
  have hx := abs_add_le (∑ k,(mindRelation (G.state t) i k-postLinks taught i k)*mindActivity (G.state t) k)
    (∑ k,postLinks taught i k*mindActivity (G.state t) k)
  rw [← Finset.sum_add_distrib] at hx
  simp_rw [sub_mul,sub_add_cancel] at hx
  rw [Finset.sum_sub_distrib] at hx
  simp_rw [sub_mul] at he
  norm_num [rootTiny] at he
  linarith

end Corridor
end
end MindFormal.A640Arithmetic.History
