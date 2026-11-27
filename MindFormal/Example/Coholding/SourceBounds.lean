import MindFormal.Example.Coholding.SourceResidual
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: finite physical and branch enclosures for the full quadratic
comparison. These are properties of a declared approximate reference,
not assumptions about the stochastic trajectory. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def referenceBox : Fin 2 → ℚ × ℚ := ![(0,1/1000000),(0,1/25000)]

/-- Factor the single associate/item link to retain positivity at epsilon zero. -/
def physicalE (joint : Bool) (c : Coord) : RExpr (Fin 2) :=
  if joint = false ∧ c = .inl (2,0) then
    .mul (.var 0) (.add (.const 1) (.mul (.const (-1/200)) (.var 1)))
  else approximateE joint c

theorem eval_physicalE (joint : Bool) (c : Coord) (ε t : ℝ) :
    (physicalE joint c).eval ![ε,t] = approximate joint ε t c := by
  unfold physicalE
  split_ifs with h
  · rcases h with ⟨rfl,rfl⟩
    norm_num [RExpr.eval,approximate,coefficient0,coefficient1,coefficient2,reval]
    ring
  · exact eval_approximateE joint c ε t

theorem reference_enclosure_check : ∀ joint c,
    ((physicalE joint c).bound referenceBox).ok = true ∧
    0 ≤ ((physicalE joint c).bound referenceBox).lo ∧
    ((physicalE joint c).bound referenceBox).hi ≤ 1/5 := by
  decide +kernel

theorem held_enclosure_check : ∀ joint i,
    (joint = true ∨ i = (0 : Fin 3)) →
    9/100 ≤ ((physicalE joint (.inr (.inl i))).bound referenceBox).lo ∧
    ((physicalE joint (.inr (.inl i))).bound referenceBox).hi ≤ 11/100 := by
  decide +kernel

theorem associate_enclosure_check :
    9/100 ≤ ((physicalE true (.inl (2,2))).bound referenceBox).lo := by
  decide +kernel

theorem reference_in_box {ε t : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000)) :
    RExpr.InBox referenceBox ![ε,t] := by
  intro i
  fin_cases i <;> norm_num [referenceBox]
  · exact hε
  · exact ht

theorem coordinate_bounds (joint : Bool) {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000)) (c : Coord) :
    approximate joint ε t c ∈ Icc (0 : ℝ) (1/5) := by
  have hc := reference_enclosure_check joint c
  have hr := (RExpr.bound_sound referenceBox (physicalE joint c) hc.1).1 _
    (reference_in_box hε ht)
  rw [eval_physicalE] at hr
  have hlo : (0 : ℝ) ≤ (((physicalE joint c).bound referenceBox).lo : ℝ) := by
    exact_mod_cast hc.2.1
  have hhi : (((physicalE joint c).bound referenceBox).hi : ℝ) ≤ 1/5 := by
    have hh : (((physicalE joint c).bound referenceBox).hi : ℝ) ≤ ((1/5 : ℚ) : ℝ) := by
      exact_mod_cast hc.2.2
    norm_num at hh ⊢
    exact hh
  exact ⟨hlo.trans hr.1,hr.2.trans hhi⟩

theorem held_activity_bounds (joint : Bool) {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000)) (i : Fin 3)
    (hi : joint = true ∨ i = 0) :
    mindActivity (approximate joint ε t) i ∈ Icc (9/100 : ℝ) (11/100) := by
  have hc := reference_enclosure_check joint (.inr (.inl i))
  have hh := held_enclosure_check joint i hi
  have hr := (RExpr.bound_sound referenceBox (physicalE joint (.inr (.inl i))) hc.1).1 _
    (reference_in_box hε ht)
  rw [eval_physicalE] at hr
  have hlo : (9/100 : ℝ) ≤ (((physicalE joint (.inr (.inl i))).bound referenceBox).lo : ℝ) := by
    have hx : ((9/100 : ℚ) : ℝ) ≤ (((physicalE joint (.inr (.inl i))).bound referenceBox).lo : ℝ) := by
      exact_mod_cast hh.1
    norm_num at hx ⊢
    exact hx
  have hhi : (((physicalE joint (.inr (.inl i))).bound referenceBox).hi : ℝ) ≤ 11/100 := by
    have hx : (((physicalE joint (.inr (.inl i))).bound referenceBox).hi : ℝ) ≤ ((11/100 : ℚ) : ℝ) := by
      exact_mod_cast hh.2
    norm_num at hx ⊢
    exact hx
  exact ⟨hlo.trans hr.1,hr.2.trans hhi⟩

theorem reference_physical (joint : Bool) {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000)) :
    PhysicalMindState (approximate joint ε t) := by
  exact ⟨fun i ↦ (coordinate_bounds joint hε ht (.inr (.inl i))).1,
    fun i l ↦ (coordinate_bounds joint hε ht (.inr (.inr (.inr (i,l))))).1⟩

theorem input_bounds (joint : Bool) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000)) (i : Fin 3) :
    sourceInput joint ε i ∈ Icc (0 : ℝ) ε := by
  rcases hε with ⟨h0,he⟩
  fin_cases i <;> cases joint <;> norm_num [sourceInput]
  all_goals (try constructor) <;> nlinarith [sq_nonneg ε]

theorem raw_input_nonnegative (joint : Bool) {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000))
    (q : Fin 3 → ℝ) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    0 ≤ rawReferenceInput joint ε t q i := by
  apply add_nonneg
  · exact add_nonneg (input_bounds joint hε i).1 (mul_nonneg (sq_nonneg ε) (hq i).1)
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (coordinate_bounds joint hε ht (.inl (i,j))).1
      (coordinate_bounds joint hε ht (.inr (.inl j))).1

theorem pool_bounds (joint : Bool) {ε t : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1/1000000))
    (ht : t ∈ Icc (0 : ℝ) (1/25000))
    (q : Fin 3 → ℝ) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) :
    referencePool joint ε t q ∈ Icc (1 : ℝ) 2 := by
  have hp (i j : Fin 3) :
      mindRelation (approximate joint ε t) i j*mindActivity (approximate joint ε t) j ≤ 1/25 := by
    calc
      _ ≤ (1/5 : ℝ)*(1/5) := mul_le_mul (coordinate_bounds joint hε ht (.inl (i,j))).2
        (coordinate_bounds joint hε ht (.inr (.inl j))).2
        (coordinate_bounds joint hε ht (.inr (.inl j))).1 (by norm_num)
      _ = 1/25 := by norm_num
  have hu (i : Fin 3) : rawReferenceInput joint ε t q i ≤ ε+ε^2+3/25 := by
    have hsum : (∑ j, mindRelation (approximate joint ε t) i j*
        mindActivity (approximate joint ε t) j) ≤ 3/25 := by
      have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hp i j)
      norm_num at hh ⊢
      exact hh
    unfold rawReferenceInput sourceDrive
    nlinarith [(input_bounds joint hε i).2,
      mul_le_mul_of_nonneg_left (hq i).2 (sq_nonneg ε)]
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ raw_input_nonnegative joint hε ht q hq i)
  · have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hu i)
    norm_num at hh
    unfold referencePool
    nlinarith [sq_nonneg (1/1000000-ε),mul_nonneg hε.1 (sub_nonneg.mpr hε.2)]

end
end MindFormal.CoholdingSource
