import MindFormal.Example.A617Judgment.FiveSupport
import MindFormal.Example.A617Judgment.FiveCalendar
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! J15's two full-pool comparison cells and the shared F1 event. -/
namespace MindFormal.A617Judgment.FiveContent
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : Native hB}

def cut (k : ℕ) : ℝ := if k=0 then 0 else if k=1 then 1 / 4 else 1 / 2

theorem cut_monotone : Monotone cut := by
  intro i j hij
  unfold cut
  split_ifs <;> norm_num <;> omega

def comparison (L : r.Regulator) : A595Finite.Read (parameters L) where
  cells := 2
  cut := cut
  ordered := cut_monotone
  first := rfl
  last := by norm_num [cut]
  load := cellLoad
  error _ _ := supportAllowance
  load_nonneg k i := by
    unfold cellLoad
    split_ifs <;> exact (input_bounds _ i).1
  start _ := 0
  startError _ := 0
  initial := by
    intro ω hω i
    change r.path () 0 ω = 0 at hω
    change |mindActivity (r.path () 0 ω) i - 0| ≤ 0
    rw [hω]
    norm_num [mindActivity]
  cellInputs k := {cellLoad k}
  input := by
    intro ω _ k hk t ht
    change (actual L).input t.toNNReal ω () = cellLoad k
    interval_cases k
    · norm_num only [cut, ite_true, zero_add, one_ne_zero, ite_false] at ht
      have ht0 : 0 ≤ t := ht.1.le
      simpa only [cellLoad, ite_true] using
        actual_input_first L ω t.toNNReal (by simpa only [Real.coe_toNNReal t ht0] using ht)
    · norm_num only [cut, one_ne_zero, ite_false, ite_true, Nat.reduceAdd,
        OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat] at ht
      have ht0 : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 1 / 4).trans ht.1.le
      simpa only [cellLoad, one_ne_zero, ite_false] using
        actual_input_second L ω t.toNNReal (by simpa only [Real.coe_toNNReal t ht0] using ht)
  support := by
    intro k _ s hs u q hu _ hcell hq i
    have he : u = cellLoad k := hcell
    rw [← he]
    exact support_bound hs u q hu hq i

def template (L : r.Regulator) : A595Finite.Template (nativeComplete L) () (1 / 2) where
  parameters := parameters L
  noise := noise L
  comparison := comparison L

theorem failure_bound (L : r.Regulator) : (noise L).failure ≤ 80*Real.exp (-100) := by
  unfold A595Finite.Noise.failure
  apply (min_le_right _ _).trans
  change (0 + ∑ _k : Noise, CountableScopeRepair.rowPrice
    (1 / 100000) ((1 / 1000000:ℝ)^2*(1 / 2))) ≤ _
  norm_num [CountableScopeRepair.rowPrice,source_count]
  ring_nf
  exact le_rfl

theorem reference_contrast (L : r.Regulator) :
    (comparison L).reference 0 (1 / 2) - (comparison L).reference 1 (1 / 2) =
      (1-Real.exp (-(5 / 2:ℝ)))*((3 / 8)*Real.exp (-(5 / 2:ℝ))+20 / 47) := by
  have he : Real.exp (-5:ℝ) = Real.exp (-(5 / 2:ℝ))^2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  norm_num [A595Finite.Read.reference,comparison,piecewiseComparison,comparisonWeight,
    cut,cellLoad,inputVector,normalizedTarget,pool,Fin.sum_univ_succ,
    nativeComplete,BoundedNative.complete,PrimitiveGroup.NativeContinuation.Regulator.observed,
    primitive,mind,RationalMind.toInstance,data,he,Finset.sum_range_succ]
  ring

theorem read_error (L : r.Regulator) (i : Fin 5) :
    (comparison L).errorBound i (1 / 2) < 14884 / 1000000 := by
  have h0 := target_error_bound 0 (by omega) i
  have h1 := target_error_bound 1 (by omega) i
  have hw0 : 0 ≤ Real.exp (-(5 / 2:ℝ))-Real.exp (-5:ℝ) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))
  have hw1 : 0 ≤ 1-Real.exp (-(5 / 2:ℝ)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hm0 := mul_le_mul_of_nonneg_left h0.le hw0
  have hm1 := mul_le_mul_of_nonneg_left h1.le hw1
  have hid : (comparison L).errorBound i (1 / 2) =
      (Real.exp (-(5 / 2:ℝ))-Real.exp (-5:ℝ))*
        comparisonTargetError 1 (cellLoad 0) (fun _ ↦ supportAllowance) i +
      (1-Real.exp (-(5 / 2:ℝ)))*
        comparisonTargetError 1 (cellLoad 1) (fun _ ↦ supportAllowance) i + 4 / 100000 := by
    norm_num [A595Finite.Read.errorBound,comparison,comparisonWeight,cut,
      nativeComplete,BoundedNative.complete,PrimitiveGroup.NativeContinuation.Regulator.observed,
      primitive,mind,RationalMind.toInstance,data,parameters,Finset.sum_range_succ]
  rw [hid]
  nlinarith [Real.exp_pos (-5:ℝ)]

end
end MindFormal.A617Judgment.FiveContent
