import MindFormal.Example.A617Settling.CodeResponse
import MindFormal.Tools.A617Settling.ScoreCone
import MindFormal.Run.A617Settling.StrictCodes
import MindFormal.Run.A617Settling.WeakLimits
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Continuous score reads of the original IV/V rules. At physical states
the zero awareness bar adds no extra qualification boundary. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def scoreReading (c : Bool) : C(PhysicalArray,ℝ) :=
  ⟨fun s ↦ score c (activity s) (value s 0) (value s 1) - if c then 1 else 3,by
    cases c <;> simp only [score,Bool.false_eq_true,ite_false,ite_true]
    all_goals
      simp only [Real.tanh_eq_sinh_div_cosh]
      unfold activity value mindActivity mindValue
      fun_prop (disch := intro z; exact (Real.cosh_pos _).ne')⟩

theorem scoreReading_converge {H : ℝ} (c : Bool)
    (x : ℕ → C(HorizonTime H, PhysicalArray)) (y : C(HorizonTime H, PhysicalArray))
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n ↦ (scoreReading c).comp (x n)) atTop (𝓝 ((scoreReading c).comp y)) :=
  (scoreReading c).continuous_postcomp.tendsto y |>.comp hx

theorem extended_read_converge {H : ℝ} (hH : 0 ≤ H)
    (x : ℕ → C(HorizonTime H, ℝ)) (y : C(HorizonTime H, ℝ))
    (hx : Tendsto x atTop (𝓝 y)) (t : ℕ → ℝ) (v : ℝ) (ht : Tendsto t atTop (𝓝 v)) :
    Tendsto (fun n ↦ (x n).IccExtend hH (t n)) atTop (𝓝 (y.IccExtend hH v)) := by
  have hproj : Tendsto (fun n ↦ projIcc 0 H hH (t n)) atTop (𝓝 (projIcc 0 H hH v)) :=
    (continuous_projIcc.tendsto v).comp ht
  have hpair : Tendsto (fun n ↦ (x n,projIcc 0 H hH (t n))) atTop
      (𝓝 (y,projIcc 0 H hH v)) := by
    rw [nhds_prod_eq]
    exact hx.prodMk hproj
  exact ((continuous_eval : Continuous
    (fun p : C(HorizonTime H,ℝ) × HorizonTime H ↦ p.1 p.2)).tendsto
    (y,projIcc 0 H hH v)).comp hpair

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

omit [Nonempty A] in
theorem segment_native_times_strict (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A)
    (x : A → C(HorizonTime (H : ℝ), PhysicalState 1 2 Unit Unit)) (c : A × Bool) (L : ℕ) :
    let D := residualSegment ε hε G complete H s w
    StrictNativeTimes H ((s.1 c.1).2.2 c.2) (clockPause c.2)
      (nativeTimes (D.observe x c) L)
      (fun t ↦ scoreReading c.2 ((physicalPathValue (x c.1)).IccExtend H.coe_nonneg t)) := by
  intro D
  apply nativeTimes_strict_of_qualifies ((s.1 c.1).2.2 c.2) (D.observe x c) L
  intro t _ i
  rw [residualGuard_qualifies]
  apply and_congr_right
  intro _
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have hp : 0 ≤ mindActivity (((x c.1).IccExtend H.coe_nonneg t).val) 0 :=
    ((x c.1).IccExtend H.coe_nonneg t).property.1 0
  have hval : (physicalPathValue (x c.1)).IccExtend H.coe_nonneg t =
      ((x c.1).IccExtend H.coe_nonneg t).val := rfl
  rcases c with ⟨a,c⟩
  cases c
  · change 0 ≤ activity _+(Real.tanh (value _ 0)-Real.tanh (value _ 1))/10-3 ↔ _
    simp only [scoreReading,score,ContinuousMap.coe_mk,Bool.false_eq_true,ite_false,
      sub_eq_add_neg,hval]
  · change 0 ≤ min (mindActivity _ 0-0)
      (activity _+(Real.tanh (value _ 0)+Real.tanh (value _ 1))/10-1) ↔ _
    rw [sub_zero,le_min_iff]
    simpa only [scoreReading,score,ContinuousMap.coe_mk,ite_true,hval] using
      (and_iff_right hp : (0 ≤ mindActivity (((x a).IccExtend H.coe_nonneg t).val) 0 ∧
        0 ≤ scoreReading true ((physicalPathValue (x a)).IccExtend H.coe_nonneg t)) ↔ _)

end
end MindFormal.A617Settling
