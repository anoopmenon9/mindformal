import MindFormal.Chapters.Ch02.UnconfinedActionRate.Initial
import MindFormal.Tools.BrownianOccupation.Clock
set_option linter.style.header false

namespace MindFormal.UnconfinedActionRate
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology UnconfinedLearning
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The physical-time count of actual closed-horizon V records. -/
def actionCount (D : PhysicalGlobalData 1 2 Unit Unit) (H : ℝ≥0) : ℕ :=
  Set.ncard {j : ℕ | censorNativeEvent H (D.event false j) ≠ none}

variable {Ω : Type*} [MeasurableSpace Ω]

theorem source_guard (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) (i : Fin 1) :
    (global ε hε G hG ω).reads.guards false ((global ε hε G hG ω).realPath t) i =
      contrast ((global ε hε G hG ω).state t) := by
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  change contrast ((global ε hε G hG ω).state t)-0 = _
  exact sub_zero _

theorem source_scale_pos (ε : ℝ) (hε : 0 < ε) :
    0 < ε*Real.sqrt (5/4:ℝ) := mul_pos hε (Real.sqrt_pos.mpr (by norm_num))

theorem source_sign (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hc : ∀ t : ℝ, 0 ≤ t → contrast ((global ε hε G hG ω).state t) =
      ε*Real.sqrt (5/4:ℝ)*brownian G t.toNNReal ω) :
    ∀ t, 0 ≤ t → ∀ i,
      0 ≤ (global ε hε G hG ω).reads.guards false
        ((global ε hε G hG ω).realPath t) i ↔ 0 ≤ brownian G t.toNNReal ω := by
  intro t ht i
  rw [source_guard, hc t ht]
  constructor
  · intro h
    exact nonneg_of_mul_nonneg_right h (source_scale_pos ε hε)
  · intro h
    exact mul_nonneg (source_scale_pos ε hε).le h

/-- Equality of every closed-horizon occupied index, before taking its
cardinality. This retains both endpoint acts and permanent deferral. -/
theorem source_indices (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hc : Continuous (fun t ↦ brownian G t ω))
    (hcontrast : ∀ t : ℝ, 0 ≤ t → contrast ((global ε hε G hG ω).state t) =
      ε*Real.sqrt (5/4:ℝ)*brownian G t.toNNReal ω) :
    ∀ H : ℝ≥0, ∀ j : ℕ,
      censorNativeEvent H ((global ε hε G hG ω).event false j) ≠ none ↔
        RefractoryOccupation.event (fun t ↦ brownian G t ω) 2 j ≤ H := by
  intro H j
  let D := global ε hε G hG ω
  have hs := schedule_before_sign H (D.native H false) (fun t ↦ brownian G t ω)
    hc (source_sign ε hε G hG ω hcontrast) j H le_rfl
  rw [← physicalGlobal_event_eq, ← physicalGlobal_native_event]
  constructor
  · intro he
    cases hn : ((D.native H false).search j).event with
    | none => exact False.elim (he hn)
    | some p =>
      exact hs.mp ⟨p.1,p.2,hn,((D.native H false).search j).attained p.1 p.2 hn |>.2.1⟩
  · intro he hn
    obtain ⟨a,i,ha,_⟩ := hs.mpr he
    rw [hn] at ha
    cases ha

theorem source_count (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hc : Continuous (fun t ↦ brownian G t ω))
    (hcontrast : ∀ t : ℝ, 0 ≤ t → contrast ((global ε hε G hG ω).state t) =
      ε*Real.sqrt (5/4:ℝ)*brownian G t.toNNReal ω) :
    ∀ H : ℝ≥0, actionCount (global ε hε G hG ω) H =
      RefractoryOccupation.count (fun t ↦ brownian G t ω) 2 H := by
  intro H
  apply congrArg Set.ncard
  ext j
  exact source_indices ε hε G hG ω hc hcontrast H j

/-- Actual global hit times, including infinity for absent future acts,
agree with the sign recursion; the singleton label is always zero. -/
theorem source_clock (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hc : Continuous (fun t ↦ brownian G t ω))
    (hcontrast : ∀ t : ℝ, 0 ≤ t → contrast ((global ε hε G hG ω).state t) =
      ε*Real.sqrt (5/4:ℝ)*brownian G t.toNNReal ω) (j : ℕ) :
    (global ε hε G hG ω).hitTime false j =
      RefractoryOccupation.event (fun t ↦ brownian G t ω) 2 j := by
  apply eq_of_le_coe_iff
  intro H
  rw [physicalGlobal_hitTime_le, physicalGlobal_event_eq]
  exact source_indices ε hε G hG ω hc hcontrast H j

/-- ST16 for the actual source run, on one all-time event. All solver,
admission, start, world, sign and record identifications are discharged. -/
theorem ae_native_rates (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (∀ t : ℝ, 0 ≤ t → contrast ((global ε hε G hG ω).state t) =
        ε*Real.sqrt (5/4:ℝ)*brownian G t.toNNReal ω) ∧
      (∀ H : ℝ≥0, actionCount (global ε hε G hG ω) H =
        RefractoryOccupation.count (fun t ↦ brownian G t ω) 2 H) ∧
      (∀ j, (global ε hε G hG ω).hitTime false j =
        RefractoryOccupation.event (fun t ↦ brownian G t ω) 2 j) ∧
      (global ε hε G hG ω).hitTime false 0 = 0 ∧
      (∀ H : ℝ≥0,
        Set.Finite {j | censorNativeEvent H ((global ε hε G hG ω).event false j) ≠ none}) ∧
      liminf (fun H : ℝ ↦ (actionCount (global ε hε G hG ω) H.toNNReal : ℝ)/H)
        atTop = 0 ∧
      limsup (fun H : ℝ ↦ (actionCount (global ε hε G hG ω) H.toNNReal : ℝ)/H)
        atTop = 1/2 := by
  have hB := brownian_law G
  filter_upwards [ae_global_identification ε hε G hG, hB.cont, hB.eval_zero_ae_eq_zero,
    BrownianOccupation.ae_sign_clock_rates hB (θ := 2) (by norm_num)] with ω hi hc hz hr
  have hcount := source_count ε hε G hG ω hc hi.1
  have hclock := source_clock ε hε G hG ω hc hi.1
  refine ⟨hi.1,hcount,hclock,?_,?_,?_,?_⟩
  · rw [hclock 0, RefractoryOccupation.event_zero hc (hz.symm ▸ le_rfl)]
  · exact fun H ↦ (physicalGlobal_event_count (global ε hε G hG ω) H false).1
  · simpa only [hcount] using hr.1
  · simpa only [hcount, NNReal.coe_ofNat] using hr.2

end
end MindFormal.UnconfinedActionRate
