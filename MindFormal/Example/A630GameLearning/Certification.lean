import MindFormal.Example.A630GameLearning.NextMarks
import MindFormal.Example.A630GameLearning.NativeNoise

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/10000000)) (arm : Bool)
    {B : GroupSources→ℝ≥0→Ω→ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he.1 (armZ_bounds arm)) hB}
    (L : r.Regulator)

/-- Actual marks and endogenous focus on the original complete paths.
No winning mark or comparison enclosure is a field of the construction. -/
def Certified (ω : Ω) : Prop :=
  (∀ a,(r.records 1 ω a false).val.val 0=(0,Sum.inl 0)) ∧
  (∀ a,(r.records 1 ω a false).val.val 1=(1,Sum.inl (nextLabel arm))) ∧
  (∀ a (t : ℝ),t∈Icc (0:ℝ) 1 → ∀ i,
    0<(mind a epsilon).reads.guards true
      (physicalRetract ((complete L).observed.path a t.toNNReal ω)) i)

theorem certified_on_rawGood :
    ∀ᵐ ω ∂μ,ω∈rawGood B epsilon → Certified he arm L ω := by
  have hp := ae_all_iff.mpr fun a : Fin 2 ↦
    A678NativeEncounter.sharp_path (complete L) a (floor_only L)
  have hn := native_innovation_bound (complete L) he.1.le (fun _ ↦ rfl)
  filter_upwards [hp,hn,r.initial,initial_marks L he.2] with ω hp hn h0 hm hg
  refine ⟨hm,?_,?_⟩
  · intro a
    obtain ⟨G,hd,hstate,hinput,_hpulse,hdriver⟩ := hp a
    have hd' : G.data=nativeData epsilon := hd.trans (mind_drift a epsilon)
    have hs : G.state 0=start (armZ arm) := by
      rw [hstate]
      simp only [Real.toNNReal_zero]
      exact h0 a
    have hξ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (c : Coord) : |G.driver t.toNNReal c|≤epsilon := by
      rw [hdriver]
      apply hn hg a t.toNNReal
      exact_mod_cast (show (t.toNNReal:ℝ)≤(1:ℝ) by rw [Real.coe_toNNReal _ ht.1];exact ht.2)
    exact next_mark_of_path he arm L ω a G hd' hstate hs hinput hξ hm
  · intro a t ht i
    obtain ⟨G,hd,hstate,hinput,_hpulse,hdriver⟩ := hp a
    have hd' : G.data=nativeData epsilon := hd.trans (mind_drift a epsilon)
    have hs : G.state 0=start (armZ arm) := by
      rw [hstate]
      simp only [Real.toNNReal_zero]
      exact h0 a
    have hξ (s : ℝ) (hs' : s∈Icc (0:ℝ) 1) (c : Coord) : |G.driver s.toNNReal c|≤epsilon := by
      rw [hdriver]
      apply hn hg a s.toNNReal
      exact_mod_cast (show (s.toNNReal:ℝ)≤(1:ℝ) by rw [Real.coe_toNNReal _ hs'.1];exact hs'.2)
    have hu (s : ℝ) (_hs' : s∈Icc (0:ℝ) 1) (j : Fin 4) : G.input s j≤13/40 := by
      rw [hinput];exact input_bound s.toNNReal ω a j
    have hh (s : ℝ) (hs' : s∈Ioo (0:ℝ) 1) : G.input s=heldInput (armZ arm) := by
      rw [hinput];exact received_held L ω hm hs' a
    rw [← hstate t]
    exact focus_qualified G he (armZ_bounds arm) hd' hs hξ hu hh ht a i

theorem certified_probability : ∃ good : Set Ω,MeasurableSet good ∧
    1-Q epsilon≤μ.real good ∧ ∀ ω∈good,Certified he arm L ω :=
  A640SharedReports.measurable_success_core (rawGood B epsilon) (Certified he arm L)
    (certified_on_rawGood he arm L) (rawGood_failure (hB:=hB) he.1)

end
end MindFormal.A630GameLearning.Source
