import MindFormal.Example.TaskPreparations.Returns
import MindFormal.Example.TaskPreparations.References
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Received stream draws are F0 data on the original Brownian ground.
Every later act supplies the printed strict-past return, including on uncertain
checking and signal/blank trials. No realized winner or path is supplied. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def checkingCode (i : Fin 8) : ℝ := if i = 4 then 2 else 3/2
def learnerCode (i : Fin 5) : ℝ := if i = 1 then 2 else 3/2
def designCode (i : Fin 10) : ℝ := if i = 4 then 4/3 else if i = 5 then 5/3 else 2
def detectionCode (i : Fin 6) : ℝ := if i = 2 then 2 else 3/2

theorem checking_code (i : Fin 8) : 1 ≤ checkingCode i ∧ checkingCode i ≤ 2 := by
  unfold checkingCode
  split_ifs <;> norm_num
theorem learner_code (i : Fin 5) : 1 ≤ learnerCode i ∧ learnerCode i ≤ 2 := by
  unfold learnerCode
  split_ifs <;> norm_num
theorem design_code (i : Fin 10) : 1 ≤ designCode i ∧ designCode i ≤ 2 := by
  unfold designCode
  split_ifs <;> norm_num
theorem detection_code (i : Fin 6) : 1 ≤ detectionCode i ∧ detectionCode i ≤ 2 := by
  unfold detectionCode
  split_ifs <;> norm_num

def checkingReceived (χ : ℝ) : Fin 8 → ℝ := ![11,100*χ+1,1,3,7,67-100*χ,tiny,tiny/2]
def designReceived (f g : ℝ) : Fin 10 → ℝ :=
  ![11,100*f+1,100*g+1,1,3,4,7,62-100*(f+g),tiny,tiny/2]
def learnerReceived : Fin 5 → ℝ := ![31,16,43,tiny,tiny/10]

theorem checking_received_nonnegative {χ : ℝ} (hχ : χ ∈ Icc (0 : ℝ) (1 / 7)) :
    0 ≤ checkingReceived χ := by
  intro i
  fin_cases i <;> norm_num [checkingReceived] <;> linarith [hχ.1,hχ.2,tiny_pos]

theorem design_received_nonnegative {f g : ℝ}
    (hf : f ∈ Icc (0 : ℝ) (1 / 10)) (hg : g ∈ Icc (0 : ℝ) (1 / 10)) :
    0 ≤ designReceived f g := by
  intro i
  fin_cases i <;> norm_num [designReceived] <;> linarith [hf.1,hf.2,hg.1,hg.2,tiny_pos]

theorem learner_received_nonnegative : 0 ≤ learnerReceived := by
  intro i
  fin_cases i <;> norm_num [learnerReceived] <;> linarith [tiny_pos]

theorem detection_received_nonnegative {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) (11 / 100)) :
    0 ≤ detectionInput μ := by
  intro i
  fin_cases i <;> norm_num [detectionInput] <;> linarith [hμ.1,hμ.2,tiny_pos]

/-- Constant-in-time random baseline plus the same finite causal return.
F0 measurability is the primitive received-draw timing, not a path enclosure. -/
def drawnWorld {core : ℕ} (I : EquationInstance (core + 2) 2 Unit Unit (Coord (core + 2)))
    (hsensed : I.sensed = Finset.univ)
    {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω (Coord (core + 2)))
    (U : Ω → Fin (core + 2) → ℝ) (hU : ∀ ω, 0 ≤ U ω)
    (hF0 : Measurable[G.filtration 0] U) (duration : ℝ)
    (code : Fin (core + 2) → ℝ) (hc : ∀ j, 1 ≤ code j ∧ code j ≤ 2) :
    ConstructedWorld I G := by
  let Z := world I hsensed G 0 (by simp) duration code hc
  have hm : Measurable U := hF0.mono (G.filtration.le 0) le_rfl
  refine {
    world := fun t h ω ↦ U ω + Z.world t h ω
    causal := {
      joint := ?_
      history_progressive := ?_
      common_bound := ?_ }
    nonnegative := fun ω h hh t ht ↦ add_nonneg (hU ω) (Z.nonnegative ω h hh t ht)
    off_sensed := fun _ _ _ _ _ i hi ↦
      False.elim (hi (by rw [hsensed]; exact Finset.mem_univ i)) }
  · exact (hm.comp measurable_snd).add Z.causal.joint
  · intro R
    have hUR : Measurable[G.filtration R] U :=
      hF0.mono (G.filtration.mono (show (0:ℝ≥0) ≤ R from zero_le)) le_rfl
    exact (hUR.comp measurable_snd).add (Z.causal.history_progressive R)
  · apply Filter.Eventually.of_forall
    intro ω h hh R hR
    refine ⟨‖U ω‖ + 2*tiny^2, by positivity, ?_⟩
    intro t ht
    change ‖U ω + returned core 0 duration code t (actionPast t h)‖ ≤ _
    have hb := returned_bound core 0 (by simp) duration code hc t (actionPast t h)
    simpa only [norm_zero, zero_add] using (norm_add_le _ _).trans (add_le_add le_rfl hb)

end
end MindFormal.TaskPreparations
