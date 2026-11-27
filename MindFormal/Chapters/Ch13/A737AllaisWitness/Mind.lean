import MindFormal.Chapters.Ch13.A737AllaisWitness.Inputs
import MindFormal.Example.A617Choice.Native
import MindFormal.Run.A617Choice.ReturnWorld
import MindFormal.Run.A630TwoRaces.Prepared

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The prepared original mind and its questionnaire world. The mind is the
admitted description-family instance on sixteen contents with rates, gain and
learning `ε`, positive original noise `ς` on every innovation, two value kinds
with unequal rates, linear delivery on the two ports, saturating presence,
both native clocks (attention refractory `1/10`, action refractory `5`) and an
action read of activity. The world presents the calendar, keeps `ε` on both
ports and adds a strictly causal pulse `ε` for `5/2` after every act. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A617Choice
open scoped NNReal

variable {c : Cal}

/-- The two primary ports. -/
def ports : Finset (Fin 16) := {0, 1}

/-- The instance's primitive coefficients. -/
def params (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) : PageFamily.Parameters 16 where
  activity := ⟨1, 1 / 2, c.g, one_pos, by norm_num, by linarith [F.g_low],
    by linarith [F.g_high]⟩
  a := ε
  m := ε
  s := ς
  rate := 1
  β := 1 / 2
  awareness := 0
  attention := 0
  action := 1 / 20
  pause := fun b ↦ if b then 1 / 10 else 5
  outputs := fun i ↦ decide (12 ≤ i.val)
  saturated := false
  κ := DescriptionFamily.primaryMap 16 (by norm_num)
  a_pos := he
  m_pos := he
  s_pos := hs
  rate_pos := one_pos
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := le_rfl
  attention_nonneg := le_rfl
  action_nonneg := by norm_num
  pause_pos := fun b ↦ by cases b <;> norm_num
  κ_nonnegative := fun _ hu b ↦ hu _

/-- The prepared mind. -/
abbrev mindOf (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) :=
  DescriptionFamily.mind (params F he hs) false true

/-- The money bank of each code: the common read of its amount on the
appetitive kind; zero for zero gain and for every other content. -/
def vbank (c : Cal) (i : Fin 16) (b : Fin 2) : ℝ :=
  if b = 0 then (if i = 4 ∨ i = 6 ∨ i = 8 then c.Gs else if i = 5 ∨ i = 10 then c.Gh else 0)
  else 0

/-- The prepared entering state: the prepared links, the code banks, the task
cue at `χ`, every other activity and every trace at zero. -/
def startState (c : Cal) : MindState (Fin 16) 2 Unit Unit := fun co ↦
  match co with
  | .inl ij => Wbar c ij.1 ij.2
  | .inr (.inl i) => startAct c i
  | .inr (.inr (.inl ibt)) => vbank c ibt.1 ibt.2.1
  | .inr (.inr (.inr _)) => 0

theorem startState_physical (F : Facts c) : PhysicalMindState (startState c) := by
  have hχ := chi_pos F
  refine ⟨fun i ↦ ?_, fun i l ↦ ?_⟩
  · change 0 ≤ startAct c i
    simp only [startAct]; split_ifs <;> linarith
  · change (0 : ℝ) ≤ 0; exact le_rfl

/-- The questionnaire's received input: the calendar, `ε` on both ports, and
`ε` on both ports for `5/2` after every act. -/
def emitInput (c : Cal) (ε : ℝ) (t : ℝ) (h : FiniteActionHistory (Fin 16)) (i : Fin 16) : ℝ :=
  ubar c t i + (if i ∈ ports then ε else 0) + pulseReturn ports ε 5 t h i

theorem ubar_measurable (F : Facts c) (i : Fin 16) : Measurable fun t ↦ ubar c t i := by
  apply piece_measurable
  intro k
  have hx : Measurable (xbar c 2) := (xbar_continuous F 2).measurable
  have hs := phaseSupport_measurable c k i
  unfold phaseInput
  split_ifs
  · exact measurable_const.add (measurable_const.mul hx)
  · exact measurable_const
  · exact measurable_const.add (measurable_const.mul hx)
  · exact measurable_const
  · exact hs

theorem ubar_bounds (F : Facts c) {t : ℝ} (ht : 0 ≤ t) (i : Fin 16) :
    0 ≤ ubar c t i ∧ ubar c t i ≤ 5 := by
  have hx0 := task_nonneg F ht
  have hx1 : xbar c 2 t ≤ 1 := by
    have h := expConv_upper (x₀ := startAct c 2) (a := 0) (M := 1) le_rfl ht
      (Tbar_integrable F 2 0 t) fun w _ ↦ Tbar_le F w 2
    change xbar c 2 t ≤ _ at h
    rw [expConv_zero] at h
    have hs : startAct c 2 = c.χ := by simp [startAct]
    rw [hs] at h
    have hχ1 : c.χ ≤ 1 := by simp only [Cal.χ]; linarith [F.g_low]
    nlinarith [Real.exp_pos (-(t - 0)), Real.exp_le_one_iff.mpr (show -(t - 0) ≤ 0 by linarith)]
  rw [ubar_eq]
  generalize phaseOf t = k
  unfold phaseInput
  split_ifs with h1 h2 h3 h4
  · constructor <;> linarith
  · norm_num
  · constructor <;> linarith
  · norm_num
  · have hi : i.val < 12 := by
      revert h1 h3; fin_cases i <;> simp
    fin_cases k <;> fin_cases i <;> simp_all [phaseSupport] <;> norm_num

end
end MindFormal.A737AllaisWitness
