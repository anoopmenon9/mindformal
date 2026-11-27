import MindFormal.Chapters.Ch11.ReachablePassage.Prefix
import MindFormal.Chapters.Ch10.CompletedResponse
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! GI1.6 and VN1.6: separate received-input and focus budgets imply the
full evolving comparison certificate. The reference may depend on preparation;
every coefficient test ranges over attained pairs and the whole state bank. -/
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Source integral envelopes are priced separately. Both input and focus
can change after acts; their actual differences are not assumed to vanish. -/
theorem input_focus_budget {H : ℝ≥0} (u q : ℝ → ℝ) {Lu Jq Eu Eq : ℝ}
    (hu : IntervalIntegrable u volume 0 H) (hq : IntervalIntegrable q volume 0 H)
    (hLu : 0 ≤ Lu) (hJq : 0 ≤ Jq)
    (hu0 : ∀ t ∈ Icc (0 : ℝ) H, 0 ≤ u t)
    (hq0 : ∀ t ∈ Icc (0 : ℝ) H, 0 ≤ q t)
    (hEu : (∫ t in (0 : ℝ)..H, u t) ≤ Eu)
    (hEq : (∫ t in (0 : ℝ)..H, q t) ≤ Eq) :
    IntervalIntegrable (fun t ↦ Lu*u t+Jq*q t) volume 0 H ∧
    ∀ t : HorizonTime (H : ℝ),
      (∫ s in (0 : ℝ)..(t : ℝ), Lu*u s+Jq*q s) ≤ Lu*Eu+Jq*Eq := by
  refine ⟨(hu.const_mul Lu).add (hq.const_mul Jq),?_⟩
  intro t
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc (0 : ℝ) H := by
    rw [uIcc_of_le t.property.1,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl t.property.2
  have hut := hu.mono_set hsub
  have hqt := hq.mono_set hsub
  rw [intervalIntegral.integral_add (hut.const_mul Lu) (hqt.const_mul Jq),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hu' : (∫ s in (0 : ℝ)..(t : ℝ),u s) ≤ Eu := by
    apply le_trans _ hEu
    exact intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun s hs ↦ hu0 s ⟨hs.1.le,hs.2⟩)) hu
  have hq' : (∫ s in (0 : ℝ)..(t : ℝ),q s) ≤ Eq := by
    apply le_trans _ hEq
    exact intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun s hs ↦ hq0 s ⟨hs.1.le,hs.2⟩)) hq
  exact add_le_add (mul_le_mul_of_nonneg_left hu' hLu)
    (mul_le_mul_of_nonneg_left hq' hJq)

/-- GI1.6/VN1.6, at the source's complete finite-comparison scope. P: original
experiment, preparation-indexed verified references, arbitrary full-state boxes,
attainable modes, scalar noise budgets and comparison coefficients. E: the
source's primitive start/stream/coefficient/input/focus/clearance tests below.
This derives the actual full-state enclosure and its one probability bill.
No actual state enclosure, winner, common returned input or mean path is assumed. -/
theorem moving_event (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (hH : H ≤ E.horizon) (R : Ω → LearningReference E.mind.drift H)
    (B : Ω → Set (MindState (Fin N) n T Λ))
    (modes : Ω → ℝ → Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (inputError focusError : Ω → ℝ → ℝ)
    (failure e0 L Lu Jq Eu Eq clearance : ℝ)
    (ha : ∀ c, 0 < allowance c) (hm : MeasurableSet stream)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (hstart : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ e0)
    (he0 : 0 ≤ e0) (hL : 0 ≤ L) (hLu : 0 ≤ Lu) (hJq : 0 ≤ Jq)
    (hEu : 0 ≤ Eu) (hEq : 0 ≤ Eq)
    (hroom : 2*(e0+‖allowance‖+Lu*Eu+Jq*Eq)*Real.exp (2*L*H) < clearance)
    (hbox : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), ∀ s,
      PhysicalMindState s → ‖s-(R ω).path t‖ ≤ clearance → s ∈ B ω)
    (attained : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H,
      ((E.supportHistory ω).input t,(E.supportHistory ω).pulse t) ∈ modes ω t)
    (lip : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s ∈ B ω, PhysicalMindState s → ∀ z ∈ B ω, PhysicalMindState z →
      ‖assembledDrift E.mind.drift uq.1 uq.2 s-
        assembledDrift E.mind.drift uq.1 uq.2 z‖ ≤ L*‖s-z‖)
    (input_integrable : ∀ ω ∈ stream, IntervalIntegrable (inputError ω) volume 0 H)
    (focus_integrable : ∀ ω ∈ stream, IntervalIntegrable (focusError ω) volume 0 H)
    (input_nonneg : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, 0 ≤ inputError ω t)
    (focus_nonneg : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, 0 ≤ focusError ω t)
    (input_budget : ∀ ω ∈ stream, (∫ t in (0 : ℝ)..H,inputError ω t) ≤ Eu)
    (focus_budget : ∀ ω ∈ stream, (∫ t in (0 : ℝ)..H,focusError ω t) ≤ Eq)
    (coefficients : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s ∈ B ω, PhysicalMindState s →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s-
        assembledDrift E.mind.drift ((R ω).input t) ((R ω).mode t) s‖ ≤
          Lu*inputError ω t+Jq*focusError ω t)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s ∈ B ω, PhysicalMindState s → ∀ c,
      ∑ j, (E.mind.amplitude (s,uq.1,uq.2) c j)^2 ≤ loading c^2) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t : HorizonTime (H : ℝ),
          ‖(E.supportHistory ω).state t-(R ω).path t‖ ≤
            2*(e0+‖allowance‖+Lu*Eu+Jq*Eq)*Real.exp (2*L*H) ∧
          ‖(E.supportHistory ω).state t-(R ω).path t‖ < clearance ∧
          (E.supportHistory ω).state t ∈ B ω) ∧
        ∀ t : ℝ≥0, t ≤ H → ∀ c, |(E.supportHistory ω).driver t c| < allowance c := by
  have hp ω hω := input_focus_budget (inputError ω) (focusError ω)
    (input_integrable ω hω) (focus_integrable ω hω) hLu hJq
    (input_nonneg ω hω) (focus_nonneg ω hω) (input_budget ω hω) (focus_budget ω hω)
  have herr : e0+‖allowance‖+(Lu*Eu+Jq*Eq) = e0+‖allowance‖+Lu*Eu+Jq*Eq := by ring
  have hdisc : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) ((R ω).path t)-
        assembledDrift E.mind.drift ((R ω).input t) ((R ω).mode t) ((R ω).path t)‖ ≤
          Lu*inputError ω t+Jq*focusError ω t := by
    intro ω hω t
    apply coefficients ω hω t _ _ ((R ω).physical t)
    apply hbox ω hω t _ ((R ω).physical t)
    simpa using (show 0 ≤ 2*(e0+‖allowance‖+Lu*Eu+Jq*Eq)*Real.exp (2*L*H) by
      positivity).trans hroom.le
  have h := E.reachable_reference_event H hH R B modes stream allowance loading
    (fun ω t ↦ Lu*inputError ω t+Jq*focusError ω t)
    ha hm hmass hstart he0 hL (add_nonneg (mul_nonneg hLu hEu) (mul_nonneg hJq hEq))
    (by simpa only [herr] using hroom) hbox attained lip
    (fun ω hω ↦ (hp ω hω).1) (fun ω hω ↦ (hp ω hω).2) hdisc amplitude
  simpa only [herr] using h

end
end MindFormal.Logic.Reasoning
