import MindFormal.Example.Coholding.CH1.FiniteTransfer
import MindFormal.Run.ReferenceConvolution
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! CH1.12 retains the instantaneous input/focus error of BOTH arms.
An integrated input budget alone is not used as a target error bound. -/
namespace MindFormal.CoholdingCH1.Transfer
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : Bool → StateExperiment Ω N n T Λ J} {H : ℝ≥0}

def targetAt (_B : FullComparison E H) (b : Bool) (ω : Ω) (t : ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) : ℝ :=
  normalizedTarget (E b).mind.drift.activity.σ (E b).mind.drift.activity.g
    (assembledInputs (E b).mind.drift ((E b).supportHistory ω |>.input t)
      ((E b).supportHistory ω |>.pulse t) s) i

def targetModeError (B : FullComparison E H) (b : Bool) (ω : Ω)
    (t : HorizonTime (H : ℝ)) (i : Fin N) : ℝ :=
  |targetAt B b ω t ((B.reference b ω).path t) i-(B.reference b ω).target i t|

def actualGap (_B : FullComparison E H) (i : Fin N) (ω : Ω) (t : ℝ) : ℝ :=
  ((E true).supportHistory ω).target i t-((E false).supportHistory ω).target i t

def referenceGap (B : FullComparison E H) (i : Fin N) (ω : Ω) (t : ℝ) : ℝ :=
  (B.reference true ω).target i t-(B.reference false ω).target i t

/-- A singleton read set gives a pointwise statement; the whole horizon
gives the uniform statement. The two instantaneous mode discrepancies are
summed, as required by CH1.12. These are coefficient conditions on the tube. -/
structure ReadControl (B : FullComparison E H) (i : Fin N) where
  reads : Set (HorizonTime (H : ℝ))
  (L mode : ℝ)
  L_nonneg : 0 ≤ L
  mode_nonneg : 0 ≤ mode
  state_lip : ∀ b ω, ω ∈ B.stream → ∀ t, t ∈ reads →
    ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
    ‖s-(B.reference b ω).path t‖ ≤ B.clearance →
    |targetAt B b ω t s i-targetAt B b ω t ((B.reference b ω).path t) i| ≤
      L*‖s-(B.reference b ω).path t‖
  mode_bound : ∀ ω, ω ∈ B.stream → ∀ t, t ∈ reads →
    targetModeError B false ω t i+targetModeError B true ω t i ≤ mode

namespace ReadControl
variable {B : FullComparison E H} {i : Fin N}

def error (C : ReadControl B i) : ℝ := 2*C.L*B.stateError+C.mode

def armError (C : ReadControl B i) (b : Bool) (ω : Ω)
    (t : HorizonTime (H : ℝ)) : ℝ := C.L*B.stateError+targetModeError B b ω t i

theorem error_nonneg (C : ReadControl B i) : 0 ≤ C.error := by
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) C.L_nonneg)
    B.stateError_nonneg) C.mode_nonneg

/-- Each full native target differs from the exact reference target by
its state bill and its own instantaneous mode discrepancy. -/
theorem arm_error (C : ReadControl B i) {ω : Ω} (hstream : ω ∈ B.stream)
    (hout : B.Outcome ω) (b : Bool) (t : HorizonTime (H : ℝ)) (ht : t ∈ C.reads) :
    |((E b).supportHistory ω).target i t-(B.reference b ω).target i t| ≤
      C.armError b ω t := by
  have hp : PhysicalMindState (((E b).supportHistory ω).state t) :=
    (((E b).supportHistory ω).realPath t).property
  have hl := C.state_lip b ω hstream t ht _ hp ((hout b).2.1 t).2.le
  have he := mul_le_mul_of_nonneg_left ((hout b).2.1 t).1 C.L_nonneg
  have ha := abs_sub_le
    (targetAt B b ω t (((E b).supportHistory ω).state t) i)
    (targetAt B b ω t ((B.reference b ω).path t) i)
    ((B.reference b ω).target i t)
  change |targetAt B b ω t (((E b).supportHistory ω).state t) i-
    (B.reference b ω).target i t| ≤ _
  exact ha.trans (add_le_add (hl.trans he) le_rfl)

/-- Literal CH1.12: the two complete target errors give 2 L_T epsilon_s
plus the SUM of the two instantaneous input/focus errors. -/
theorem gap_error (C : ReadControl B i) {ω : Ω} (hstream : ω ∈ B.stream)
    (hout : B.Outcome ω) (t : HorizonTime (H : ℝ)) (ht : t ∈ C.reads) :
    |actualGap B i ω t-referenceGap B i ω t| ≤ C.error := by
  have ha := C.arm_error hstream hout true t ht
  have hb := C.arm_error hstream hout false t ht
  have hm := C.mode_bound ω hstream t ht
  calc
    _ = |(((E true).supportHistory ω).target i t-(B.reference true ω).target i t)+
        -(((E false).supportHistory ω).target i t-(B.reference false ω).target i t)| := by
      congr 1
      unfold actualGap referenceGap
      ring
    _ ≤ |((E true).supportHistory ω).target i t-(B.reference true ω).target i t|+
        |-(((E false).supportHistory ω).target i t-(B.reference false ω).target i t)| := abs_add_le _ _
    _ ≤ C.error := by
      rw [abs_neg]
      unfold armError at ha hb
      unfold error
      linarith

def Signs (C : ReadControl B i) (ω : Ω) : Prop :=
  ∀ t : HorizonTime (H : ℝ), t ∈ C.reads →
    |actualGap B i ω t-referenceGap B i ω t| ≤ C.error ∧
    (C.error < referenceGap B i ω t → 0 < actualGap B i ω t) ∧
    (referenceGap B i ω t < -C.error → actualGap B i ω t < 0)

theorem signs (C : ReadControl B i) {ω : Ω} (hstream : ω ∈ B.stream)
    (hout : B.Outcome ω) : C.Signs ω := by
  intro t ht
  have he := C.gap_error hstream hout t ht
  exact ⟨he,fun h ↦ by linarith [(abs_le.mp he).1],
    fun h ↦ by linarith [(abs_le.mp he).2]⟩

/-- The sign event is constructed from the original own-noise bound. -/
theorem sign_event (C : ReadControl B i) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.probabilityError ≤ (E false).ground.μ.real good ∧
      ∀ ω ∈ good, B.Outcome ω ∧ C.Signs ω := by
  obtain ⟨good,hm,hs,hp,hg⟩ := B.finite_event
  exact ⟨good,hm,hs,hp,fun ω hω ↦ ⟨hg ω hω,C.signs (hs hω) (hg ω hω)⟩⟩

/-- Random received-stream references obey both probability inequalities,
clipped to [0,1]. No exact probability or mean is asserted in the thin band.
The inclusions also hold for outer probabilities if a queried set is not measurable. -/
theorem sign_probability (C : ReadControl B i) (t : HorizonTime (H : ℝ))
    (ht : t ∈ C.reads) :
    max 0 ((E false).ground.μ.real {ω | C.error < referenceGap B i ω t}-B.probabilityError) ≤
      (E false).ground.μ.real {ω | 0 < actualGap B i ω t} ∧
    (E false).ground.μ.real {ω | 0 < actualGap B i ω t} ≤
      min 1 ((E false).ground.μ.real {ω | -C.error < referenceGap B i ω t}+B.probabilityError) := by
  let μ := (E false).ground.μ
  have : IsProbabilityMeasure μ := (E false).ground.probability
  obtain ⟨good,hm,_hs,hp,hg⟩ := C.sign_event
  have hc : μ.real goodᶜ ≤ B.probabilityError := by
    have hsum := probReal_add_probReal_compl (μ := μ) hm
    change 1-B.probabilityError ≤ μ.real good at hp
    linarith
  have hlow : {ω | C.error < referenceGap B i ω t} ⊆
      {ω | 0 < actualGap B i ω t} ∪ goodᶜ := by
    intro ω hω
    by_cases hw : ω ∈ good
    · exact Or.inl (((hg ω hw).2 t ht).2.1 hω)
    · exact Or.inr hw
  have hupp : {ω | 0 < actualGap B i ω t} ⊆
      {ω | -C.error < referenceGap B i ω t} ∪ goodᶜ := by
    intro ω hω
    by_cases hw : ω ∈ good
    · have he := ((hg ω hw).2 t ht).1
      exact Or.inl (by
        change 0 < actualGap B i ω t at hω
        change -C.error < referenceGap B i ω t
        linarith [(abs_le.mp he).2])
    · exact Or.inr hw
  have hl := (measureReal_mono (μ := μ) hlow).trans (measureReal_union_le _ _)
  have hu := (measureReal_mono (μ := μ) hupp).trans (measureReal_union_le _ _)
  exact ⟨max_le measureReal_nonneg (by linarith),
    le_min measureReal_le_one (by linarith)⟩

end ReadControl
end
end MindFormal.CoholdingCH1.Transfer
