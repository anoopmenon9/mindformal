import MindFormal.Chapters.Ch02.MatchedSaving.ReferenceResult
import MindFormal.Run.StateAdapter
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype Λ]

/-- Nonoutputs are masked only in the calculation. Their ranking scores
are irrelevant because their native guard is strictly negative. -/
def maskedOutput (outputs : Fin N → Bool) (bar : ℝ)
    (raw : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  if outputs i then raw t i else bar - 1

/-- Restore V's unmasked ranking scores and its exact output guard. The
event is retained by a proof of the search axioms, not an outcome premise. -/
def unmaskSearch {score raw : ℝ → Fin N → ℝ} {bar H : ℝ}
    (outputs : Fin N → Bool)
    (S : NativeSearch (fun t i ↦ score t i - bar) score 0 H)
    (hm : ∀ t i, score t i = maskedOutput outputs bar raw t i) :
    NativeSearch (fun t i ↦ if outputs i then raw t i - bar else -1) raw 0 H := by
  have hg : ∀ t i, score t i - bar = if outputs i then raw t i - bar else -1 := by
    intro t i
    rw [hm]
    cases hi : outputs i <;> simp [maskedOutput, hi]
  have active : ∀ t i, 0 ≤ (if outputs i then raw t i - bar else -1) → outputs i = true := by
    intro t i h
    cases hi : outputs i
    · norm_num [hi] at h
    · rfl
  refine {
    continuous_guard := fun i ↦ ?_
    event := S.event
    attained := fun t i he ↦ ?_
    earliest := fun t i he s hs hst j ↦ ?_
    maximal := fun t i he j hj ↦ ?_
    priority := fun t i he j hj hscore ↦ ?_
    deferred := fun he t ht i ↦ ?_ }
  · simpa only [hg] using S.continuous_guard i
  · simpa only [hg] using S.attained t i he
  · simpa only [hg] using S.earliest t i he s hs hst j
  · have hi := active t i (by simpa only [hg] using (S.attained t i he).2.2)
    have hj' := active t j hj
    have h := S.maximal t i he j (by simpa only [hg] using hj)
    simpa only [hm, maskedOutput, hi, hj', ite_true] using h
  · have hi := active t i (by simpa only [hg] using (S.attained t i he).2.2)
    have hj' := active t j hj
    apply S.priority t i he j (by simpa only [hg] using hj)
    simpa only [hm, maskedOutput, hi, hj', ite_true] using hscore
  · simpa only [hg] using S.deferred he t ht i

/-- Transport only the common threshold; event transport is proved below. -/
def unmaskSearchAt {score raw : ℝ → Fin N → ℝ} {bar H : ℝ}
    (outputs : Fin N → Bool)
    (S : NativeSearch (fun t i ↦ score t i - bar) score 0 H)
    (hm : ∀ t i, score t i = maskedOutput outputs bar raw t i)
    (bar' : ℝ) (hb : bar = bar') :
    NativeSearch (fun t i ↦ if outputs i then raw t i - bar' else -1) raw 0 H :=
  hb ▸ unmaskSearch outputs S hm

theorem unmaskSearchAt_event {score raw : ℝ → Fin N → ℝ} {bar H : ℝ}
    (outputs : Fin N → Bool)
    (S : NativeSearch (fun t i ↦ score t i - bar) score 0 H)
    (hm : ∀ t i, score t i = maskedOutput outputs bar raw t i)
    (bar' : ℝ) (hb : bar = bar') :
    (unmaskSearchAt outputs S hm bar' hb).event = S.event := by
  subst bar'
  rfl

/-- Source coefficient identification for the labelled reference. M1 is
evaluated for every content at the two declared reference preparations;
the output reads retain the complete horizon/element bank. These are
calibrations, not assumptions about a native winner or probability. -/
structure PhysicalReference (F : ReferenceFamily Ω N)
    (I : EquationInstance N n T Λ J) where
  values : Ω → Fin N → Fin n → T → ℝ
  (stateL stateH : Ω → MindState (Fin N) n T Λ)
  (inputL inputH pulseL pulseH : Ω → Fin N → ℝ)
  loadL : ∀ ω, F.zL ω = assembledInputs I.drift (inputL ω) (pulseL ω) (stateL ω)
  loadH : ∀ ω, F.zH ω = assembledInputs I.drift (inputH ω) (pulseH ω) (stateH ω)
  nu_eq : ∀ ω, F.nu ω = I.activity.ν
  sigma_eq : ∀ ω, F.sigma ω = I.activity.σ
  gate_eq : ∀ ω, (F.parameters ω).g = I.activity.g
  bar_eq : ∀ ω, F.bar ω = I.reads.actionBar
  go_output : I.reads.outputs F.go = true
  stay_output : I.reads.outputs F.stay = true
  scoreL : ∀ ω t i, F.scoreL ω t i =
    maskedOutput I.reads.outputs (F.bar ω)
      (fun t i ↦ physicalReadReal I.reads.output
        (referenceActivity I.activity.ν
          (normalizedTarget I.activity.σ I.activity.g (F.zL ω) i) 0 t) (values ω i)) t i
  scoreH : ∀ ω t i, F.scoreH ω t i =
    maskedOutput I.reads.outputs (F.bar ω)
      (fun t i ↦ physicalReadReal I.reads.output
        (referenceActivity I.activity.ν
          (normalizedTarget I.activity.σ I.activity.g (F.zH ω) i) 0 t) (values ω i)) t i

namespace PhysicalReference
variable {F : ReferenceFamily Ω N} {I : EquationInstance N n T Λ J}
variable (C : PhysicalReference F I)

def rawL (ω : Ω) (t : ℝ) (i : Fin N) : ℝ :=
  physicalReadReal I.reads.output (referenceActivity I.activity.ν
    (normalizedTarget I.activity.σ I.activity.g (F.zL ω) i) 0 t) (C.values ω i)

def rawH (ω : Ω) (t : ℝ) (i : Fin N) : ℝ :=
  physicalReadReal I.reads.output (referenceActivity I.activity.ν
    (normalizedTarget I.activity.σ I.activity.g (F.zH ω) i) 0 t) (C.values ω i)

def guardL (ω : Ω) (t : ℝ) (i : Fin N) : ℝ :=
  if I.reads.outputs i then C.rawL ω t i - I.reads.actionBar else -1

def guardH (ω : Ω) (t : ℝ) (i : Fin N) : ℝ :=
  if I.reads.outputs i then C.rawH ω t i - I.reads.actionBar else -1

/-- A first V search is constructed on the eligible reference clock,
using precisely the declared output mask, read and action threshold. -/
def searchL (ω : Ω) : NativeSearch (C.guardL ω) (C.rawL ω) 0 (F.horizon ω) :=
  unmaskSearchAt I.reads.outputs (F.searchL ω) (C.scoreL ω) I.reads.actionBar (C.bar_eq ω)

def searchH (ω : Ω) : NativeSearch (C.guardH ω) (C.rawH ω) 0 (F.horizon ω) :=
  unmaskSearchAt I.reads.outputs (F.searchH ω) (C.scoreH ω) I.reads.actionBar (C.bar_eq ω)

theorem searchL_event (ω : Ω) : (C.searchL ω).event = (F.searchL ω).event :=
  unmaskSearchAt_event I.reads.outputs (F.searchL ω) (C.scoreL ω) _ (C.bar_eq ω)
theorem searchH_event (ω : Ω) : (C.searchH ω).event = (F.searchH ω).event :=
  unmaskSearchAt_event I.reads.outputs (F.searchH ω) (C.scoreH ω) _ (C.bar_eq ω)

/-- Every eligible native first search, including slot zero of any native
schedule, has the constructed event. No first-act identification is an
unproved field of the reference certificate. -/
theorem every_searchL (ω : Ω)
    (S : NativeSearch (C.guardL ω) (C.rawL ω) 0 (F.horizon ω)) :
    S.event = (F.searchL ω).event :=
  (native_event_unique S (C.searchL ω)).trans (C.searchL_event ω)

theorem every_searchH (ω : Ω)
    (S : NativeSearch (C.guardH ω) (C.rawH ω) 0 (F.horizon ω)) :
    S.event = (F.searchH ω).event :=
  (native_event_unique S (C.searchH ω)).trans (C.searchH_event ω)

/-- The whole reference result, plus coefficient identity and uniqueness
at V's actual first eligible search. The live M8--M10 transfer is separate. -/
theorem conclusion (μ : Measure Ω) [IsProbabilityMeasure μ]
    (highMeas : MeasurableSet {ω | F.ratio ω < (F.parameters ω).RH})
    (noLowAtom : μ.real {ω | F.ratio ω = (F.parameters ω).RL} = 0)
    (noHighAtom : μ.real {ω | F.ratio ω = (F.parameters ω).RH} = 0) :
    ReferenceConclusion F μ ∧
    (∀ ω, F.zL ω = assembledInputs I.drift (C.inputL ω) (C.pulseL ω) (C.stateL ω) ∧
      F.zH ω = assembledInputs I.drift (C.inputH ω) (C.pulseH ω) (C.stateH ω)) ∧
    (∀ ω, ∃ S : NativeSearch (C.guardL ω) (C.rawL ω) 0 (F.horizon ω),
      S.event = (F.searchL ω).event) ∧
    (∀ ω, ∃ S : NativeSearch (C.guardH ω) (C.rawH ω) 0 (F.horizon ω),
      S.event = (F.searchH ω).event) ∧
    (∀ ω (S : NativeSearch (C.guardL ω) (C.rawL ω) 0 (F.horizon ω)),
      S.event = (F.searchL ω).event) ∧
    (∀ ω (S : NativeSearch (C.guardH ω) (C.rawH ω) 0 (F.horizon ω)),
      S.event = (F.searchH ω).event) :=
  ⟨F.conclusion μ highMeas noLowAtom noHighAtom,
    fun ω ↦ ⟨C.loadL ω, C.loadH ω⟩,
    fun ω ↦ ⟨C.searchL ω, C.searchL_event ω⟩,
    fun ω ↦ ⟨C.searchH ω, C.searchH_event ω⟩,
    C.every_searchL, C.every_searchH⟩

end PhysicalReference
end
end MindFormal.MatchedSaving
