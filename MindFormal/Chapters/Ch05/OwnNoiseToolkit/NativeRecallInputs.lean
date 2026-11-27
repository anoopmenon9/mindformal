import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeLearningBounds
import MindFormal.Chapters.Ch05.OwnNoiseToolkit.ConfidenceBounds
import MindFormal.Run.RestartedActivity
set_option linter.style.header false

namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory Set OwnNoiseToolkit MatchedSaving
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}
  {i : Fin N} {m : Fin n} {a : T}

/-- Full transformed-input tests on arbitrary physical states in the
closed box and the computed learned-value interval. Every signed relation,
value component, residue, native mode and pool member remains in `assembledInputs`.
There is no event-activity advantage or reported category in this certificate. -/
structure RecallInputs (L : LearnedHistory B i m a) where
  lo : Ω → Fin N → ℝ
  hi : Ω → Fin N → ℝ
  lo_nonneg : ∀ ω j, 0 ≤ lo ω j
  coefficients : ∀ ω ∈ B.stream, ∀ t ∈ Icc (L.start ω) H,
    ∀ s : PhysicalState N n T Λ, InIntegratedBox B.X B.Xr B.W B.V s.val →
    L.lower ω t ≤ mindValue s.val i m a → mindValue s.val i m a ≤ L.upper ω t →
    ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ B.inputs → (∀ j, q j ∈ ({0,1} : Set ℝ)) →
    ∀ j, lo ω j ≤ assembledInputs E.mind.drift u q s.val j ∧
      assembledInputs E.mind.drift u q s.val j ≤ hi ω j

namespace RecallInputs
variable {L : LearnedHistory B i m a} (C : RecallInputs L)

def targetLo (ω : Ω) (j : Fin N) : ℝ :=
  mixedTarget E.mind.activity.σ E.mind.activity.g (C.lo ω) (C.hi ω) j
def targetHi (ω : Ω) (j : Fin N) : ℝ :=
  mixedTarget E.mind.activity.σ E.mind.activity.g (C.hi ω) (C.lo ω) j
def activityLo (ω : Ω) (t : ℝ) (j : Fin N) : ℝ :=
  max (referenceActivity E.mind.activity.ν (C.targetLo ω j) 0 (t - L.start ω) - 4 * B.bx) 0
def activityHi (ω : Ω) (t : ℝ) (j : Fin N) : ℝ :=
  referenceActivity E.mind.activity.ν (C.targetHi ω j) B.X (t - L.start ω) + 4 * B.bx

theorem transformed_bounds (hresponse : ∀ z, E.mind.response z = z) {ω : Ω}
    (hgood : E.own.data.toPhysicalNoiseData.Good ω) (hω : ω ∈ B.stream)
    (hb : BoxPath B ω) (hn : NoisePath B ω) {t : ℝ} (ht : t ∈ Icc (L.start ω) H) :
    ∀ j, C.lo ω j ≤ assembledInputs E.mind.drift
      ((E.supportHistory ω).input t) ((E.supportHistory ω).pulse t)
      ((E.supportHistory ω).state t) j ∧
    assembledInputs E.mind.drift ((E.supportHistory ω).input t)
      ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t) j ≤ C.hi ω j := by
  have hv := L.value_bounds hresponse hgood hω hb hn ht
  have ht0 := (L.start_nonneg ω).trans ht.1
  exact C.coefficients ω hω t ht ((E.supportHistory ω).realPath t)
    (hb t ⟨ht0,ht.2⟩) hv.1 hv.2 _ _ ((E.supportHistory ω).input_nonneg t)
    (B.input_mem hgood hω ⟨ht0,ht.2⟩) ((E.supportHistory ω).pulse_mem t)

/-- F1.9's complete normalized targets are computed, rather than supplied. -/
theorem target_bounds (hresponse : ∀ z, E.mind.response z = z) {ω : Ω}
    (hgood : E.own.data.toPhysicalNoiseData.Good ω) (hω : ω ∈ B.stream)
    (hb : BoxPath B ω) (hn : NoisePath B ω) {t : ℝ} (ht : t ∈ Icc (L.start ω) H)
    (j : Fin N) : C.targetLo ω j ≤ (E.supportHistory ω).target j t ∧
      (E.supportHistory ω).target j t ≤ C.targetHi ω j :=
  full_pool_bounds E.mind.activity.σ_pos (C.lo ω) _ (C.hi ω) (C.lo_nonneg ω)
    (C.transformed_bounds hresponse hgood hω hb hn ht) j

/-- Reflected I after the retention phase. The entering box supplies
0 and X, so no acquired activity advantage is presupposed. The four-noise
bill retains both phase endpoints and reflection at zero. -/
theorem activity_bounds (hresponse : ∀ z, E.mind.response z = z) {ω : Ω}
    (hgood : E.own.data.toPhysicalNoiseData.Good ω) (hω : ω ∈ B.stream)
    (hb : BoxPath B ω) (hn : NoisePath B ω) {t : ℝ} (ht : t ∈ Icc (L.start ω) H)
    (j : Fin N) : C.activityLo ω t j ≤ mindActivity ((E.supportHistory ω).state t) j ∧
      mindActivity ((E.supportHistory ω).state t) j ≤ C.activityHi ω t j := by
  let G := E.supportHistory ω
  have hstart : L.start ω ∈ Icc (0 : ℝ) H := ⟨L.start_nonneg ω,L.within ω hω⟩
  have hT := C.target_bounds hresponse hgood hω hb hn
    (show L.start ω ∈ Icc (L.start ω) H from ⟨le_rfl,L.within ω hω⟩) j
  have ha := G.activity_from_bounds j (L.start_nonneg ω) ht.1
    (le_max_right _ _) (le_max_right _ _) (hT.1.trans hT.2)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) B.bx_nonneg)
    (fun r hr ↦ C.target_bounds hresponse hgood hω hb hn ⟨hr.1.le,hr.2.trans ht.2⟩ j)
    (fun r hr ↦ (abs_sub _ _).trans (by
      have h1 := hn r ⟨(L.start_nonneg ω).trans hr.1,hr.2.trans ht.2⟩ (.inr (.inl j))
      have h2 := hn (L.start ω) hstart (.inr (.inl j))
      linarith [B.allowance_x j]))
  have hx0 := (G.realPath (L.start ω)).property.1 j
  change referenceActivity E.mind.activity.ν (C.targetLo ω j)
      (mindActivity ((E.supportHistory ω).state (L.start ω)) j) (t - L.start ω) - 2 * (2 * B.bx) ≤
      mindActivity ((E.supportHistory ω).state t) j ∧
    mindActivity ((E.supportHistory ω).state t) j ≤
      referenceActivity E.mind.activity.ν (C.targetHi ω j)
        (mindActivity ((E.supportHistory ω).state (L.start ω)) j)
          (t - L.start ω) + 2 * (2 * B.bx) at ha
  change 0 ≤ mindActivity ((E.supportHistory ω).state (L.start ω)) j at hx0
  have hxX := ((hb (L.start ω) hstart).1 j).2
  have hl := referenceActivity_start_mono (ν := E.mind.activity.ν)
    (c := C.targetLo ω j) (t := t - L.start ω) hx0
  have hu := referenceActivity_start_mono (ν := E.mind.activity.ν)
    (c := C.targetHi ω j) (t := t - L.start ω) hxX
  constructor
  · apply max_le
    · linarith [ha.1]
    · exact (G.realPath t).property.1 j
  · unfold activityHi
    linarith [ha.2]

/-- A simultaneous physical-state enclosure for primitive IV/V tests.
Before the query it is the closed whole-state box; afterwards it also
contains the derived learned-value and complete-pool activity intervals. -/
def Enclosed (ω : Ω) (t : ℝ) (s : PhysicalState N n T Λ) : Prop :=
  InIntegratedBox B.X B.Xr B.W B.V s.val ∧
    (L.start ω ≤ t → (L.lower ω t ≤ mindValue s.val i m a ∧
      mindValue s.val i m a ≤ L.upper ω t) ∧
      ∀ j, C.activityLo ω t j ≤ mindActivity s.val j ∧ mindActivity s.val j ≤ C.activityHi ω t j)

theorem enclosed (hresponse : ∀ z, E.mind.response z = z) {ω : Ω}
    (hgood : E.own.data.toPhysicalNoiseData.Good ω) (hω : ω ∈ B.stream)
    (hb : BoxPath B ω) (hn : NoisePath B ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    C.Enclosed ω t ((E.supportHistory ω).realPath t) := by
  refine ⟨hb t ht,fun hr ↦ ?_⟩
  exact ⟨L.value_bounds hresponse hgood hω hb hn ⟨hr,ht.2⟩,
    C.activity_bounds hresponse hgood hω hb hn ⟨hr,ht.2⟩⟩

end RecallInputs
end
end MindFormal.ValueRetention
