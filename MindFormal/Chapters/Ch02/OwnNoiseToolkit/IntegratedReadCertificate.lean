import MindFormal.Chapters.Ch02.MatchedSaving.ReadMargins
import MindFormal.Chapters.Ch02.OwnNoiseToolkit.IntegratedComparison
import MindFormal.Run.SupportRecords
import MindFormal.Chapters.Ch02.OwnNoiseToolkit.ReferenceTube
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}

/-- Primitive M8 response read tests and reference/error-tube rival tests.
The only response headrooms are G and N; every other output is excluded by
the printed reference clearance and its local activity/full-bank moduli.
The complete reference bank and the actual entering errors are retained.
The event uses original state-stopped integrated brackets; no pointwise loading cap is assumed. -/
structure IntegratedReadCertificate (C : IntegratedPreparationComparison B) where
  (go stay : Fin N)
  distinct : go ≠ stay
  output : ∀ i, i = go ∨ i = stay → E.mind.reads.outputs i = true
  (head error slope valueLip : Ω → Fin N → ℝ)
  slope_pos : ∀ ω ∈ B.stream, ∀ i, i = go ∨ i = stay → 0 < slope ω i
  lip_nonneg : ∀ ω ∈ B.stream, ∀ i, i = go ∨ i = stay → 0 ≤ valueLip ω i
  budget : ∀ ω ∈ B.stream, ∀ i, i = go ∨ i = stay →
    C.Ex + valueLip ω i * C.Ev / slope ω i < error ω i
  error_lt : ∀ ω ∈ B.stream, ∀ i, i = go ∨ i = stay → error ω i < head ω i
  readLip : ∀ ω ∈ B.stream, ∀ s : PhysicalState N n T Λ,
    InIntegratedBox B.X B.Xr B.W B.V s.val →
    ∀ i, i = go ∨ i = stay →
    |E.mind.reads.output (physicalReadState i s) -
      physicalReadReal E.mind.reads.output (mindActivity s.val i) (C.value ω i)| ≤
      valueLip ω i * ‖mindValue s.val i - C.value ω i‖
  lowerMargin : ∀ ω ∈ B.stream, ∀ i, i = go ∨ i = stay →
    physicalReadReal E.mind.reads.output (head ω i - error ω i + C.Ex) (C.value ω i) ≤
      E.mind.reads.actionBar - slope ω i * (error ω i - C.Ex)
  upperMargin : ∀ ω ∈ B.stream, ∀ i, i = go ∨ i = stay →
    E.mind.reads.actionBar + slope ω i * (error ω i - C.Ex) ≤
      physicalReadReal E.mind.reads.output (head ω i + error ω i - C.Ex) (C.value ω i)
  rivals : IntegratedRivalCertificate C go stay

namespace IntegratedReadCertificate
variable {C : IntegratedPreparationComparison B} (R : IntegratedReadCertificate C)

def guard (ω : Ω) (t : ℝ) (i : Fin N) : ℝ :=
  (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) i

def score (ω : Ω) (t : ℝ) (i : Fin N) : ℝ :=
  (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i

/-- Read inequalities on a fixed original physical path. The whole-event
theorems below construct these hypotheses from stopped original energy. -/
theorem barriers {ω : Ω}
    (hgood : E.own.data.toPhysicalNoiseData.Good ω) (hstream : ω ∈ B.stream)
    (hbox : ∀ t ∈ Icc (0 : ℝ) H,
      InIntegratedBox B.X B.Xr B.W B.V ((E.supportHistory ω).state t))
    (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ c,
      |(E.supportHistory ω).driver t.toNNReal c| ≤ B.allowance c) :
    ∀ t ∈ Icc (0 : ℝ) H,
      (∀ i, i = R.go ∨ i = R.stay →
        (C.reference ω i t ≤ R.head ω i - R.error ω i → guard (E := E) ω t i < 0) ∧
        (R.head ω i + R.error ω i ≤ C.reference ω i t → 0 ≤ guard (E := E) ω t i)) ∧
      (∀ i, i ≠ R.go → i ≠ R.stay → guard (E := E) ω t i < 0) := by
  intro t ht
  let G := E.supportHistory ω
  have hb : InIntegratedBox B.X B.Xr B.W B.V (G.realPath t).val :=
    hbox t ht
  constructor
  · intro i hi
    have hx := C.activity_error hgood hstream hbox hnoise ht i
    have hv := bank_error C.Ev_nonneg (C.value_error hgood hstream hbox hnoise ht i)
    have hr := activity_unit_barriers E.mind E.admission (G.realPath t) i (C.value ω i)
      (R.slope_pos ω hstream i hi) (R.lip_nonneg ω hstream i hi) hx hv
      (R.readLip ω hstream _ hb i hi) (R.budget ω hstream i hi)
      (R.lowerMargin ω hstream i hi) (R.upperMargin ω hstream i hi)
    have ho := R.output i hi
    constructor
    · intro hl
      change (if E.mind.reads.outputs i then
        E.mind.reads.output (physicalReadState i (G.realPath t)) - E.mind.reads.actionBar
          else -1) < 0
      rw [ite_eq_left ho]
      exact sub_neg.mpr (hr.1 hl)
    · intro hh
      change 0 ≤ (if E.mind.reads.outputs i then
        E.mind.reads.output (physicalReadState i (G.realPath t)) - E.mind.reads.actionBar
          else -1)
      rw [ite_eq_left ho]
      exact sub_nonneg.mpr (hr.2 hh).le
  · intro i hi hj
    change (if E.mind.reads.outputs i then
      E.mind.reads.output (physicalReadState i (G.realPath t)) - E.mind.reads.actionBar
        else -1) < 0
    split_ifs with ho
    · have hx := C.activity_error hgood hstream hbox hnoise ht i
      have hv := bank_error C.Ev_nonneg (C.value_error hgood hstream hbox hnoise ht i)
      exact sub_neg.mpr (R.rivals.excludes hstream ht _ hb i hi hj ho hx hv)
    · norm_num


/-- Both read barriers and every competing-output exclusion are derived
on the same measurable original-own-run event. No read outcome or good
event is an input. The allowance bill is exactly IntegratedBox's actual contract. -/
theorem event (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
        (∀ i, i = R.go ∨ i = R.stay →
          (C.reference ω i t ≤ R.head ω i - R.error ω i → guard (E := E) ω t i < 0) ∧
          (R.head ω i + R.error ω i ≤ C.reference ω i t → 0 ≤ guard (E := E) ω t i)) ∧
        (∀ i, i ≠ R.go → i ≠ R.stay → guard (E := E) ω t i < 0) := by
  obtain ⟨good, hm, hs, hp, hg⟩ := B.event hH
  refine ⟨good, hm, hs, hp, fun ω hω ↦ ?_⟩
  exact R.barriers (hg ω hω).1 (hs hω)
    (fun t ht ↦ ((hg ω hω).2.2 t ht).1)
    (fun t ht c ↦ (((hg ω hω).2.2 t ht).2 c).le)

end IntegratedReadCertificate
end
end MindFormal.MatchedSaving
