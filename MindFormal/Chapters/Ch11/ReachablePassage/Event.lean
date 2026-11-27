import MindFormal.Run.ReachableLearning.Discrepancy
import MindFormal.Chapters.Ch11.CompleteCertificate
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- PG1.20 at its attainable-history scope. The source's integrated supremum,
entry error and loading bounds derive ONE measurable event, full-state error
and artificial-exit closure. Stream and entry failures need not be measurable:
their outer probabilities are charged by measurable enlargement. All coefficient
tests are on declared modes reached on the stream event, never every history or
every binary pulse. D4 loading is zero by admission. -/
theorem reachable_complete_event (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (hH : H ≤ E.horizon) (R : LearningReference E.mind.drift H)
    (B : Set (MindState (Fin N) n T Λ))
    (modes : Ω → ℝ → Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (L δ b A r : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hb : 0 < b) (hA : 0 ≤ A)
    (hroom : completeError H L δ b A < r)
    (hbox : ∀ t, ∀ s, PhysicalMindState s → ‖s-R.path t‖ ≤ r → s ∈ B)
    (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (stream : Set Ω) (εstream εinit : ℝ)
    (hstreamMass : E.ground.μ.real streamᶜ ≤ εstream)
    (hinitMass : E.ground.μ.real {ω | δ < ‖(E.start.state ω).val-R.start.val‖} ≤ εinit)
    (attained : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H,
      ((E.supportHistory ω).input t,(E.supportHistory ω).pulse t) ∈ modes ω t)
    (lip : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s ∈ B, PhysicalMindState s → ∀ z ∈ B, PhysicalMindState z →
      ‖assembledDrift E.mind.drift uq.1 uq.2 s-
        assembledDrift E.mind.drift uq.1 uq.2 z‖ ≤ L*‖s-z‖)
    (loading : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s ∈ B, PhysicalMindState s → ∀ c,
      (∃ i l, c = .inr (.inr (.inr (i,l)))) ∨
        ∑ j, (E.mind.amplitude (s,uq.1,uq.2) c j)^2 ≤ Gd c^2)
    (budget : ∀ ω ∈ stream, (∫⁻ t in Ioc (0 : ℝ) H, ⨆ s : B,
      ENNReal.ofReal ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s.val-
        assembledDrift E.mind.drift (R.input t) (R.mode t) s.val‖) ≤ ENNReal.ofReal A) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-completeFailure H b Gd-εstream-εinit ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) H,
          ‖(E.supportHistory ω).state t-R.path.IccExtend H.coe_nonneg t‖ ≤
            completeError H L δ b A ∧
          ‖(E.supportHistory ω).state t-R.path.IccExtend H.coe_nonneg t‖ < r ∧
          (E.supportHistory ω).state t ∈ B := by
  classical
  let μ := E.ground.μ
  let : IsProbabilityMeasure μ := E.ground.probability
  let bad := streamᶜ ∪ {ω | δ < ‖(E.start.state ω).val-R.start.val‖}
  let inner := (toMeasurable μ bad)ᶜ
  have him : MeasurableSet inner := (measurableSet_toMeasurable _ _).compl
  have his : ∀ ω ∈ inner, ω ∈ stream ∧ ‖(E.start.state ω).val-R.start.val‖ ≤ δ := by
    intro ω hω
    have hn : ω ∉ bad := fun h ↦ hω (subset_toMeasurable μ bad h)
    exact ⟨by simpa [bad] using fun h ↦ hn (Or.inl h),
      le_of_not_gt fun h ↦ hn (Or.inr h)⟩
  have hiμ : 1-(εstream+εinit) ≤ μ.real inner := by
    have hbad : μ.real bad ≤ εstream+εinit :=
      (measureReal_union_le _ _).trans (add_le_add hstreamMass hinitMass)
    have he : μ.real innerᶜ = μ.real bad := by
      simp only [inner,compl_compl,measureReal_def,measure_toMeasurable]
    have hc := probReal_add_probReal_compl (μ := μ) him
    rw [he] at hc
    linarith
  have he0 : 0 ≤ completeError H L δ b A := by unfold completeError; positivity
  have href : ∀ t, R.path t ∈ B := fun t ↦
    hbox t _ (R.physical t) (by simpa using he0.trans hroom.le)
  have hmis (ω) (hω : ω ∈ inner) :=
    (E.supportHistory ω).reference_discrepancy H R B hA href (budget ω (his ω hω).1)
  let m : Ω → ℝ → ℝ := fun ω ↦ if h : ω ∈ inner then (hmis ω h).choose else 0
  have mspec (ω) (hω : ω ∈ inner) := (hmis ω hω).choose_spec
  have meq (ω) (hω : ω ∈ inner) : m ω = (hmis ω hω).choose := dite_eq_left hω
  have hab : ‖(fun _ : CoordinateIndex (Fin N) n T Λ ↦ b)‖ ≤ b :=
    (pi_norm_le_iff_of_nonneg hb.le).mpr (fun _ ↦ by simp [abs_of_pos hb])
  have herr : 2*(δ+‖(fun _ : CoordinateIndex (Fin N) n T Λ ↦ b)‖+A)*
      Real.exp (2*L*H) ≤ completeError H L δ b A := by
    unfold completeError
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  obtain ⟨good,hgm,hgi,hp,hg⟩ := E.reachable_reference_event H hH (fun _ ↦ R)
    (fun _ ↦ B) modes inner (fun _ ↦ b) (completeLoading Gd) m (fun _ ↦ hb) him hiμ
    (fun ω hω ↦ (his ω hω).2) hδ hL hA (herr.trans_lt hroom)
    (fun _ _ ↦ hbox) (fun ω hω ↦ attained ω (his ω hω).1)
    (fun ω hω ↦ lip ω (his ω hω).1)
    (fun ω hω ↦ by rw [meq ω hω]; exact (mspec ω hω).1)
    (fun ω hω ↦ by rw [meq ω hω]; exact (mspec ω hω).2.1)
    (fun ω hω t ↦ by rw [meq ω hω]; exact ((mspec ω hω).2.2 t).le)
    (by
      intro ω hω t ht uq huq s hs hp c
      have hl := loading ω (his ω hω).1 t ht uq huq s hs hp c
      rcases c with ij | (i | (iv | il))
      · exact hl.resolve_left (by rintro ⟨_,_,h⟩; cases h)
      · exact hl.resolve_left (by rintro ⟨_,_,h⟩; cases h)
      · exact hl.resolve_left (by rintro ⟨_,_,h⟩; cases h)
      · simp [E.admission.trace_noise_zero,completeLoading])
  refine ⟨good,hgm,fun ω hω ↦ (his ω (hgi hω)).1,?_,fun ω hω ↦ ⟨(hg ω hω).1,?_⟩⟩
  · have he : 0 ≤ εstream+εinit := add_nonneg
      (measureReal_nonneg.trans hstreamMass) (measureReal_nonneg.trans hinitMass)
    have hmin (S : ℝ) : min 1 (εstream+εinit+S) ≤ min 1 S+εstream+εinit := by
      rcases le_total S 1 with hs | hs
      · rw [min_eq_right hs]; exact (min_le_right _ _).trans_eq (by ring)
      · rw [min_eq_left hs]; linarith [min_le_left (1 : ℝ) (εstream+εinit+S)]
    have hh := hmin (∑ c ∈ Finset.univ.filter (fun c ↦ completeLoading Gd c ≠ 0),
      2*Real.exp (-(b^2/(2*completeLoading Gd c^2*H))))
    unfold completeFailure
    linarith
  intro t ht
  have h := (hg ω hω).2.1 ⟨t,ht⟩
  rw [show R.path.IccExtend H.coe_nonneg t = R.path ⟨t,ht⟩ from
    Set.IccExtend_val H.coe_nonneg R.path ⟨t,ht⟩]
  exact ⟨h.1.trans herr,h.2.1,h.2.2⟩

end
end MindFormal.Page
