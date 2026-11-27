import MindFormal.Run.ComparisonCertificate
import MindFormal.Run.SupportRecords
import MindFormal.Run.NativeRecordSpace
set_option linter.style.header false

/-! Computed score comparisons retain the complete value bank. The only read
bound is a coefficient inequality on the proposed box, not a bound on a run. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : OwnBox E H}

/-- RT1.7/TX1.10: primitive reference values and local read moduli. The
reference activity is computed from cell loads. The inequality ranges over
every physical state in the coefficient box, including all native modes.
The moduli need hold only there, not globally. -/
structure OutputComparison (C : LoadComparison B) where
  value : Fin N → Fin n → T → ℝ
  initialError : Fin N → Fin n → T → ℝ
  initial : ∀ s0 ∈ B.starts, ∀ i b a,
    |mindValue s0.val i b a - value i b a| ≤ initialError i b a
  activityModulus : Fin N → ℝ
  valueModulus : Fin N → Fin n → T → ℝ
  activity_nonneg : ∀ i, 0 ≤ activityModulus i
  value_nonneg : ∀ i b a, 0 ≤ valueModulus i b a
  read_bound : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
    InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val → ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
    |E.mind.reads.output (physicalReadState i s) -
      physicalReadReal E.mind.reads.output (C.reference i t) (value i)| ≤
      activityModulus i * |mindActivity s.val i - C.reference i t| +
        ∑ b, ∑ a, valueModulus i b a * |mindValue s.val i b a - value i b a|

namespace OutputComparison
variable {C : LoadComparison B} (R : OutputComparison C)

omit R in
/-- A measurable time bin and a native label define a measurable report. -/
theorem bin_measurable (k : ℕ) (w : Fin N) (bin : Set ℝ) (hb : MeasurableSet bin) :
    MeasurableSet {ω | ∃ t ∈ bin, E.supportRecord H false k ω = (t, Sum.inl w)} := by
  have hm := (hb.prod (measurableSet_singleton (Sum.inl w))).preimage
    (E.support_record_measurable H false k)
  convert hm using 1
  ext ω
  constructor
  · rintro ⟨t,ht,he⟩
    change E.supportRecord H false k ω ∈ bin ×ˢ {Sum.inl w}
    rw [he]
    exact ⟨ht,rfl⟩
  · rintro ⟨ht,hw⟩
    refine ⟨(E.supportRecord H false k ω).1,ht,?_⟩
    exact Prod.ext rfl hw

omit R in
/-- A native output and a closed time window define an ordinary measurable
event. The probability bounds below therefore concern actual probabilities. -/
theorem window_measurable (k : ℕ) (w : Fin N) (L U : ℝ) :
    MeasurableSet {ω | ∃ t ∈ Icc L U, E.supportRecord H false k ω = (t, Sum.inl w)} :=
  bin_measurable k w (Icc L U) measurableSet_Icc

/-- The output reference is computed from the loads and declared value bank. -/
def score (t : ℝ) (i : Fin N) : ℝ :=
  physicalReadReal E.mind.reads.output (C.reference i t) (R.value i)

/-- Every value element pays its box excursion and entering uncertainty. -/
def error (t : ℝ) (i : Fin N) : ℝ :=
  R.activityModulus i * C.activityError i t +
    ∑ b, ∑ a, R.valueModulus i b a * (B.ρv + R.initialError i b a)

/-- UO1.13's refined activity bill carried through this same output read.
The complete value bank and original score are unchanged. -/
def refinedError (d : ℕ → Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  R.activityModulus i * C.refinedError d i t +
    ∑ b, ∑ a, R.valueModulus i b a * (B.ρv + R.initialError i b a)

/-- The deterministic read step for any proved activity allowance. The
box, entering state and activity conditions are supplied by the original
or refined coefficient event, not by an assumption about an unknown run. -/
theorem path_score {ω : Ω} (hstream : ω ∈ B.stream) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) H)
    (hbox : InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv
      ((E.supportHistory ω).state t)) (i : Fin N) {e : ℝ}
    (hx : |(E.supportHistory ω).x t i - C.reference i t| ≤ e) :
    |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i - R.score t i| ≤
      R.activityModulus i * e +
        ∑ b, ∑ a, R.valueModulus i b a * (B.ρv + R.initialError i b a) := by
  have hv : ∀ b a, |(E.supportHistory ω).v t i b a - R.value i b a| ≤
      B.ρv + R.initialError i b a := by
    intro b a
    exact (abs_sub_le _ (mindValue (E.start.state ω).val i b a) _).trans
      (add_le_add (hbox.2.2.2 i b a) (R.initial _ (B.start_mem ω hstream) i b a))
  have hr := R.read_bound _ (B.start_mem ω hstream)
    ((E.supportHistory ω).realPath t) hbox t ht i
  apply hr.trans
  exact add_le_add (mul_le_mul_of_nonneg_left hx (R.activity_nonneg i))
    (Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hv b a) (R.value_nonneg i b a))

/-- One common measurable event bounds every output score at every time on
the actual own-noise run. Initial uncertainty, both writers, reflection,
focus and all returned inputs enter through the same box bill. -/
theorem event (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
          R.score t i| ≤ R.error t i := by
  obtain ⟨good, hgm, hsub, hmass, hg⟩ := B.event hH
  refine ⟨good, hgm, hsub, hmass, fun ω hω t ht i ↦ ?_⟩
  have hbox := ((hg ω hω).2 t ht).1
  have hx := C.path_error (hg ω hω).1 (hsub hω)
    (fun s hs ↦ ((hg ω hω).2 s hs).1)
    (fun s hs c ↦ (((hg ω hω).2 s hs).2 c).le) ht i
  exact R.path_score (hsub hω) ht hbox i hx

/-- The same finite refinement event controls every activity, every output
score and every cell range together. All inputs are primitive coefficients,
arbitrary-state inclusion checks or all-mode support checks; no range or
score estimate on the native path is supplied. The ordinary floor, original
own noise and the original box failure probability are retained. -/
theorem refinement_event (passes : ℕ) (d : ℕ → ℕ → Fin N → ℝ)
    (range : ℕ → ℕ → PhysicalState N n T Λ → Set (MindState (Fin N) n T Λ))
    (initial : d 0 = C.error)
    (encloses : ∀ p < passes, ∀ k < C.cells, ∀ t ∈ Ioo (C.cut k) (C.cut (k + 1)),
      ∀ s0 ∈ B.starts, ∀ s, InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s →
      (∀ i j, |mindRelation s i j - mindRelation s0.val i j| ≤
        B.KW * t + B.allowance (.inl (i, j))) →
      (∀ i b a, |mindValue s i b a - mindValue s0.val i b a| ≤
        B.Kv * t + B.allowance (.inr (.inr (.inl (i, b, a))))) →
      (∀ i, |mindActivity s i - C.reference i t| ≤ C.refinedError (d p) i t) →
      s ∈ range p k s0)
    (support : ∀ p < passes, ∀ k < C.cells, ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → s ∈ range p k s0 →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ B.inputs → u ∈ C.cellInputs k →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) →
      ∀ i, |assembledInputs E.mind.drift u q s i - C.load k i| ≤ d (p + 1) k i)
    (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ p ≤ passes, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
          |(E.supportHistory ω).x t i - C.reference i t| ≤ C.refinedError (d p) i t ∧
          |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
            R.score t i| ≤ R.refinedError (d p) t i) ∧
        (∀ p < passes, ∀ k < C.cells, ∀ t ∈ Ioo (C.cut k) (C.cut (k + 1)),
          (E.supportHistory ω).state t ∈ range p k (E.start.state ω)) := by
  obtain ⟨good,hm,hs,hp,hg⟩ := C.refinement_event passes d range initial encloses support hH
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ⟨(hg ω hω).1,?_,(hg ω hω).2.2.2⟩⟩
  intro p hp t ht i
  have hx := (hg ω hω).2.2.1 p hp t ht i
  exact ⟨hx,R.path_score (hs hω) ht ((hg ω hω).2.1 t ht) i hx⟩

/-- A computed window brackets the native first act of any actual release.
The release bounds are explicit clock conditions, not a supplied winner.
Every output, including an unoffered one, is tested. -/
theorem window_of_error (e : ℝ → Fin N → ℝ) {ω : Ω} {k : ℕ} {L U : ℝ} (w : Fin N)
    (he : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
        R.score t i| ≤ e t i)
    (hL : 0 ≤ L) (hLU : L ≤ U)
    (hr0 : 0 ≤ ((E.supportHistory ω).native H false).release k)
    (hrU : ((E.supportHistory ω).native H false).release k ≤ U) (hU : U ≤ H)
    (hw : E.mind.reads.outputs w = true)
    (before : ∀ t ∈ Icc (0 : ℝ) H,
      ((E.supportHistory ω).native H false).release k ≤ t → t < L →
      ∀ j, E.mind.reads.outputs j = true → R.score t j + e t j < E.mind.reads.actionBar)
    (qualifies : E.mind.reads.actionBar ≤ R.score U w - e U w)
    (dominates : ∀ t ∈ Icc L U, 0 ≤ t → ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      R.score t j + e t j < R.score t w - e t w) :
    ∃ t ∈ Icc L U, E.supportRecord H false k ω = (t, Sum.inl w) := by
  let G := E.supportHistory ω
  have guard : ∀ t j, G.reads.guards false (G.realPath t) j =
      if E.mind.reads.outputs j then G.reads.scores false (G.realPath t) j -
        E.mind.reads.actionBar else -1 := by intros; rfl
  obtain ⟨t, ht, hev⟩ := native_first_certificate ((G.native H false).search k) w hrU hU
    (fun t hrt htL j ↦ by
      rw [guard]
      split_ifs with hj
      · have htH : t ∈ Icc (0 : ℝ) H :=
          ⟨hr0.trans hrt, htL.le.trans (hLU.trans hU)⟩
        have hb := before t htH hrt htL j hj
        have hh := (abs_le.mp (he t htH j)).2
        linarith
      · norm_num)
    (by
      rw [guard, ite_eq_left hw]
      have hh := (abs_le.mp (he U ⟨hr0.trans hrU,hU⟩ w)).1
      linarith)
    (fun t ht j hj hq ↦ by
      have ht0 : 0 ≤ t := hL.trans ht.1
      have hjout : E.mind.reads.outputs j = true := by
        rw [guard] at hq
        split_ifs at hq with h
        · exact h
        · norm_num at hq
      have hd := dominates t ht ht0 j hj hjout
      have hew := (abs_le.mp (he t ⟨ht0,ht.2.trans hU⟩ w)).1
      have hej := (abs_le.mp (he t ⟨ht0,ht.2.trans hU⟩ j)).2
      have hscore : G.reads.scores false (G.realPath t) j <
          G.reads.scores false (G.realPath t) w := by linarith
      rw [guard, ite_eq_left hjout] at hq
      exact ⟨by rw [guard, ite_eq_left hw]; linarith, hscore⟩)
  exact ⟨t,ht,by rw [E.support_record_eq H false k ω,hev]; rfl⟩

/-- A computed window brackets the native first act of any actual release.
The release bounds are explicit clock conditions, not a supplied winner.
Every output, including an unoffered one, is tested. -/
theorem window {ω : Ω} {k : ℕ} {L U : ℝ} (w : Fin N)
    (he : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
        R.score t i| ≤ R.error t i)
    (hL : 0 ≤ L) (hLU : L ≤ U)
    (hr0 : 0 ≤ ((E.supportHistory ω).native H false).release k)
    (hrU : ((E.supportHistory ω).native H false).release k ≤ U) (hU : U ≤ H)
    (hw : E.mind.reads.outputs w = true)
    (before : ∀ t ∈ Icc (0 : ℝ) H,
      ((E.supportHistory ω).native H false).release k ≤ t → t < L →
      ∀ j, E.mind.reads.outputs j = true → R.score t j + R.error t j < E.mind.reads.actionBar)
    (qualifies : E.mind.reads.actionBar ≤ R.score U w - R.error U w)
    (dominates : ∀ t ∈ Icc L U, 0 ≤ t → ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      R.score t j + R.error t j < R.score t w - R.error t w) :
    ∃ t ∈ Icc L U, E.supportRecord H false k ω = (t, Sum.inl w) :=
  R.window_of_error R.error w he hL hLU hr0 hrU hU hw before qualifies dominates

/-- Upper reference scores below the bar certify genuine deferral through
the deadline, at any nonnegative actual release. -/
theorem deferral_of_error (e : ℝ → Fin N → ℝ) {ω : Ω} {k : ℕ}
    (he : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
        R.score t i| ≤ e t i)
    (hr : 0 ≤ ((E.supportHistory ω).native H false).release k)
    (quiet : ∀ t ∈ Icc (((E.supportHistory ω).native H false).release k) H,
      ∀ j, E.mind.reads.outputs j = true → R.score t j + e t j < E.mind.reads.actionBar) :
    E.supportRecord H false k ω = emptyActionSlot (Fin N) := by
  have hn := native_deferral_certificate (((E.supportHistory ω).native H false).search k)
    (fun t ht j ↦ by
      change (if E.mind.reads.outputs j then
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) j -
          E.mind.reads.actionBar else -1) < 0
      split_ifs with hj
      · have hh := (abs_le.mp (he t ⟨hr.trans ht.1, ht.2⟩ j)).2
        have hq := quiet t ht j hj
        linarith
      · norm_num)
  rw [E.support_record_eq H false k ω,hn]
  rfl

/-- Upper reference scores below the bar certify genuine deferral through
the deadline, at any nonnegative actual release. -/
theorem deferral {ω : Ω} {k : ℕ}
    (he : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
        R.score t i| ≤ R.error t i)
    (hr : 0 ≤ ((E.supportHistory ω).native H false).release k)
    (quiet : ∀ t ∈ Icc (((E.supportHistory ω).native H false).release k) H,
      ∀ j, E.mind.reads.outputs j = true → R.score t j + R.error t j < E.mind.reads.actionBar) :
    E.supportRecord H false k ω = emptyActionSlot (Fin N) :=
  R.deferral_of_error R.error he hr quiet

/-- RT1.7's necessary outer tests: a native winner has an upper reference
score reaching the bar; every lower reference score is below it before the
actual first hit. Unlike endpoint tests this excludes intervening crossings. -/
theorem outer_of_error (e : ℝ → Fin N → ℝ) {ω : Ω} {k : ℕ} {t : ℝ} {w : Fin N}
    (he : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
        R.score t i| ≤ e t i)
    (hr : 0 ≤ ((E.supportHistory ω).native H false).release k)
    (hit : (((E.supportHistory ω).native H false).search k).event = some (t, w)) :
    t ∈ Icc (((E.supportHistory ω).native H false).release k) H ∧
    E.mind.reads.outputs w = true ∧
    E.mind.reads.actionBar ≤ R.score t w + e t w ∧
    ∀ s, ((E.supportHistory ω).native H false).release k ≤ s → s < t →
      ∀ j, E.mind.reads.outputs j = true → R.score s j - e s j < E.mind.reads.actionBar := by
  let S := ((E.supportHistory ω).native H false).search k
  obtain ⟨hrt,htH,hq⟩ := S.attained t w hit
  change 0 ≤ (if E.mind.reads.outputs w then
    (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) w -
      E.mind.reads.actionBar else -1) at hq
  have hw : E.mind.reads.outputs w = true := by
    split_ifs at hq with h
    · exact h
    · norm_num at hq
  rw [ite_eq_left hw] at hq
  refine ⟨⟨hrt,htH⟩,hw,?_,?_⟩
  · have hh := (abs_le.mp (he t ⟨hr.trans hrt,htH⟩ w)).2
    linarith
  · intro s hrs hst j hj
    have hn := S.earliest t w hit s hrs hst j
    change (if E.mind.reads.outputs j then
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath s) j -
        E.mind.reads.actionBar else -1) < 0 at hn
    rw [ite_eq_left hj] at hn
    have hh := (abs_le.mp (he s ⟨hr.trans hrs,hst.le.trans htH⟩ j)).1
    linarith

/-- RT1.7's necessary outer tests: a native winner has an upper reference
score reaching the bar; every lower reference score is below it before the
actual first hit. Unlike endpoint tests this excludes intervening crossings. -/
theorem outer {ω : Ω} {k : ℕ} {t : ℝ} {w : Fin N}
    (he : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i -
        R.score t i| ≤ R.error t i)
    (hr : 0 ≤ ((E.supportHistory ω).native H false).release k)
    (hit : (((E.supportHistory ω).native H false).search k).event = some (t, w)) :
    t ∈ Icc (((E.supportHistory ω).native H false).release k) H ∧
    E.mind.reads.outputs w = true ∧
    E.mind.reads.actionBar ≤ R.score t w + R.error t w ∧
    ∀ s, ((E.supportHistory ω).native H false).release k ≤ s → s < t →
      ∀ j, E.mind.reads.outputs j = true → R.score s j - R.error s j < E.mind.reads.actionBar :=
  R.outer_of_error R.error he hr hit

/-- The computed first-window certificate has the full common own-noise
probability bill. The initial release is proved to be zero by the native
schedule, not supplied as an event calendar. -/
theorem first_probability (hH : H ≤ E.horizon) (w : Fin N) {L U : ℝ}
    (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H) (hw : E.mind.reads.outputs w = true)
    (before : ∀ t ∈ Ico (0 : ℝ) L, ∀ j, E.mind.reads.outputs j = true →
      R.score t j + R.error t j < E.mind.reads.actionBar)
    (qualifies : E.mind.reads.actionBar ≤ R.score U w - R.error U w)
    (dominates : ∀ t ∈ Icc L U, ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      R.score t j + R.error t j < R.score t w - R.error t w) :
    1 - B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc L U, E.supportRecord H false 0 ω = (t, Sum.inl w)} := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨good, -, -, hm, he⟩ := R.event hH
  apply hm.trans (measureReal_mono (fun ω hω ↦ ?_))
  exact R.window w (he ω hω) hL hLU
    (by rw [NativeSchedule.initial_release])
    (by rw [NativeSchedule.initial_release]; exact hL.trans hLU) hU hw
    (fun t ht _ htl j hj ↦ before t ⟨ht.1,htl⟩ j hj) qualifies
    (fun t ht _ j hj hout ↦ dominates t ht j hj hout)

/-- The same certificate at a later native release. Its clock is enclosed
uniformly on the declared input event; every input and mode between releases
is already covered by the coefficient box. -/
theorem release_probability (hH : H ≤ E.horizon) (k : ℕ) (w : Fin N)
    {dmin dmax L U : ℝ} (hd : 0 ≤ dmin) (hL : 0 ≤ L) (hLU : L ≤ U)
    (hdU : dmax ≤ U) (hU : U ≤ H)
    (release : ∀ ω ∈ B.stream,
      ((E.supportHistory ω).native H false).release k ∈ Icc dmin dmax)
    (hw : E.mind.reads.outputs w = true)
    (before : ∀ t ∈ Ico dmin L, ∀ j, E.mind.reads.outputs j = true →
      R.score t j + R.error t j < E.mind.reads.actionBar)
    (qualifies : E.mind.reads.actionBar ≤ R.score U w - R.error U w)
    (dominates : ∀ t ∈ Icc L U, ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      R.score t j + R.error t j < R.score t w - R.error t w) :
    1 - B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc L U, E.supportRecord H false k ω = (t, Sum.inl w)} := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨good,-,hsub,hm,he⟩ := R.event hH
  apply hm.trans (measureReal_mono (fun ω hω ↦ ?_))
  have hr := release ω (hsub hω)
  exact R.window w (he ω hω) hL hLU (hd.trans hr.1) (hr.2.trans hdU) hU hw
    (fun t _ hrt htL j hj ↦ before t ⟨hr.1.trans hrt,htL⟩ j hj) qualifies
    (fun t ht _ j hj hout ↦ dominates t ht j hj hout)

end OutputComparison
end
end MindFormal
