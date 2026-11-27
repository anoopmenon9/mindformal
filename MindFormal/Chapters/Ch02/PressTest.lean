import MindFormal.Chapters.Ch02.ReferenceWindows
import MindFormal.Run.ChapterBundles
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
02.16 (16.5) on one run holding the preceding interval and the light: the presses of the
preceding interval certified by the baseline route's own V margins, the light's presses after
its remaining native pause, or none when no press read reaches threshold during the light, each
interval's count read from the actual native records, and the suppression ratio's conditional
mean.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.16 (16.5), V: on the corridor event, a reference score below the action bar minus the
computed score error throughout [a,b]⊆[0,H] excludes every actual act of that output in [a,b],
in every native slot. -/
theorem live_no_act (C : LiveData Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good) (i : Fin N)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ C.horizon)
    (below : C.data.reads.outputs i = true → ∀ t ∈ Icc a b,
      C.score i t < C.data.reads.actionBar - C.error) (k : ℕ) :
    z ∉ C.act k i a b := by
  intro hact
  obtain ⟨t, he, ht⟩ := (live_act_iff C k i a b z).mp hact
  have hat := ((C.schedule z).search k).attained t i he
  have hq := hat.2.2
  change 0 ≤ C.data.reads.guards false _ i at hq
  by_cases hout : C.data.reads.outputs i = true
  · have hq' : C.data.reads.actionBar ≤
        frozenScoreActual C.data.toPhysicalNoiseData C.data.reads.output z i t := by
      simpa [PhysicalNativeReads.guards, hout, frozenScoreActual] using hq
    have hd := (abs_le.mp ((C.control.scoreTube _ C.output_regular).distance
      z hz i t ⟨ha.trans ht.1, ht.2.trans hb⟩)).2
    have hr := below hout t ht
    change frozenScoreReference C.reference C.data.reads.output i t <
      _ - C.control.scoreError C.data.reads.output C.output_regular at hr
    linarith
  · have hf : C.data.reads.outputs i = false := Bool.eq_false_iff.mpr hout
    simp [PhysicalNativeReads.guards, hf] at hq
    norm_num at hq

/-- 02.12, IV/V: the actual act of native slot k comes at least k action pauses after the start,
since every earlier slot acted and each release follows its act by one pause. -/
theorem live_event_time_ge (C : LiveData Ω N n T Λ J 𝒩) (z : Ω) :
    ∀ (k : ℕ) (t : ℝ) (i : Fin N), ((C.schedule z).search k).event = some (t, i) →
      (k : ℝ) * C.data.pause false ≤ t := by
  intro k
  induction k with
  | zero =>
    intro t i he
    have hat := ((C.schedule z).search 0).attained t i he
    rw [(C.schedule z).initial_release] at hat
    simpa using hat.1
  | succ k ih =>
    intro t i he
    cases hk : ((C.schedule z).search k).event with
    | none => simp [(C.schedule z).terminal k hk] at he
    | some p =>
      have h1 := ih p.1 p.2 hk
      have hrel := (C.schedule z).next_release k p.1 p.2 hk
      have hat := ((C.schedule z).search (k + 1)).attained t i he
      rw [hrel] at hat
      have hp : (C.data.toPhysicalNoiseData.globalData z).pause false = C.data.pause false := rfl
      rw [hp] at hat
      push_cast
      linarith [hat.1]

/-- 02.12: an act of native slot k lies within the horizon, so k is among the first
1+⌊H/θ⌋ slots. -/
theorem live_event_slot_lt (C : LiveData Ω N n T Λ J 𝒩) (z : Ω) {k : ℕ} {t : ℝ} {i : Fin N}
    (he : ((C.schedule z).search k).event = some (t, i)) :
    k < 1 + ⌊(C.horizon : ℝ) / C.data.pause false⌋₊ := by
  have hθ : 0 < C.data.pause false := C.data.pause_pos false
  have hk := live_event_time_ge C z k t i he
  have htH := (((C.schedule z).search k).attained t i he).2.1
  have : k ≤ ⌊(C.horizon : ℝ) / C.data.pause false⌋₊ :=
    Nat.le_floor ((le_div_iff₀ hθ).mpr (hk.trans htH))
  omega

/-- 02.16 (16.5): the number of actual native presses, acts labelled `base` or `press`, with
times in W. -/
def LiveData.pressesIn (C : LiveData Ω N n T Λ J 𝒩) (base press : Fin N) (W : Set ℝ)
    (z : Ω) : ℕ :=
  ((Finset.range (1 + ⌊(C.horizon : ℝ) / C.data.pause false⌋₊)).filter
    (fun k ↦ ((C.record k z).2 = Sum.inl base ∨ (C.record k z).2 = Sum.inl press) ∧
      (C.record k z).1 ∈ W)).card

/-- 02.16 (16.5): the suppression ratio: presses during the light [a,a+D] over presses during
the light and the preceding interval [d,a). Used only after conditioning on a positive total. -/
def LiveData.suppressionRatio (C : LiveData Ω N n T Λ J 𝒩) (base press : Fin N)
    (d a D : ℝ) (z : Ω) : ℝ :=
  (C.pressesIn base press (Icc a (a + D)) z : ℝ) /
    ((C.pressesIn base press (Icc a (a + D)) z : ℝ) + (C.pressesIn base press (Ico d a) z : ℝ))

/-- 02.16 (16.5): the trials whose ratio is defined: some press in the light or the preceding
interval. -/
def pressDefined (C : LiveData Ω N n T Λ J 𝒩) (base press : Fin N) (d a D : ℝ) : Set Ω :=
  {z | 0 < C.pressesIn base press (Icc a (a + D)) z + C.pressesIn base press (Ico d a) z}

/-- 02.16 (16.5): the preceding interval's m+1 presses, certified by the baseline route's own
V margins: a first-press fan window for `base` at native slot k0 from the interval's onset d
(its held comparison and read, its rivals and its remaining pause at d), that remaining pause
below one action pause, so the act before slot k0 falls before d; the base read at or above the
bar plus the score error from the earliest first press plus one pause through the latest
(m+1)-th press; every other output below the bar minus the error from d through that time; the
latest (m+1)-th press before the light onset a, and the earliest next release at or after a. -/
structure PressBaseline (C : LiveData Ω N n T Λ J 𝒩) (base : Fin N) (k0 : ℕ) (a : ℝ)
    (m : ℕ) where
  first : FanTargetWindow C k0 base
  remaining : first.rplus < C.data.pause false
  persist : ∀ t ∈ Icc (first.toLiveFanWindow.lower + C.data.pause false)
      (first.toLiveFanWindow.upper + m * C.data.pause false),
    C.data.reads.actionBar + C.error ≤ C.score base t
  rivals : ∀ j, j ≠ base → C.data.reads.outputs j = true →
    ∀ t ∈ Icc first.d (first.toLiveFanWindow.upper + m * C.data.pause false),
      C.score j t < C.data.reads.actionBar - C.error
  last_before : first.toLiveFanWindow.upper + m * C.data.pause false < a
  next_after : a ≤ first.toLiveFanWindow.lower + (m + 1) * C.data.pause false

/-- 02.16 (16.5): the light's m+1 presses: a first-press fan window for `press` at native slot
k from the light onset a (the press route's held comparison with its aversive read, e.g.
O=x−a_v v, its rivals and the remaining native pause r at onset inside its bounds); the press
read at or above the bar plus the score error from the earliest first press plus one pause
through the latest (m+1)-th press; every other output, the baseline route included, below the
bar minus the error from a through that time; the latest (m+1)-th press within the light and
the earliest next release after it. -/
structure PressLight (C : LiveData Ω N n T Λ J 𝒩) (press : Fin N) (k : ℕ) (a D : ℝ)
    (m : ℕ) where
  first : FanTargetWindow C k press
  onset : first.d = a
  persist : ∀ t ∈ Icc (first.toLiveFanWindow.lower + C.data.pause false)
      (first.toLiveFanWindow.upper + m * C.data.pause false),
    C.data.reads.actionBar + C.error ≤ C.score press t
  rivals : ∀ j, j ≠ press → C.data.reads.outputs j = true →
    ∀ t ∈ Icc a (first.toLiveFanWindow.upper + m * C.data.pause false),
      C.score j t < C.data.reads.actionBar - C.error
  last_within : first.toLiveFanWindow.upper + m * C.data.pause false ≤ a + D
  next_beyond : a + D < first.toLiveFanWindow.lower + (m + 1) * C.data.pause false

/-- 02.16 (16.5): the light's press count n and its certificate: n=0 when neither press route's
read reaches the bar minus the score error during the light, or n=m+1 by the light's press
window. -/
inductive PressLightCount (C : LiveData Ω N n T Λ J 𝒩) (base press : Fin N) (k : ℕ)
    (a D : ℝ) : ℕ → Type
  | quiet (below : ∀ j, (j = base ∨ j = press) → C.data.reads.outputs j = true →
      ∀ t ∈ Icc a (a + D), C.score j t < C.data.reads.actionBar - C.error) :
      PressLightCount C base press k a D 0
  | presses (m : ℕ) (W : PressLight C press k a D m) : PressLightCount C base press k a D (m + 1)

/-- 02.16 (16.5): one press test on one run: the baseline and light press routes, the
preceding interval's first native slot k0 and its presses, the light onset a and duration
D≥0 within the horizon, the light's press count with its certificate at the next slot; the
defined trials measurable and of positive mass; the ratio integrable on them. -/
structure PressTest (C : LiveData Ω N n T Λ J 𝒩) where
  base : Fin N
  press : Fin N
  k0 : ℕ
  a : ℝ
  D : ℝ
  duration : 0 ≤ D
  horizon : a + D ≤ C.horizon
  baseCount : ℕ
  baseline : PressBaseline C base k0 a baseCount
  lightCount : ℕ
  light : PressLightCount C base press (k0 + baseCount + 1) a D lightCount
  defined_measurable : MeasurableSet (pressDefined C base press baseline.first.d a D)
  defined_positive : 0 < C.data.μ.real (pressDefined C base press baseline.first.d a D)
  integrable_ratio : Integrable (C.suppressionRatio base press baseline.first.d a D)
    (cond C.data.μ (pressDefined C base press baseline.first.d a D))

/-- 02.16 (16.5): from a fan window's first press, a read at or above the bar plus the error
from its earliest time plus one pause through the (m+1)-th release and rivals below there,
the slot's next m acts are the same output, one action pause apart. -/
theorem live_press_run (C : LiveData Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good) {k : ℕ}
    {i : Fin N} (F : FanTargetWindow C k i) {m : ℕ} {lo : ℝ} (hlo : lo ≤ F.d)
    (persist : ∀ t ∈ Icc (F.toLiveFanWindow.lower + C.data.pause false)
      (F.toLiveFanWindow.upper + m * C.data.pause false),
      C.data.reads.actionBar + C.error ≤ C.score i t)
    (rivals : ∀ j, j ≠ i → C.data.reads.outputs j = true →
      ∀ t ∈ Icc lo (F.toLiveFanWindow.upper + m * C.data.pause false),
        C.score j t < C.data.reads.actionBar - C.error)
    (hH : F.toLiveFanWindow.upper + m * C.data.pause false ≤ C.horizon) :
    ∃ t1 ∈ Icc F.toLiveFanWindow.lower F.toLiveFanWindow.upper, ∀ j : ℕ, j ≤ m →
      ((C.schedule z).search (k + j)).event = some (t1 + j * C.data.pause false, i) := by
  set θ := C.data.pause false with hθ
  have hθp : 0 < θ := C.data.pause_pos false
  have hpz : (C.data.toPhysicalNoiseData.globalData z).pause false = θ := rfl
  set G := F.toLiveFanWindow with hG
  have hL0 : F.d ≤ G.lower := by
    change F.d ≤ F.d + max F.rminus _
    exact le_add_of_nonneg_right (F.release_nonneg.trans (le_max_left _ _))
  have h0 := (live_02_19_finite C k i G).1 hz
  obtain ⟨t1, he1, ht1⟩ := (live_act_iff C k i G.lower G.upper z).mp h0
  refine ⟨t1, ht1, ?_⟩
  intro j
  induction j with
  | zero => intro _; simpa using he1
  | succ j ih =>
    intro hj
    have hprev := ih (Nat.le_of_succ_le hj)
    have hrel := (C.schedule z).next_release (k + j) (t1 + j * θ) i hprev
    have hrel' : (C.schedule z).release (k + (j + 1)) = t1 + ((j + 1 : ℕ) : ℝ) * θ := by
      rw [← add_assoc, hrel, hpz]; push_cast; ring
    have hjm : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hj
    have hup : t1 + ((j + 1 : ℕ) : ℝ) * θ ≤ G.upper + m * θ := by nlinarith [ht1.2]
    have hr0 : 0 ≤ t1 + ((j + 1 : ℕ) : ℝ) * θ := by
      have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * θ := by positivity
      linarith [ht1.1, F.onset_nonneg, hL0]
    have hrθ : G.lower + θ ≤ t1 + ((j + 1 : ℕ) : ℝ) * θ := by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
      nlinarith [ht1.1]
    have hlo' : lo ≤ t1 + ((j + 1 : ℕ) : ℝ) * θ := by
      have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * θ := by positivity
      linarith [ht1.1, hL0, hlo]
    have hstep := live_release_step C i hz (k + (j + 1)) _ hrel' (hup.trans hH) hr0
      (persist _ ⟨hrθ, hup⟩) F.output
      (fun j' hj' hjo ↦ rivals j' hj' hjo _ ⟨hlo', hup⟩)
    simpa [← add_assoc] using hstep

/-- 02.16 (16.5): on the corridor event the preceding interval holds exactly baseCount+1
presses, all before the light, and every act of a later slot comes at or after the light
onset; no act of an earlier slot falls in the interval. -/
theorem pressTest_baseline (C : LiveData Ω N n T Λ J 𝒩) (P : PressTest C) {z : Ω}
    (hz : z ∈ C.good) :
    C.pressesIn P.base P.press (Ico P.baseline.first.d P.a) z = P.baseCount + 1 ∧
      ∀ k t i, P.k0 + P.baseCount < k → ((C.schedule z).search k).event = some (t, i) →
        P.a ≤ t := by
  set θ := C.data.pause false with hθ
  have hθp : 0 < θ := C.data.pause_pos false
  have hpz : (C.data.toPhysicalNoiseData.globalData z).pause false = θ := rfl
  set B := P.baseline with hB
  set F := B.first with hF
  set G := F.toLiveFanWindow with hG
  have hD := P.duration
  have hUH : G.upper + P.baseCount * θ ≤ C.horizon := by
    linarith [B.last_before, P.horizon]
  obtain ⟨t0, ht0, hslots⟩ := live_press_run C hz F le_rfl B.persist B.rivals hUH
  have hL0 : F.d ≤ G.lower := by
    change F.d ≤ F.d + max F.rminus _
    exact le_add_of_nonneg_right (F.release_nonneg.trans (le_max_left _ _))
  -- acts of earlier slots fall before d
  have hbefore : ∀ k t i, k < P.k0 → ((C.schedule z).search k).event = some (t, i) →
      t < F.d := by
    intro k t i hk he
    have hk0 : P.k0 = (P.k0 - 1) + 1 := by omega
    have h0 := hslots 0 (Nat.zero_le _)
    rw [Nat.add_zero, hk0] at h0
    cases hk' : ((C.schedule z).search (P.k0 - 1)).event with
    | none =>
      rw [(C.schedule z).terminal _ hk'] at h0
      exact absurd h0 (by simp)
    | some p =>
      have hrel := (C.schedule z).next_release (P.k0 - 1) p.1 p.2 hk'
      have hpause := (F.pause z hz).2
      rw [← hk0] at hrel
      rw [hrel, hpz] at hpause
      have hlast : p.1 < F.d := by linarith [B.remaining]
      rcases Nat.lt_or_ge k (P.k0 - 1) with hlt | hge
      · have := native_event_separated (C.schedule z) hlt he hk'
        rw [hpz] at this
        linarith
      · have heq : k = P.k0 - 1 := by omega
        subst heq
        rw [hk'] at he
        have := congrArg (fun q ↦ Option.map Prod.fst q) he
        simp at this
        linarith
  -- acts of later slots come at or after a
  have hafter : ∀ k t i, P.k0 + P.baseCount < k → ((C.schedule z).search k).event = some (t, i) →
      P.a ≤ t := by
    intro k t i hk he
    have hl := hslots P.baseCount le_rfl
    have hsep := native_event_separated (C.schedule z) hk hl he
    rw [hpz] at hsep
    have := B.next_after
    have hcast : ((P.baseCount + 1 : ℕ) : ℝ) * θ = P.baseCount * θ + θ := by push_cast; ring
    nlinarith [ht0.1]
  refine ⟨?_, hafter⟩
  unfold LiveData.pressesIn
  rw [show P.baseCount + 1 = (Finset.Ico P.k0 (P.k0 + P.baseCount + 1)).card by
    rw [Nat.card_Ico]; omega]
  congr 1
  · ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, hlab, htime⟩
      rw [live_record_eq] at hlab htime
      cases he : ((C.schedule z).search k).event with
      | none => simp [he, emptyActionSlot] at hlab
      | some p =>
        rw [he] at htime
        simp only [Option.elim] at htime
        by_contra hn
        rcases Nat.lt_or_ge k P.k0 with h1 | h1
        · have := hbefore k p.1 p.2 h1 he
          linarith [htime.1]
        · have h2 : P.k0 + P.baseCount < k := by omega
          have := hafter k p.1 p.2 h2 he
          linarith [htime.2]
    · rintro ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = P.k0 + j := ⟨k - P.k0, by omega⟩
      have hj : j ≤ P.baseCount := by omega
      have he := hslots j hj
      refine ⟨live_event_slot_lt C z he, ?_, ?_⟩
      · rw [live_record_eq, he]; simp
      · rw [live_record_eq, he]
        simp only [Option.elim]
        have hjm : (j : ℝ) ≤ P.baseCount := by exact_mod_cast hj
        have hj0 : (0 : ℝ) ≤ j * θ := by positivity
        constructor
        · linarith [ht0.1]
        · nlinarith [ht0.2, B.last_before]

/-- 02.16 (16.5): on the corridor event the light holds exactly lightCount presses: none when
no press read reaches the bar minus the error during the light, else the light window's
presses at the slots after the preceding interval's. -/
theorem pressTest_light (C : LiveData Ω N n T Λ J 𝒩) (P : PressTest C) {z : Ω}
    (hz : z ∈ C.good) :
    C.pressesIn P.base P.press (Icc P.a (P.a + P.D)) z = P.lightCount := by
  set θ := C.data.pause false with hθ
  have hθp : 0 < θ := C.data.pause_pos false
  have hpz : (C.data.toPhysicalNoiseData.globalData z).pause false = θ := rfl
  have hD := P.duration
  have ha0 : 0 ≤ P.a := by
    have hL : P.baseline.first.d ≤ P.baseline.first.toLiveFanWindow.upper := by
      change _ ≤ P.baseline.first.d + max P.baseline.first.rplus _
      exact le_add_of_nonneg_right ((P.baseline.first.release_nonneg.trans
        P.baseline.first.release_order).trans (le_max_left _ _))
    have : (0 : ℝ) ≤ P.baseCount * θ := by positivity
    linarith [P.baseline.first.onset_nonneg, P.baseline.last_before]
  have hafter := (pressTest_baseline C P hz).2
  have hlight := P.light
  unfold LiveData.pressesIn
  generalize hk1 : P.k0 + P.baseCount + 1 = k1 at hlight
  generalize hn : P.lightCount = nl at hlight ⊢
  cases hlight with
  | quiet below =>
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨_, hlab, htime⟩ := hk
    rcases hlab with hl | hl
    · exact live_no_act C hz P.base ha0 P.horizon (below P.base (Or.inl rfl)) k ⟨hl, htime⟩
    · exact live_no_act C hz P.press ha0 P.horizon (below P.press (Or.inr rfl)) k ⟨hl, htime⟩
  | presses m W =>
    set F := W.first with hF
    set G := F.toLiveFanWindow with hG
    have hUH : G.upper + m * θ ≤ C.horizon := W.last_within.trans P.horizon
    obtain ⟨t1, ht1, hslots⟩ := live_press_run C hz F (lo := P.a) (le_of_eq W.onset.symm)
      W.persist W.rivals hUH
    have hLa : P.a ≤ G.lower := by
      change P.a ≤ F.d + max F.rminus _
      rw [W.onset]
      exact le_add_of_nonneg_right (F.release_nonneg.trans (le_max_left _ _))
    rw [show m + 1 = (Finset.Ico k1 (k1 + m + 1)).card by rw [Nat.card_Ico]; omega]
    congr 1
    · ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨_, hlab, htime⟩
        rw [live_record_eq] at hlab htime
        cases he : ((C.schedule z).search k).event with
        | none => simp [he, emptyActionSlot] at hlab
        | some p =>
          rw [he] at htime
          simp only [Option.elim] at htime
          by_contra hn
          rcases Nat.lt_or_ge k k1 with h1 | h1
          · -- an earlier slot: before the light when in the preceding interval's slots
            have hlt : k ≤ P.k0 + P.baseCount := by omega
            rcases Nat.lt_or_ge k P.k0 with h2 | h2
            · have hb := (pressTest_baseline C P hz)
              have hlast := live_press_run C hz P.baseline.first le_rfl P.baseline.persist
                P.baseline.rivals (by linarith [P.baseline.last_before, P.horizon])
              obtain ⟨t0, ht0, hs0⟩ := hlast
              have hsep := native_event_separated (C.schedule z) (by omega : k < P.k0 + 0) he
                (hs0 0 (Nat.zero_le _))
              rw [hpz] at hsep
              have hsep' : p.1 + θ ≤ t0 := by simpa using hsep
              have : (0 : ℝ) ≤ P.baseCount * C.data.pause false := by
                have := C.data.pause_pos false
                positivity
              linarith [ht0.2, P.baseline.last_before, htime.1]
            · obtain ⟨t0, ht0, hs0⟩ := live_press_run C hz P.baseline.first le_rfl
                P.baseline.persist P.baseline.rivals
                (by linarith [P.baseline.last_before, P.horizon])
              obtain ⟨j, rfl⟩ : ∃ j, k = P.k0 + j := ⟨k - P.k0, by omega⟩
              have hj : j ≤ P.baseCount := by omega
              rw [hs0 j hj] at he
              have hp1 : p.1 = t0 + j * θ := by
                have := congrArg (fun q ↦ Option.map Prod.fst q) he
                simpa using this.symm
              have hjm : (j : ℝ) ≤ P.baseCount := by exact_mod_cast hj
              nlinarith [ht0.2, P.baseline.last_before, htime.1]
          · have h2 : k1 + m < k := by omega
            have hsep := native_event_separated (C.schedule z) h2 (hslots m le_rfl) he
            rw [hpz] at hsep
            have hcast : ((m + 1 : ℕ) : ℝ) * θ = m * θ + θ := by push_cast; ring
            nlinarith [ht1.1, W.next_beyond, htime.2]
      · rintro ⟨h1, h2⟩
        obtain ⟨j, rfl⟩ : ∃ j, k = k1 + j := ⟨k - k1, by omega⟩
        have hj : j ≤ m := by omega
        have he := hslots j hj
        refine ⟨live_event_slot_lt C z he, ?_, ?_⟩
        · rw [live_record_eq, he]; simp
        · rw [live_record_eq, he]
          simp only [Option.elim]
          have hjm : (j : ℝ) ≤ m := by exact_mod_cast hj
          have hj0 : (0 : ℝ) ≤ j * θ := by positivity
          constructor
          · linarith [ht1.1]
          · nlinarith [ht1.2, W.last_within]

/-- For any case of noise. At the constant case this theorem is `result_02_16_clause_3`. -/
theorem result_02_16_clause_3_general (C : NoiseFrozen Ω N n T Λ J 𝒩) (P : PressTest C.run) :
    let ratio := (P.lightCount : ℝ) / ((P.lightCount : ℝ) + ((P.baseCount + 1 : ℕ) : ℝ))
    (∀ z ∈ C.run.good, C.run.pressesIn P.base P.press (Icc P.a (P.a + P.D)) z = P.lightCount ∧
      C.run.pressesIn P.base P.press (Ico P.baseline.first.d P.a) z = P.baseCount + 1) ∧
    ratio - C.run.control.failure ≤
      ∫ z, C.run.suppressionRatio P.base P.press P.baseline.first.d P.a P.D z
        ∂(cond C.run.data.μ (pressDefined C.run P.base P.press P.baseline.first.d P.a P.D)) ∧
    (∫ z, C.run.suppressionRatio P.base P.press P.baseline.first.d P.a P.D z
        ∂(cond C.run.data.μ (pressDefined C.run P.base P.press P.baseline.first.d P.a P.D))) ≤
      ratio + C.run.control.failure := by
  intro ratio
  have hid : ∀ z ∈ C.run.good,
      C.run.pressesIn P.base P.press (Icc P.a (P.a + P.D)) z = P.lightCount ∧
      C.run.pressesIn P.base P.press (Ico P.baseline.first.d P.a) z = P.baseCount + 1 :=
    fun z hz ↦ ⟨pressTest_light C.run P hz, (pressTest_baseline C.run P hz).1⟩
  refine ⟨hid, ?_⟩
  set A := pressDefined C.run P.base P.press P.baseline.first.d P.a P.D with hA
  have hne : C.run.data.μ A ≠ 0 := by
    intro h
    have : C.run.data.μ.real A = 0 := by simp [Measure.real, h]
    linarith [P.defined_positive]
  let := cond_isProbabilityMeasure (μ := C.run.data.μ) hne
  have hsub : C.run.good ⊆ A := by
    intro z hz
    change 0 < _ + _
    rw [(hid z hz).1, (hid z hz).2]
    omega
  have hbad := live_cond_failure_of_good_subset C.run.data.μ A C.run.good P.defined_measurable
    (live_good_spec C.run).1 P.defined_positive hsub (live_good_spec C.run).2.2
  refine live_bounded_mean (cond C.run.data.μ A) C.run.good (live_good_spec C.run).1
    (C.run.suppressionRatio P.base P.press P.baseline.first.d P.a P.D) P.integrable_ratio
    (fun z ↦ ?_) ?_ hbad ?_
  · unfold LiveData.suppressionRatio
    have h1 : 0 ≤ (C.run.pressesIn P.base P.press (Icc P.a (P.a + P.D)) z : ℝ) :=
      Nat.cast_nonneg _
    have h2 : 0 ≤ (C.run.pressesIn P.base P.press (Ico P.baseline.first.d P.a) z : ℝ) :=
      Nat.cast_nonneg _
    exact ⟨div_nonneg h1 (add_nonneg h1 h2), div_le_one_of_le₀ (by linarith) (add_nonneg h1 h2)⟩
  · have h1 : 0 ≤ (P.lightCount : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ ((P.baseCount + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨div_nonneg h1 (add_nonneg h1 h2), div_le_one_of_le₀ (by linarith) (add_nonneg h1 h2)⟩
  · intro z hz
    simp only [LiveData.suppressionRatio, (hid z hz).1, (hid z hz).2, ratio]

/-- For any case of noise. At the constant case this theorem is
`result_02_16_clause_3_order`. -/
theorem result_02_16_clause_3_order_general (CC CS : NoiseFrozen Ω N n T Λ J 𝒩)
    (compound : PressTest CC.run) (single : PressTest CS.run)
    (compoundFailure : CC.run.control.failure < 1) (singleFailure : CS.run.control.failure < 1)
    (sourceRatioMargin : CS.run.control.failure / (1 - CS.run.control.failure) +
      CC.run.control.failure / (1 - CC.run.control.failure) <
        (compound.lightCount : ℝ) / ((compound.lightCount : ℝ) +
          ((compound.baseCount + 1 : ℕ) : ℝ)) -
        (single.lightCount : ℝ) / ((single.lightCount : ℝ) + ((single.baseCount + 1 : ℕ) : ℝ))) :
    (∫ z, CS.run.suppressionRatio single.base single.press single.baseline.first.d single.a
        single.D z ∂(cond CS.run.data.μ (pressDefined CS.run single.base single.press
          single.baseline.first.d single.a single.D))) <
      ∫ z, CC.run.suppressionRatio compound.base compound.press compound.baseline.first.d
        compound.a compound.D z ∂(cond CC.run.data.μ (pressDefined CC.run compound.base
          compound.press compound.baseline.first.d compound.a compound.D)) := by
  have hc := (result_02_16_clause_3_general CC compound).2.1
  have hs := (result_02_16_clause_3_general CS single).2.2
  have ec : 0 ≤ CC.run.control.failure :=
    measureReal_nonneg.trans (live_good_spec CC.run).2.2
  have es : 0 ≤ CS.run.control.failure :=
    measureReal_nonneg.trans (live_good_spec CS.run).2.2
  have bc : CC.run.control.failure ≤ CC.run.control.failure / (1 - CC.run.control.failure) :=
    (le_div_iff₀ (sub_pos.mpr compoundFailure)).mpr
      (by nlinarith [sq_nonneg CC.run.control.failure])
  have bs : CS.run.control.failure ≤ CS.run.control.failure / (1 - CS.run.control.failure) :=
    (le_div_iff₀ (sub_pos.mpr singleFailure)).mpr
      (by nlinarith [sq_nonneg CS.run.control.failure])
  linarith

end
end MindFormal
