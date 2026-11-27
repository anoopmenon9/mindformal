/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.PhysicalGlobalNative
import MindFormal.Equations.NativePriority
set_option linter.style.header false

/-! Paper 2, attention timing: the native release and reselection clock, with its survival and
qualification branches. Everything here is pathwise and holds for any guards and scores of a
native schedule, hence for the focus schedule of every complete run. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set
open scoped NNReal ENNReal

section Schedule

variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}

/-- A recorded event is a qualifying winner of its open race: (1) at the event. -/
theorem wins_of_event (S : NativeSchedule g f H ρ) {k : ℕ} {t : ℝ} {i : Fin N}
    (h : (S.search k).event = some (t, i)) : NativeWinner (g t) (f t) i :=
  ⟨((S.search k).attained t i h).2.2, (S.search k).maximal t i h, (S.search k).priority t i h⟩

/-- If some content qualifies at an open release no later than the horizon, the race is decided
at that release, by its qualifying winner. -/
theorem event_of_qualified (S : NativeSchedule g f H ρ) {k : ℕ} {j : Fin N}
    (hH : S.release k ≤ H) (hq : 0 ≤ g (S.release k) j) :
    ∃ l, (S.search k).event = some (S.release k, l) ∧
      NativeWinner (g (S.release k)) (f (S.release k)) l := by
  cases he : (S.search k).event with
  | none => exact absurd hq (not_le.mpr ((S.search k).deferred he _ ⟨le_rfl, hH⟩ j))
  | some p =>
    obtain ⟨t, l⟩ := p
    have ha := (S.search k).attained t l he
    have ht : t = S.release k := by
      by_contra hne
      have hlt : S.release k < t := lt_of_le_of_ne ha.1 (Ne.symm hne)
      exact absurd hq (not_le.mpr ((S.search k).earliest t l he _ le_rfl hlt j))
    subst ht
    exact ⟨l, rfl, wins_of_event S he⟩

/-- (1) at an open release selects exactly that content at that release. -/
theorem event_of_wins (S : NativeSchedule g f H ρ) {k : ℕ} {i : Fin N}
    (hH : S.release k ≤ H) (hw : NativeWinner (g (S.release k)) (f (S.release k)) i) :
    (S.search k).event = some (S.release k, i) := by
  obtain ⟨l, he, hl⟩ := event_of_qualified S hH hw.1
  rw [he, nativeWinner_unique hl hw]

/-- (1) at a release `r` selects exactly that content at `r`. -/
theorem event_of_wins_at (S : NativeSchedule g f H ρ) {k : ℕ} {r : ℝ} {i : Fin N}
    (hr : S.release k = r) (hH : r ≤ H) (hw : NativeWinner (g r) (f r) i) :
    (S.search k).event = some (r, i) := by
  rw [event_of_wins S (k := k) (hr ▸ hH) (hr ▸ hw), hr]

/-- If nothing qualifies at an open release, its event (if any) is strictly later: IV waits. -/
theorem event_later_of_unqualified (S : NativeSchedule g f H ρ) {k : ℕ}
    (hq : ∀ j, g (S.release k) j < 0) {s : ℝ} {l : Fin N}
    (he : (S.search k).event = some (s, l)) : S.release k < s := by
  have ha := (S.search k).attained s l he
  rcases eq_or_lt_of_le ha.1 with h | h
  · exact absurd ha.2.2 (not_le.mpr (h ▸ hq l))
  · exact h

/-- Deferral is terminal: after an empty slot every later slot is empty. -/
theorem event_none_of_le (S : NativeSchedule g f H ρ) {m : ℕ}
    (hm : (S.search m).event = none) : ∀ n, m ≤ n → (S.search n).event = none := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hm
  | succ n _ ih => exact S.terminal n ih

/-- The reselection clock: from a selection of `i` at `t`, while (1) holds for `i` at each
release `t + ℓρ` within the horizon, IV reselects `i` exactly there. -/
theorem reselect (S : NativeSchedule g f H ρ) {k : ℕ} {t : ℝ} {i : Fin N}
    (hk : (S.search k).event = some (t, i)) :
    ∀ m : ℕ, (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ m → t + ℓ * ρ ≤ H ∧
        NativeWinner (g (t + ℓ * ρ)) (f (t + ℓ * ρ)) i) →
      (S.search (k + m)).event = some (t + m * ρ, i)
  | 0, _ => by simpa using hk
  | m + 1, hw => by
    have ih := reselect S hk m (fun ℓ h1 h2 ↦ hw ℓ h1 (h2.trans (Nat.le_succ m)))
    have hr : S.release (k + (m + 1)) = t + ((m + 1 : ℕ) : ℝ) * ρ := by
      rw [← add_assoc, S.next_release (k + m) _ _ ih]
      push_cast
      ring
    obtain ⟨hH, hW⟩ := hw (m + 1) (by omega) le_rfl
    rw [← hr] at hH hW ⊢
    exact event_of_wins S hH hW

/-- The release that follows `m` reselections. -/
theorem release_after (S : NativeSchedule g f H ρ) {k : ℕ} {t : ℝ} {i : Fin N}
    (hk : (S.search k).event = some (t, i)) (m : ℕ)
    (hw : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ m → t + ℓ * ρ ≤ H ∧
      NativeWinner (g (t + ℓ * ρ)) (f (t + ℓ * ρ)) i) :
    S.release (k + (m + 1)) = t + ((m + 1 : ℕ) : ℝ) * ρ := by
  rw [← add_assoc, S.next_release (k + m) _ _ (reselect S hk m hw)]
  push_cast
  ring

/-- The first failed release `M`: its slot opens at `t + Mρ`; if any content qualifies there a
different content is selected at once (the switch time equals the dwell); otherwise the next
event is strictly later; in no case is `i` selected at `t + Mρ`. -/
theorem first_failure (S : NativeSchedule g f H ρ) {k : ℕ} {t : ℝ} {i : Fin N}
    (hk : (S.search k).event = some (t, i)) {M : ℕ} (hM : 1 ≤ M) (hMH : t + M * ρ ≤ H)
    (hw : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < M → NativeWinner (g (t + ℓ * ρ)) (f (t + ℓ * ρ)) i)
    (hf : ¬ NativeWinner (g (t + M * ρ)) (f (t + M * ρ)) i) :
    S.release (k + M) = t + M * ρ ∧
    (∀ s l, (S.search (k + M)).event = some (s, l) →
      t + M * ρ < s ∨ (s = t + M * ρ ∧ l ≠ i ∧
        NativeWinner (g (t + M * ρ)) (f (t + M * ρ)) l)) ∧
    ((∃ j, 0 ≤ g (t + M * ρ) j) → ∃ l, l ≠ i ∧
      (S.search (k + M)).event = some (t + M * ρ, l) ∧
        NativeWinner (g (t + M * ρ)) (f (t + M * ρ)) l) ∧
    ((∀ j, g (t + M * ρ) j < 0) → ∀ s l, (S.search (k + M)).event = some (s, l) →
      t + M * ρ < s) := by
  have hρ := S.positive_pause
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hw' : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ M' → t + ℓ * ρ ≤ H ∧
      NativeWinner (g (t + ℓ * ρ)) (f (t + ℓ * ρ)) i := by
    intro ℓ h1 h2
    refine ⟨le_trans ?_ hMH, hw ℓ h1 (by omega)⟩
    have : (ℓ : ℝ) ≤ ((M' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ ≤ M' + 1)
    nlinarith
  have hr := release_after S hk M' hw'
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro s l he
    have ha := (S.search (k + (M' + 1))).attained s l he
    rw [hr] at ha
    rcases eq_or_lt_of_le ha.1 with h | h
    · subst h
      have hwl := wins_of_event S he
      refine Or.inr ⟨rfl, fun hli ↦ hf (hli ▸ hwl), hwl⟩
    · exact Or.inl h
  · rintro ⟨j, hj⟩
    rw [← hr] at hj hMH ⊢
    obtain ⟨l, he, hl⟩ := event_of_qualified S hMH hj
    refine ⟨l, fun hli ↦ hf (by rw [← hr]; exact hli ▸ hl), he, hl⟩
  · intro hq s l he
    have := event_later_of_unqualified S (k := k + (M' + 1)) (by rw [hr]; exact hq) he
    rwa [hr] at this

/-- Every selection before slot `k` ends its pulse by the time of slot `k`. -/
theorem before_ends (S : NativeSchedule g f H ρ) {k n : ℕ} {t s : ℝ} {i l : Fin N}
    (hk : (S.search k).event = some (t, i)) (hn : (S.search n).event = some (s, l))
    (hnk : n < k) : s + ρ ≤ t :=
  native_event_separated S hnk hn hk

/-- During the uninterrupted dwell the native pulse of `i` is on. -/
theorem pulse_on (S : NativeSchedule g f H ρ) {k : ℕ} {t : ℝ} {i : Fin N}
    (hk : (S.search k).event = some (t, i)) {u : ℝ} (htu : t ≤ u) (huH : u ≤ H)
    (hw : ∀ ℓ : ℕ, 1 ≤ ℓ → t + ℓ * ρ ≤ u → NativeWinner (g (t + ℓ * ρ)) (f (t + ℓ * ρ)) i) :
    nativeFocusPulse S u i = 1 := by
  have hρ := S.positive_pause
  set ℓ : ℕ := ⌊(u - t) / ρ⌋₊ with hℓ
  have hq : 0 ≤ (u - t) / ρ := div_nonneg (by linarith) hρ.le
  have h1 : (ℓ : ℝ) ≤ (u - t) / ρ := Nat.floor_le hq
  have h2 : (u - t) / ρ < ℓ + 1 := Nat.lt_floor_add_one _
  have hlo : t + ℓ * ρ ≤ u := by
    have := (le_div_iff₀ hρ).mp h1; linarith
  have hhi : u < t + ℓ * ρ + ρ := by
    have := (div_lt_iff₀ hρ).mp h2; linarith
  have hev := reselect S hk ℓ (fun ℓ' h1' h2' ↦ by
    have hle : t + ℓ' * ρ ≤ u := by
      have : (ℓ' : ℝ) ≤ ℓ := by exact_mod_cast h2'
      nlinarith
    exact ⟨hle.trans huH, hw ℓ' h1' hle⟩)
  unfold nativeFocusPulse
  split_ifs with h
  · rfl
  · exact absurd ⟨k + ℓ, t + ℓ * ρ, hev, hlo, hhi⟩ h

/-- At the first failed release the native pulse of `i` is off. -/
theorem pulse_off (S : NativeSchedule g f H ρ) {k : ℕ} {t : ℝ} {i : Fin N}
    (hk : (S.search k).event = some (t, i)) {M : ℕ} (hM : 1 ≤ M) (hMH : t + M * ρ ≤ H)
    (hw : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < M → NativeWinner (g (t + ℓ * ρ)) (f (t + ℓ * ρ)) i)
    (hf : ¬ NativeWinner (g (t + M * ρ)) (f (t + M * ρ)) i) :
    nativeFocusPulse S (t + M * ρ) i = 0 := by
  have hρ := S.positive_pause
  obtain ⟨_, hfail, -, -⟩ := first_failure S hk hM hMH hw hf
  unfold nativeFocusPulse
  split_ifs with hex
  swap
  · rfl
  exfalso
  obtain ⟨n, s, hn, hs1, hs2⟩ := hex
  rcases lt_trichotomy n k with hnk | rfl | hkn
  · have := before_ends S hk hn hnk
    nlinarith
  · rw [hk] at hn
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hn)
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  · obtain ⟨ℓ, rfl⟩ : ∃ ℓ, n = k + ℓ := ⟨n - k, by omega⟩
    rcases lt_trichotomy ℓ M with hℓ | rfl | hℓ
    · have hres : ∀ ℓ' : ℕ, 1 ≤ ℓ' → ℓ' ≤ ℓ → t + ℓ' * ρ ≤ H ∧
          NativeWinner (g (t + ℓ' * ρ)) (f (t + ℓ' * ρ)) i := by
        intro ℓ' h1 h2
        refine ⟨le_trans ?_ hMH, hw ℓ' h1 (by omega)⟩
        have : (ℓ' : ℝ) ≤ M := by exact_mod_cast (by omega : ℓ' ≤ M)
        nlinarith
      have hev := reselect S hk ℓ hres
      rw [hev] at hn
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hn)
      have : (ℓ : ℝ) + 1 ≤ M := by exact_mod_cast (by omega : ℓ + 1 ≤ M)
      nlinarith
    · rcases hfail s i hn with h | ⟨_, h, _⟩
      · linarith
      · exact h rfl
    · cases hM' : (S.search (k + M)).event with
      | none =>
        rw [event_none_of_le S hM' (k + ℓ) (by omega)] at hn
        exact absurd hn (by simp)
      | some p =>
        obtain ⟨s', l'⟩ := p
        have hsep := native_event_separated S (by omega : k + M < k + ℓ) hM' hn
        have hs' : t + M * ρ ≤ s' := by
          rcases hfail s' l' hM' with h | ⟨h, _⟩
          · exact h.le
          · exact h.ge
        linarith

/-- **The visit test (05.26's native premise).** A slot's event is the proposed visit `(t, w)`,
`t ≤ H`, exactly when the slot is open by `t`, `w` wins the race at `t` by (1), and no content
qualifies anywhere in `[release, t)`. With the next slot released `ρ` after each event, a proposed
sequence of visits is realized exactly when this holds visit by visit; the waiting condition is
vacuous at spacing `ρ`. -/
theorem event_iff (S : NativeSchedule g f H ρ) {n : ℕ} {t : ℝ} {w : Fin N} (htH : t ≤ H) :
    (S.search n).event = some (t, w) ↔
      S.release n ≤ t ∧ NativeWinner (g t) (f t) w ∧
        ∀ s, S.release n ≤ s → s < t → ∀ j, g s j < 0 := by
  constructor
  · intro he
    exact ⟨((S.search n).attained t w he).1, wins_of_event S he, (S.search n).earliest t w he⟩
  · rintro ⟨hr, hw, hq⟩
    cases he : (S.search n).event with
    | none => exact absurd hw.1 (not_le.mpr ((S.search n).deferred he t ⟨hr, htH⟩ w))
    | some p =>
      obtain ⟨t', l⟩ := p
      have ha := (S.search n).attained t' l he
      rcases lt_trichotomy t' t with hlt | rfl | hgt
      · exact absurd ha.2.2 (not_le.mpr (hq t' ha.1 hlt l))
      · rw [nativeWinner_unique (wins_of_event S he) hw]
      · exact absurd hw.1 (not_le.mpr ((S.search n).earliest t' l he t hr hgt w))

end Schedule


section Qualification

variable {N n : ℕ} {T Λ : Type*}

theorem focus_guard (R : PhysicalNativeReads N n T) (s : PhysicalState N n T Λ) (j : Fin N) :
    R.guards true s j = min (mindActivity s.val j - R.awarenessBar)
      (R.attention (physicalReadState j s) - R.attentionBar) := rfl

theorem focus_score (R : PhysicalNativeReads N n T) (s : PhysicalState N n T Λ) (j : Fin N) :
    R.scores true s j = R.attention (physicalReadState j s) := rfl

/-- **(1) as printed.** IV's open-race winner test (qualifying set, fixed priority) is exactly:
`i` is aware, its score reaches the threshold, it is at least every aware rival's score, and it
strictly exceeds every aware rival earlier in the fixed tie order. -/
theorem wins_iff_aware (R : PhysicalNativeReads N n T) (s : PhysicalState N n T Λ) (i : Fin N) :
    NativeWinner (R.guards true s) (R.scores true s) i ↔
      (R.awarenessBar ≤ mindActivity s.val i ∧
        R.attentionBar ≤ R.attention (physicalReadState i s) ∧
        (∀ j, R.awarenessBar ≤ mindActivity s.val j →
          R.attention (physicalReadState j s) ≤ R.attention (physicalReadState i s)) ∧
        (∀ j, R.awarenessBar ≤ mindActivity s.val j → j < i →
          R.attention (physicalReadState j s) < R.attention (physicalReadState i s))) := by
  simp only [NativeWinner, focus_guard, focus_score, le_min_iff, sub_nonneg]
  constructor
  · rintro ⟨⟨hx, hy⟩, hmax, hpri⟩
    have hle : ∀ j, R.awarenessBar ≤ mindActivity s.val j →
        R.attention (physicalReadState j s) ≤ R.attention (physicalReadState i s) := by
      intro j hj
      by_contra hlt
      rw [not_le] at hlt
      exact absurd (hmax j ⟨hj, hy.trans hlt.le⟩) (not_le.mpr hlt)
    refine ⟨hx, hy, hle, fun j hj hji ↦ ?_⟩
    rcases lt_or_eq_of_le (hle j hj) with h | h
    · exact h
    · exact absurd (hpri j ⟨hj, h ▸ hy⟩ h) (not_le.mpr hji)
  · rintro ⟨hx, hy, hle, hlt⟩
    refine ⟨⟨hx, hy⟩, fun j hj ↦ hle j hj.1, fun j hj he ↦ ?_⟩
    by_contra hji
    exact absurd he (ne_of_lt (hlt j hj.1 (not_le.mp hji)))

end Qualification

section Global

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The focus guards of a run along its actual path: `min(x − α, Y − ι)`. -/
abbrev focusGuard (G : PhysicalGlobalData N n T Λ) : ℝ → Fin N → ℝ :=
  fun t ↦ G.reads.guards true (G.realPath t)

/-- The focus scores `Y` of a run along its actual path. -/
abbrev focusScore (G : PhysicalGlobalData N n T Λ) : ℝ → Fin N → ℝ :=
  fun t ↦ G.reads.scores true (G.realPath t)

/-- (1) for `i` at the `m`-th release `t + mρ` after a selection at `t`. -/
def releaseWins (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N) (m : ℕ) : Prop :=
  NativeWinner (focusGuard G (t + m * G.pause true)) (focusScore G (t + m * G.pause true)) i

open Classical in
/-- (2) `N`: the first release at which `i` is no longer the qualifying winner; `⊤` if none. -/
def dwellCount (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N) : ℕ∞ :=
  if h : ∃ m, 1 ≤ m ∧ ¬ releaseWins G t i m then ((Nat.find h : ℕ) : ℕ∞) else ⊤

/-- The uninterrupted pulse duration from `t`: the first `s ≥ 0` at which i's native pulse is
off (`⊤` if it never is). -/
def pulseDwell (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : G.pulse (t + s) i = 0), (s : ℝ≥0∞)

/-- A global native event lies in every finite schedule whose horizon reaches it. -/
theorem native_of_event (G : PhysicalGlobalData N n T Λ) {c : Bool} {k : ℕ} {t : ℝ} {p : Fin N}
    (he : G.event c k = some (t, p)) {H : ℝ≥0} (ht : t ≤ H) :
    ((G.native H c).search k).event = some (t, p) := by
  rw [physicalGlobal_native_event, physicalGlobal_event_eq, he]
  simp [censorNativeEvent, ht]

/-- A finite schedule's event is a global native event. -/
theorem event_of_native (G : PhysicalGlobalData N n T Λ) {c : Bool} {k : ℕ} {t : ℝ} {p : Fin N}
    {H : ℝ≥0} (he : ((G.native H c).search k).event = some (t, p)) :
    G.event c k = some (t, p) := by
  rw [physicalGlobal_native_event, physicalGlobal_event_eq] at he
  exact ((censorNativeEvent_some _ _ _).mp he).1

theorem event_time_nonneg (G : PhysicalGlobalData N n T Λ) {c : Bool} {k : ℕ} {t : ℝ}
    {p : Fin N} (he : G.event c k = some (t, p)) : 0 ≤ t := by
  have h := native_of_event G he (H := t.toNNReal) (Real.le_coe_toNNReal t)
  have := ((G.native (t.toNNReal : ℝ) c).search k).attained t p h
  have h0 := native_event_time_lower (G.native (t.toNNReal : ℝ) c) k t p h
  have : (0 : ℝ) ≤ k * G.pause c := mul_nonneg (Nat.cast_nonneg k) (G.pause_pos c).le
  linarith

theorem dwellCount_spec (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N) :
    (dwellCount G t i = ⊤ ∧ ∀ m, 1 ≤ m → releaseWins G t i m) ∨
    ∃ M : ℕ, dwellCount G t i = M ∧ 1 ≤ M ∧ ¬ releaseWins G t i M ∧
      ∀ ℓ, 1 ≤ ℓ → ℓ < M → releaseWins G t i ℓ := by
  classical
  unfold dwellCount
  split_ifs with h
  · refine Or.inr ⟨Nat.find h, rfl, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
    intro ℓ h1 h2
    by_contra hn
    exact Nat.find_min h h2 ⟨h1, hn⟩
  · refine Or.inl ⟨rfl, fun m hm ↦ ?_⟩
    by_contra hw
    exact h ⟨m, hm, hw⟩

/-- The run's pulse at `u ≥ 0` is the pulse of its focus schedule on any horizon reaching `u`. -/
theorem pulse_eq (G : PhysicalGlobalData N n T Λ) {u : ℝ} (hu : 0 ≤ u) {H : ℝ≥0}
    (huH : u ≤ H) (i : Fin N) : G.pulse u i = nativeFocusPulse (G.native H true) u i :=
  physicalGlobal_native_focus_field G H u ⟨hu, huH⟩ i

/-- The reselection clock on the run: every release before the first failure reselects `i`. -/
theorem run_reselect (G : PhysicalGlobalData N n T Λ) {k : ℕ} {t : ℝ} {i : Fin N}
    (hk : G.event true k = some (t, i)) {m : ℕ} (hm : (m : ℕ∞) < dwellCount G t i) :
    G.event true (k + m) = some (t + m * G.pause true, i) := by
  have hρ := G.pause_pos true
  have ht := event_time_nonneg G hk
  have hwin : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ m → releaseWins G t i ℓ := by
    intro ℓ h1 h2
    rcases dwellCount_spec G t i with ⟨_, hw⟩ | ⟨M, hM, -, -, hw⟩
    · exact hw ℓ h1
    · rw [hM] at hm
      exact hw ℓ h1 (lt_of_le_of_lt h2 (by exact_mod_cast hm))
  set H : ℝ≥0 := (t + m * G.pause true).toNNReal
  have hH : t + m * G.pause true ≤ H := Real.le_coe_toNNReal _
  have hkH := native_of_event G hk (H := H) (by
    have : (0 : ℝ) ≤ m * G.pause true := by positivity
    linarith)
  apply event_of_native G (H := H)
  apply reselect (G.native H true) hkH m
  intro ℓ h1 h2
  refine ⟨le_trans ?_ hH, hwin ℓ h1 h2⟩
  have : (ℓ : ℝ) ≤ m := by exact_mod_cast h2
  nlinarith

/-- The pulse of `i` is on throughout `[t, t + ρN)`. -/
theorem run_pulse_on (G : PhysicalGlobalData N n T Λ) {k : ℕ} {t : ℝ} {i : Fin N}
    (hk : G.event true k = some (t, i)) {s : ℝ} (hs : 0 ≤ s)
    (hsN : ENNReal.ofReal s < ENNReal.ofReal (G.pause true) * dwellCount G t i) :
    G.pulse (t + s) i = 1 := by
  have hρ := G.pause_pos true
  have ht := event_time_nonneg G hk
  set H : ℝ≥0 := (t + s).toNNReal
  have hH : t + s ≤ H := Real.le_coe_toNNReal _
  rw [pulse_eq G (by linarith) hH]
  apply pulse_on (G.native H true) (native_of_event G hk (by linarith)) (by linarith) hH
  intro ℓ h1 hℓ
  rcases dwellCount_spec G t i with ⟨_, hw⟩ | ⟨M, hM, -, -, hw⟩
  · exact hw ℓ h1
  · apply hw ℓ h1
    rw [hM] at hsN
    have hsM : s < M * G.pause true := by
      rw [show (M : ℕ∞) = ((M : ℝ≥0∞)) from rfl] at hsN
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hρ.le,
        ENNReal.ofReal_lt_ofReal_iff'] at hsN
      linarith [hsN.1]
    have : (ℓ : ℝ) * G.pause true < M * G.pause true := by linarith
    exact_mod_cast (lt_of_mul_lt_mul_right this hρ.le)

/-- At a finite first failure `M` the pulse of `i` is off at `t + ρM`; if some content qualifies
there a different content is selected at that moment (the switch time equals the dwell), and
otherwise the next event, if any, is strictly later. -/
theorem run_failure (G : PhysicalGlobalData N n T Λ) {k : ℕ} {t : ℝ} {i : Fin N}
    (hk : G.event true k = some (t, i)) {M : ℕ} (hM : dwellCount G t i = M) :
    1 ≤ M ∧ G.pulse (t + M * G.pause true) i = 0 ∧
    ((∃ j, 0 ≤ focusGuard G (t + M * G.pause true) j) → ∃ l, l ≠ i ∧
      G.event true (k + M) = some (t + M * G.pause true, l) ∧
      NativeWinner (focusGuard G (t + M * G.pause true))
        (focusScore G (t + M * G.pause true)) l) ∧
    ((∀ j, focusGuard G (t + M * G.pause true) j < 0) → ∀ s l,
      G.event true (k + M) = some (s, l) → t + M * G.pause true < s) := by
  have hρ := G.pause_pos true
  have ht := event_time_nonneg G hk
  obtain ⟨M', hM', hM1, hf, hw⟩ : ∃ M' : ℕ, dwellCount G t i = M' ∧ 1 ≤ M' ∧
      ¬ releaseWins G t i M' ∧ ∀ ℓ, 1 ≤ ℓ → ℓ < M' → releaseWins G t i ℓ := by
    rcases dwellCount_spec G t i with ⟨h, _⟩ | h
    · rw [h] at hM; exact absurd hM (ENat.top_ne_natCast M)
    · exact h
  have hMM : M' = M := by rw [hM] at hM'; exact_mod_cast hM'.symm
  subst hMM
  set H : ℝ≥0 := (t + M' * G.pause true).toNNReal
  have hH : t + M' * G.pause true ≤ H := Real.le_coe_toNNReal _
  have hkH := native_of_event G hk (H := H) (by
    have : (0 : ℝ) ≤ M' * G.pause true := by positivity
    linarith)
  obtain ⟨-, -, hsw, hwait⟩ := first_failure (G.native H true) hkH hM1 hH hw hf
  refine ⟨hM1, ?_, ?_, ?_⟩
  · have h0 : 0 ≤ t + M' * G.pause true := by
      have : (0 : ℝ) ≤ M' * G.pause true := by positivity
      linarith
    rw [pulse_eq G h0 hH]
    exact pulse_off (G.native H true) hkH hM1 hH hw hf
  · intro hq
    obtain ⟨l, hl, he, hwl⟩ := hsw hq
    exact ⟨l, hl, event_of_native G he, hwl⟩
  · intro hq s l he
    by_cases hsH : s ≤ H
    · exact hwait hq s l (native_of_event G he hsH)
    · linarith [not_le.mp hsH]

/-- **(2): the exact native dwell.** From a native selection of `i` at `t`, the uninterrupted
pulse lasts exactly `ρN`, with `N` the first release at which `i` is no longer the qualifying
winner; `N = ⊤` gives an endless dwell. -/
theorem pulseDwell_eq (G : PhysicalGlobalData N n T Λ) {k : ℕ} {t : ℝ} {i : Fin N}
    (hk : G.event true k = some (t, i)) :
    pulseDwell G t i = ENNReal.ofReal (G.pause true) * dwellCount G t i := by
  have hρ := G.pause_pos true
  unfold pulseDwell
  rcases dwellCount_spec G t i with ⟨hN, -⟩ | ⟨M, hM, -, -, -⟩
  · rw [hN]
    have hne : ENNReal.ofReal (G.pause true) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    rw [show ((⊤ : ℕ∞) : ℝ≥0∞) = ⊤ from rfl, ENNReal.mul_top hne]
    refine iInf_eq_top.mpr fun s ↦ iInf_eq_top.mpr fun hs ↦ ?_
    have h1 := run_pulse_on G hk s.coe_nonneg (by
      rw [hN, show ((⊤ : ℕ∞) : ℝ≥0∞) = ⊤ from rfl, ENNReal.mul_top hne]
      exact ENNReal.ofReal_lt_top)
    rw [hs] at h1
    norm_num at h1
  · obtain ⟨-, hoff, -, -⟩ := run_failure G hk hM
    rw [hM]
    have hMρ : (0 : ℝ) ≤ M * G.pause true := by positivity
    set m : ℝ≥0 := ⟨M * G.pause true, hMρ⟩ with hm
    have heq : ENNReal.ofReal (G.pause true) * ((M : ℕ∞) : ℝ≥0∞) = (m : ℝ≥0∞) := by
      rw [show ((M : ℕ∞) : ℝ≥0∞) = (M : ℝ≥0∞) from rfl, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul hρ.le, mul_comm, ← ENNReal.ofReal_coe_nnreal]
      rfl
    rw [heq]
    apply le_antisymm
    · exact iInf₂_le m hoff
    · refine le_iInf₂ fun s hs ↦ ?_
      by_contra hlt
      rw [not_le] at hlt
      have hlt' : ENNReal.ofReal (s : ℝ) <
          ENNReal.ofReal (G.pause true) * ((M : ℕ∞) : ℝ≥0∞) := by
        rw [heq, ENNReal.ofReal_coe_nnreal]; exact hlt
      have h1 := run_pulse_on G hk s.coe_nonneg (by rw [hM]; exact hlt')
      rw [hs] at h1
      norm_num at h1

end Global

end
end MindFormal.A1029AttentionTiming
