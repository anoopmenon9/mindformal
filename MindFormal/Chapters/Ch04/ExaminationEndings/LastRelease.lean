import MindFormal.Run.NativeHeldFocus
import MindFormal.Run.SupportRecords
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false

/-! Finite release calculation for 04.34, EW1.3/EW1.12. These are local
assembly lemmas, not existential examples. Score margins are hypotheses here;
an example must derive them from its complete own-noise equations. -/
namespace MindFormal.ExaminationEndings
noncomputable section
open Set
open scoped NNReal

/-- The last half-open pulse expiry, including activity arbitrarily close
to its left. A late exclusion bound alone does not establish this predicate. -/
def LastPulseExpiry {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (H : ℝ) (i : Fin N) (a : ℝ) : Prop :=
  (∀ t ∈ Icc a H, G.pulse t i = 0) ∧
  ∀ s ∈ Ico (0 : ℝ) a, ∃ t ∈ Ico s a, G.pulse t i ≠ 0

/-- Derive the finite prefix from guards at its actual releases. No
records or pulse modes are supplied. P: S,i,K,H,pause. E: complete
qualification and unique-winner margins at every preceding release. -/
theorem prefix_of_release_margins {N : ℕ}
    {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (i : Fin N) (K : ℕ)
    (hH : (K : ℝ) * pause ≤ H)
    (hm : ∀ k < K, 0 ≤ guard ((k : ℝ) * pause) i ∧
      ∀ j, j ≠ i → guard ((k : ℝ) * pause) j < 0) :
    ∀ k < K, (S.search k).event = some ((k : ℝ) * pause, i) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hr : S.release k = (k : ℝ) * pause := by
      cases k with
      | zero => simpa using S.initial_release
      | succ l =>
        rw [S.next_release l _ _ (ih l (Nat.lt_succ_self l) (by omega))]
        push_cast
        ring
    have hkH : (k : ℝ) * pause ≤ H :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le)
        S.positive_pause.le).trans hH
    obtain ⟨t, ht, he⟩ := native_first_certificate (S.search k) i
      hr.le hkH
      (fun t hrt htl _ ↦ False.elim (not_lt_of_ge (hr ▸ hrt) htl))
      (hm k hk).1 (fun t ht j hj hq ↦ by
        have ht0 : t = (k : ℝ) * pause := le_antisymm ht.2 ht.1
        subst t
        exact False.elim (not_lt_of_ge hq ((hm k hk).2 j hj)))
    have ht0 : t = (k : ℝ) * pause := le_antisymm ht.2 ht.1
    simpa only [ht0] using he

/-- All earlier releases are proved first. The next search is then
genuinely empty, so terminality excludes every later search. -/
theorem terminal_of_release_margins {N : ℕ}
    {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (i : Fin N) (K : ℕ)
    (hH : (K : ℝ) * pause ≤ H)
    (hm : ∀ k < K, 0 ≤ guard ((k : ℝ) * pause) i ∧
      ∀ j, j ≠ i → guard ((k : ℝ) * pause) j < 0)
    (hq : ∀ t ∈ Icc ((K : ℝ) * pause) H, ∀ j, guard t j < 0) :
    ∀ k, K ≤ k → (S.search k).event = none := by
  have hp := prefix_of_release_margins S i K hH hm
  have hr : S.release K = (K : ℝ) * pause := by
    cases K with
    | zero => simpa using S.initial_release
    | succ l =>
      rw [S.next_release l _ _ (hp l (Nat.lt_succ_self l))]
      push_cast
      ring
  have he : (S.search K).event = none :=
    native_deferral_certificate (S.search K) (by simpa only [hr] using hq)
  exact fun k hk ↦ native_terminal_after S K k hk he

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The native pulse has an actual last expiry K*rho. Its entire prefix
is derived from score margins and its entire tail from attained guards and
terminality. This also proves the left-cofinal condition, not just exclusion.
All complete-state dynamics remain in G; this lemma constructs no mind. -/
theorem last_expiry_of_release_margins
    (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (i : Fin N) (K : ℕ)
    (hK : 0 < K) (hH : (K : ℝ) * G.pause true ≤ H)
    (hm : ∀ k < K,
      0 ≤ G.reads.guards true (G.realPath ((k : ℝ) * G.pause true)) i ∧
      ∀ j, j ≠ i →
        G.reads.guards true (G.realPath ((k : ℝ) * G.pause true)) j < 0)
    (hq : ∀ t ∈ Icc ((K : ℝ) * G.pause true) (H : ℝ), ∀ j,
      G.reads.guards true (G.realPath t) j < 0) :
    LastPulseExpiry G H i ((K : ℝ) * G.pause true) := by
  let S := G.native H true
  have hp := prefix_of_release_margins S i K hH hm
  have hz := terminal_of_release_margins S i K hH hm hq
  have ha : 0 < (K : ℝ) * G.pause true :=
    mul_pos (by exact_mod_cast hK) S.positive_pause
  constructor
  · intro t ht
    rw [physicalGlobal_native_focus_field G H t ⟨ha.le.trans ht.1, ht.2⟩ i]
    unfold nativeFocusPulse
    apply ite_eq_right
    rintro ⟨k, s, he, hst, hts⟩
    by_cases hk : k < K
    · have hs := congrArg Prod.fst (Option.some.inj ((hp k hk).symm.trans he))
      have hkp : ((k : ℝ) + 1) * G.pause true ≤ (K : ℝ) * G.pause true :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) S.positive_pause.le
      dsimp at hs
      nlinarith [ht.1]
    · rw [hz k (Nat.le_of_not_gt hk)] at he
      cases he
  · intro s hs
    refine ⟨s, ⟨le_rfl, hs.2⟩, ?_⟩
    rw [physicalGlobal_native_focus_field G H s ⟨hs.1, hs.2.le.trans hH⟩ i]
    have he := native_schedule_held_pulse S i hp hs.1 hs.2
    have hi := congrFun he i
    simp only [heldMode] at hi
    rw [hi]
    exact one_ne_zero

end
end MindFormal.ExaminationEndings
