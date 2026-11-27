import MindFormal.Example.A617Transaction.Native
set_option linter.style.header false

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal

theorem release_calendar {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (hpause : pause = 1) (i : Fin N)
    (hw : ∀ t : ℝ, 0 ≤ t → 0 ≤ guard t i ∧
      (∀ j, 0 ≤ guard t j → score t j ≤ score t i) ∧
      (∀ j, 0 ≤ guard t j → score t j = score t i → i ≤ j)) :
    ∀ k : ℕ, (k : ℝ) ≤ H → S.release k = k ∧
      (S.search k).event = some ((k : ℝ),i) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [Nat.cast_zero] at hk
    refine ⟨by simpa only [Nat.cast_zero] using S.initial_release, ?_⟩
    have he := (native_release_iff (S.search 0) (S.initial_release.trans_le hk) i).mpr
      (by simpa only [S.initial_release] using hw 0 le_rfl)
    simpa only [S.initial_release, Nat.cast_zero] using he
  | succ k ih =>
    intro hk
    have hp := ih (by exact le_trans (by exact_mod_cast Nat.le_succ k) hk)
    have hr : S.release (k+1) = (k+1:ℕ) := by
      rw [S.next_release k k i hp.2]
      simp [hpause]
    refine ⟨hr, ?_⟩
    have he := (native_release_iff (S.search (k+1)) (hr.trans_le hk) i).mpr
      (by rw [hr]; exact hw _ (Nat.cast_nonneg _))
    simpa only [hr] using he

theorem focus_winner {ε : ℝ} (R : PhysicalGlobalData 3 2 Unit (Fin 2))
    (hread : R.reads = (mind ε).reads) (t : ℝ) :
    0 ≤ R.reads.guards true (R.realPath t) 0 ∧
    (∀ j, 0 ≤ R.reads.guards true (R.realPath t) j →
      R.reads.scores true (R.realPath t) j ≤ R.reads.scores true (R.realPath t) 0) ∧
    (∀ j, 0 ≤ R.reads.guards true (R.realPath t) j →
      R.reads.scores true (R.realPath t) j = R.reads.scores true (R.realPath t) 0 →
        (0 : Fin 3) ≤ j) := by
  refine ⟨?_, ?_, fun j _ _ ↦ Fin.zero_le j⟩
  · simp only [hread, PhysicalNativeReads.guards, ContinuousMap.coe_mk, ite_true,
      mind, RationalMind.toInstance, base]
    simpa using le_min ((R.realPath t).property.1 0) (zero_le_one : (0:ℝ) ≤ 1)
  · intro j _
    simp [hread, PhysicalNativeReads.scores, mind]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_calendar {ε : ℝ} (hε : 0 < ε) (G : EquationGround Ω (Fin 5))
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ k : ℕ,
      (run hε G hG ω).event true k = some ((k : ℝ),0) ∧
      (run hε G hG ω).event false k = some ((k : ℝ),1) := by
  filter_upwards [realized_symmetry hε G hG] with ω hs k
  let R := run hε G hG ω
  have hp (c : Bool) : R.pause c = 1 := by
    change ((1 : ℚ) : ℝ) = 1
    norm_num
  have he (c : Bool) : ((R.native (k:ℝ) c).search k).event =
      some ((k:ℝ),if c then (0 : Fin 3) else 1) := by
    cases c
    · exact (release_calendar (R.native k false) (hp false) 1
        (fun t ht ↦ action_winner R rfl (hs t ht)) k le_rfl).2
    · exact (release_calendar (R.native k true) (hp true) 0
        (fun t _ ↦ focus_winner R rfl t) k le_rfl).2
  have hg (c : Bool) : R.event c k =
      some ((k:ℝ),if c then (0 : Fin 3) else 1) := by
    have h := he c
    have hn := physicalGlobal_native_event R (k : ℝ≥0) c k
    have hn' : ((R.native (k : ℝ) c).search k).event = R.finiteEvent k c k := by
      convert hn using 1
      norm_cast
    rw [hn', physicalGlobal_event_eq R (k : ℝ≥0) c k] at h
    exact ((censorNativeEvent_some _ _ _).mp h).1
  exact ⟨hg true,hg false⟩

theorem excluded_quote_probability {ε : ℝ} (hε : 0 < ε)
    (G : EquationGround Ω (Fin 5)) (hG : CompletedEquationGround G) :
    G.μ {ω | ∃ k t, (run hε G hG ω).event false k = some (t,2)} = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [actual_calendar hε G hG] with ω hω
  rintro ⟨k,t,he⟩
  have h := (hω k).2.symm.trans he
  have hi := congrArg Prod.snd (Option.some.inj h)
  norm_num at hi

end
end MindFormal.A617Transaction.Symmetric
