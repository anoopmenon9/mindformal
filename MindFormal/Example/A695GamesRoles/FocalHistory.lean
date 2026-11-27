import MindFormal.Example.A695GamesRoles.PolicyRivals
import MindFormal.Example.A695GamesRoles.LearnerNative
import MindFormal.Run.A678NativeEncounter.Events

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair RetainedCalendar
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B : Sources → ℝ≥0 → Ω → ℝ}
    {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A:=Fin 2) (N:=fun _ ↦ 7) (n:=fun _ ↦ 2)
      (V:=fun _ ↦ Unit) (Λ:=fun _ ↦ Unit) hB)
    (G : SharpPath 7 2 Unit Unit) {K : ℕ} {epsilon : ℝ} {arm : Bool}
    (he : epsilon ∈ Ioc (0 : ℝ) 1) (hehalf : epsilon ≤ 1/2)
    (H : ℝ≥0) (hH : horizon epsilon ≤ H) (ω : Ω)
    (hmember : E.observed.member 0=mind 0 K epsilon he.1)
    (hstate : ∀ t ∈ Icc 0 (H:ℝ),G.state t=E.observed.path 0 t.toNNReal ω)
    (hrelease : (E.observed.release 0 ω false:ℝ)=0)
    (hd : G.data=nativeData 0 K epsilon he.1) (hs : G.state 0=start arm 0)
    (he6 : epsilon^6 ≤ tiny)
    (hn : ∀ t ∈ Icc 0 (H:ℝ),∀ c,|G.driver t.toNNReal c| ≤ tiny)
    (hW : ∀ t ∈ Icc 0 (H:ℝ),∀ i j,
      |mindRelation (G.state t) i j-mindRelation (focalStart arm) i j| ≤ tiny)
    (hv : ∀ t ∈ Icc 0 (H:ℝ),∀ i b,|mindValue (G.state t) i b ()| ≤ tiny)
    (hu : ∀ t ∈ Icc 0 (H:ℝ),∀ i,G.input t i ≤ 128)
    (hquery : ∀ t ∈ Icc 0 (H:ℝ),∀ i : Fin 7,i.val < 5 → G.input t i=queryDrive i)

include he hehalf in
lemma focal_upper_small : focalUpper epsilon ≤ 1 := by
  have hpow := pow_le_pow_left₀ he.1.le hehalf 3
  norm_num [focalUpper] at hpow ⊢
  linarith

include hmember hstate in
lemma focal_native_guard {t : ℝ} (ht : t ∈ Icc 0 (H:ℝ)) :
    E.observed.nativeGuard H ω 0 false t=
      (mind 0 K epsilon he.1).reads.guards false (physicalRetract (G.state t)) := by
  rw [A678NativeEncounter.guard_at E H ω 0 false ht,hmember,← hstate t ht]

include hmember hstate in
lemma focal_native_score {t : ℝ} (ht : t ∈ Icc 0 (H:ℝ)) :
    E.observed.nativeScore H ω 0 false t=
      (mind 0 K epsilon he.1).reads.scores false (physicalRetract (G.state t)) := by
  rw [A678NativeEncounter.score_at E H ω 0 false ht,hmember,← hstate t ht]

include hehalf hH hmember hstate hrelease hd hs he6 hn hW hv hu hquery in
/-- The four focal choices are derived from the native search. Later
choices occur at the actual preceding commitment plus the output pause. -/
theorem focal_native_four : ∃ t0 ∈ Icc (focalLower epsilon) (focalUpper epsilon),
    ∀ j < 4,(E.observed.records H ω 0 false).val.val j=
      (t0+freeTime epsilon j,Sum.inl (policyLabel arm)) := by
  have hp := period_gt he.1
  have hU := focal_upper_small he hehalf
  have hL : 0 ≤ focalLower epsilon := by
    exact div_nonneg (pow_pos he.1 3).le (by norm_num)
  have hLU : focalLower epsilon ≤ focalUpper epsilon := by
    dsimp [focalLower,focalUpper]
    nlinarith [pow_pos he.1 3]
  have hUH : focalUpper epsilon ≤ H := by
    dsimp [horizon,freeTime] at hH
    linarith
  have hguard := fun {t : ℝ} (ht : t ∈ Icc 0 (H:ℝ)) ↦
    focal_native_guard E G he H ω hmember hstate ht
  have hscore := fun {t : ℝ} (ht : t ∈ Icc 0 (H:ℝ)) ↦
    focal_native_score E G he H ω hmember hstate ht
  have hdom : ∀ t ∈ Icc (focalLower epsilon) (H:ℝ),∀ j,
      j ≠ policyLabel arm → 0 ≤ E.observed.nativeGuard H ω 0 false t j →
      0 ≤ E.observed.nativeGuard H ω 0 false t (policyLabel arm) ∧
        E.observed.nativeScore H ω 0 false t j <
          E.observed.nativeScore H ω 0 false t (policyLabel arm) := by
    intro t ht j hj hq
    have htH : t ∈ Icc 0 (H:ℝ) := ⟨hL.trans ht.1,ht.2⟩
    rw [hguard htH] at hq ⊢
    rw [hscore htH]
    exact policy_rival he.1 0 arm _ (G.physical t)
      (focal_dominates G he hd hs he6 hn hW hv hu hquery htH ht.1) j hj hq
  have hm : E.observed.RaceMargin H ω 0 false 0 (policyLabel arm)
      (focalLower epsilon) (focalUpper epsilon) := by
    refine ⟨?_,hUH,?_,?_,?_⟩
    · rw [A678NativeEncounter.release_zero,hrelease]
      exact hL.trans hLU
    · intro t ht htl j
      rw [A678NativeEncounter.release_zero,hrelease] at ht
      have htH : t ∈ Icc 0 (H:ℝ) := ⟨ht,htl.le.trans (hLU.trans hUH)⟩
      rw [hguard htH]
      exact focal_before G he hd hs hn hv htH htl j
    · rw [hguard ⟨hL.trans hLU,hUH⟩]
      exact focal_qualifies G he hd hs he6 hn hW hv hu hquery ⟨hL.trans hLU,hUH⟩ le_rfl
    · intro t ht
      exact hdom t ⟨ht.1,ht.2.trans hUH⟩
  obtain ⟨t0,ht0,hm0⟩ := hm.native_mark
  refine ⟨t0,ht0,?_⟩
  intro j hj
  induction j with
  | zero => simpa [freeTime] using hm0
  | succ j ih =>
    have hmj := ih (by omega)
    have ht0n : 0 ≤ t0 := hL.trans ht0.1
    have hj3 : (j:ℝ)+1 ≤ 3 := by exact_mod_cast (by omega : j+1 ≤ 3)
    have hr : E.observed.nativeRelease H ω 0 false (j+1)=t0+freeTime epsilon (j+1) := by
      rw [A678NativeEncounter.release_next E H ω 0 false j _ _ hmj,hmember]
      change t0+freeTime epsilon j+period epsilon=t0+freeTime epsilon (j+1)
      rw [freeTime_step]
      ring
    have htH : t0+freeTime epsilon (j+1) ∈ Icc 0 (H:ℝ) := by
      constructor
      · dsimp [freeTime]
        positivity
      · have hjp := mul_le_mul_of_nonneg_right hj3 (by linarith : 0 ≤ period epsilon)
        dsimp [horizon,freeTime] at hH ⊢
        simp only [Nat.cast_add,Nat.cast_one]
        linarith [ht0.2]
    have hafter : focalUpper epsilon ≤ t0+freeTime epsilon (j+1) := by
      have hjp : (1:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j))
      have hh := mul_le_mul_of_nonneg_right hjp (by linarith : 0 ≤ period epsilon)
      dsimp [freeTime]
      linarith
    have hmr : E.observed.RaceMargin H ω 0 false (j+1) (policyLabel arm)
        (t0+freeTime epsilon (j+1)) (t0+freeTime epsilon (j+1)) := by
      refine ⟨hr.le,htH.2,?_,?_,?_⟩
      · intro t ht htl
        rw [hr] at ht
        exact (not_lt_of_ge ht htl).elim
      · rw [hguard htH]
        exact focal_qualifies G he hd hs he6 hn hW hv hu hquery htH hafter
      · intro t ht
        have heq : t=t0+freeTime epsilon (j+1) := le_antisymm ht.2 ht.1
        subst t
        exact hdom _ ⟨hLU.trans hafter,htH.2⟩
    obtain ⟨t,ht,hm⟩ := hmr.native_mark
    have heq : t=t0+freeTime epsilon (j+1) := le_antisymm ht.2 ht.1
    simpa only [heq] using hm

end
end MindFormal.A695GamesRoles.Learner
