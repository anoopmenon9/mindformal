import MindFormal.Example.A695LearningValue.LargeNoisePrefix

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ProbabilityTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_guard (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (t : ℝ) (i : Fin 2) :
    (actual eps heps winner a G hG ω).reads.guards true
      ((actual eps heps winner a G hG ω).realPath t) i =
        mindActivity ((actual eps heps winner a G hG ω).state t) i := by
  have hr : (actual eps heps winner a G hG ω).reads =
      (ValueWitnesses.NeutralFocus.mind eps).reads := rfl
  rw [hr]
  simp [PhysicalNativeReads.guards,physicalReadState,ValueWitnesses.NeutralFocus.mind,
    ValueWitnesses.NeutralFocus.data,RationalMind.toInstance,RationalMind.readMap,
    linearRead_apply,mindActivity,PhysicalGlobalData.state]

theorem actual_score (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (t : ℝ) (i : Fin 2) :
    (actual eps heps winner a G hG ω).reads.scores true
      ((actual eps heps winner a G hG ω).realPath t) i =
        mindActivity ((actual eps heps winner a G hG ω).state t) i := by
  have hr : (actual eps heps winner a G hG ω).reads =
      (ValueWitnesses.NeutralFocus.mind eps).reads := rfl
  rw [hr]
  simp [PhysicalNativeReads.scores,physicalReadState,ValueWitnesses.NeutralFocus.mind,
    ValueWitnesses.NeutralFocus.data,RationalMind.toInstance,RationalMind.readMap,
    linearRead_apply,mindActivity,PhysicalGlobalData.state]

/-- A strict reference score lead survives the computed error. Each
prefix corridor is invoked only after all its earlier pulses are proved. -/
theorem noisy_focus_held (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a H : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (noiseData eps heps winner a G hG).Good ω)
    {δ dw : ℝ} (hδ : 0 ≤ δ) (hdw : 0 ≤ dw) (hδsmall : δ ≤ 2 / 25)
    (hdriver : ∀ t : ℝ≥0, t ≤ H → ‖(actual eps heps winner a G hG ω).driver t‖ ≤ dw)
    (hclose : corridorError winner a H δ dw < δ) :
    ∀ m : ℕ, (m:ℝ)*releaseTime ≤ H →
      (((actual eps heps winner a G hG ω).native H true).search m).event =
        some ((m:ℝ)*releaseTime,winner) := by
  let D := actual eps heps winner a G hG ω
  let S := D.native H true
  have herr : corridorError winner a H δ dw < 2/25 := hclose.trans_le hδsmall
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm0 : m=0
    · subst m
      simpa only [Nat.cast_zero,zero_mul] using
        actual_first_focus eps heps winner a G hG ω hzero H
    have hm0' : 0 ≤ (m:ℝ)*releaseTime := mul_nonneg (Nat.cast_nonneg m) releaseTime_pos.le
    have hprev : ∀ k < m, (S.search k).event = some ((k:ℝ)*releaseTime,winner) := by
      intro k hk
      exact ih k hk ((mul_le_mul_of_nonneg_right
        (by exact_mod_cast hk.le : (k:ℝ) ≤ m) releaseTime_pos.le).trans hm)
    have hp : ∀ s ∈ Ioo 0 ((m:ℝ)*releaseTime), D.pulse s =
        fun i ↦ if i=winner then 1 else 0 := by
      intro s hs
      funext i
      rw [physicalGlobal_native_focus_field D H s ⟨hs.1.le,hs.2.le.trans hm⟩]
      have hh := congrFun (native_schedule_held_pulse S winner hprev hs.1.le hs.2) i
      simpa only [heldMode,Option.some.injEq,eq_comm] using hh
    have hc := prefix_close eps heps winner a H ha hzero G hG ω hg hδ hdw hdriver hclose
      (b := ⟨(m:ℝ)*releaseTime,hm0'⟩) hm hp ((m:ℝ)*releaseTime) ⟨hm0',le_rfl⟩
    have he (i : Fin 2) :
        |mindActivity (D.state ((m:ℝ)*releaseTime)) i-
          x 1 winner a i ((m:ℝ)*releaseTime)| ≤ corridorError winner a H δ dw := by
      exact (norm_le_pi_norm
        (D.state ((m:ℝ)*releaseTime)-(R 1 winner a).state ((m:ℝ)*releaseTime))
        (.inr (.inl i))).trans hc
    have hlead (j : Fin 2) (hj : j ≠ winner) :
        mindActivity (D.state ((m:ℝ)*releaseTime)) j <
          mindActivity (D.state ((m:ℝ)*releaseTime)) winner := by
      have hr := release_lead 1 winner a ha hzero j hj H m (by omega) hm (by
        intro k hk
        exact focus_held 1 winner a ha hzero H k ((mul_le_mul_of_nonneg_right
          (by exact_mod_cast hk.le : (k:ℝ) ≤ m) releaseTime_pos.le).trans hm))
      have hw := abs_le.mp (he winner)
      have hj' := abs_le.mp (he j)
      linarith
    have hrel : S.release m = (m:ℝ)*releaseTime := by
      cases m with
      | zero => contradiction
      | succ k =>
        rw [S.next_release k _ _ (hprev k (Nat.lt_succ_self k))]
        change (k:ℝ)*releaseTime+releaseTime = ((k+1:ℕ):ℝ)*releaseTime
        push_cast
        ring
    apply (native_event_iff (S.search m) winner).mpr
    refine ⟨hrel.le,hm,?_,?_,?_,?_⟩
    · rw [actual_guard]
      exact (D.realPath _).property.1 winner
    · intro s hs hslt
      rw [hrel] at hs
      exact False.elim ((not_lt_of_ge hs) hslt)
    · intro j _
      rw [actual_score,actual_score]
      by_cases hj : j=winner
      · subst j
        exact le_rfl
      · exact (hlead j hj).le
    · intro j _ heq
      by_cases hj : j=winner
      · subst j
        exact le_rfl
      · rw [actual_score,actual_score] at heq
        exact False.elim ((ne_of_lt (hlead j hj)) heq)

theorem noisy_full_close (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a H : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (noiseData eps heps winner a G hG).Good ω)
    {δ dw : ℝ} (hδ : 0 ≤ δ) (hdw : 0 ≤ dw) (hδsmall : δ ≤ 2 / 25)
    (hdriver : ∀ t : ℝ≥0, t ≤ H → ‖(actual eps heps winner a G hG ω).driver t‖ ≤ dw)
    (hclose : corridorError winner a H δ dw < δ) :
    ∀ t ∈ Icc 0 (H:ℝ),
      ‖(actual eps heps winner a G hG ω).state t-(R 1 winner a).state t‖ ≤
        corridorError winner a H δ dw := by
  have hheld := noisy_focus_held eps heps winner a H ha hzero G hG ω hg
    hδ hdw hδsmall hdriver hclose
  apply prefix_close eps heps winner a H ha hzero G hG ω hg hδ hdw hdriver hclose le_rfl
  intro s hs
  let D := actual eps heps winner a G hG ω
  let S := D.native H true
  let m := ⌊(H:ℝ)/releaseTime⌋₊+1
  have htm : (H:ℝ) < (m:ℝ)*releaseTime := by
    have hh := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((H:ℝ)/releaseTime))
      releaseTime_pos
    rw [div_mul_cancel₀ _ releaseTime_pos.ne'] at hh
    simpa only [m,Nat.cast_add,Nat.cast_one] using hh
  have hprev : ∀ k < m, (S.search k).event = some ((k:ℝ)*releaseTime,winner) := by
    intro k hk
    apply hheld k
    have hkf : k ≤ ⌊(H:ℝ)/releaseTime⌋₊ := by dsimp [m] at hk; omega
    have hh : (k:ℝ) ≤ (H:ℝ)/releaseTime :=
      (Nat.cast_le.mpr hkf).trans (Nat.floor_le (div_nonneg H.coe_nonneg releaseTime_pos.le))
    simpa only [div_mul_cancel₀ _ releaseTime_pos.ne'] using
      mul_le_mul_of_nonneg_right hh releaseTime_pos.le
  funext i
  rw [physicalGlobal_native_focus_field D H s ⟨hs.1.le,hs.2.le⟩]
  have hh := congrFun (native_schedule_held_pulse S winner hprev hs.1.le (hs.2.trans htm)) i
  simpa only [heldMode,Option.some.injEq,eq_comm] using hh

end
end MindFormal.A695LearningValue.Large
