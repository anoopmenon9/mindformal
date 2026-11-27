/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.G01Push

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover.G01

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A771GlobalWellPosed
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {G : EquationGround Ω J} {I : EquationInstance N n T Λ J}
  (S : EquationStart G N n T Λ) (A : InstanceAdmission I)
  (hG : CompletedEquationGround G) (U : ConstructedWorld I G)

local instance : IsProbabilityMeasure G.μ := G.probability

omit [Fintype T] [Fintype Λ] in
private theorem carriedPathRecord_fresh (R : PhysicalNativeReads N n T)
    (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c) {H : ℝ} (hH : 0 ≤ H)
    (z : C(HorizonTime H, MindState (Fin N) n T Λ)) (c : Bool) :
    carriedPathRecord R pause hp (fun _ ↦ 0) hH z c = pathRecord R pause hp hH z c := by
  let g := fun t ↦ R.guards c ((retractPath z).IccExtend hH t)
  let v := fun t ↦ R.scores c ((retractPath z).IccExtend hH t)
  have hg : ∀ i, Continuous fun t ↦ g t i := by
    intro i
    dsimp [g]
    fun_prop
  let old := inheritedSchedule (H := H) g v 0 (hp c) hg
  let lifted : NativeSchedule g v H (pause c) :=
    { positive_pause := hp c
      release := fun k ↦ max (old.release k) (0 : ℝ≥0)
      initial_release := inheritedSearch_initial g v 0 (hp c) hg
      search := inheritedSearch g v 0 (hp c) hg
      next_release := fun _ _ _ h ↦ inheritedSearch_next g v 0 (hp c) hg h
      terminal := old.terminal }
  have he := native_schedule_events_unique lifted (pathSchedule R pause hp hH z c)
  apply Subtype.ext
  funext j
  rw [carriedPathRecord_val, pathRecord_val]
  exact congrArg (fun o : Option (ℝ × Fin N) ↦ match o with
    | none => emptyActionSlot (Fin N)
    | some p => (p.1, Sum.inl p.2)) (he j)

variable [G.filtration.IsRightContinuous]

/-- G01 starts with empty clock histories. At any later cut we retain both
actual records of this same process. -/
def observed : ObservedContinuation G.μ G.filtration Unit (fun _ ↦ N) (fun _ ↦ n)
    (fun _ ↦ T) (fun _ ↦ Λ) J where
  member _ := I
  pause_positive _ := A.pause_positive
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  path _ := path S A hG U
  adapted _ := adaptedPath S A hG U
  continuous _ := continuousPath S A hG U
  physical := (globalRun_physical S A hG U).mono fun _ h _ ↦ h
  push _ := push S A hG U
  push_adapted _ := push_adapted S A hG U
  push_continuous _ := push_continuous S A hG U
  input t ω _ := input S A hG U t ω
  input_progressive H := by
    let : MeasurableSpace (Iic H × Ω) :=
      (inferInstance : MeasurableSpace (Iic H)).prod (G.filtration H)
    exact (Measurable.of_eval fun _ : Unit ↦
      (input_progressive S A hG U H).measurable).stronglyMeasurable
  input_locallyBounded := by
    filter_upwards [input_locallyBounded S A hG U] with ω h H
    obtain ⟨M, hM⟩ := h H
    refine ⟨max 0 M, fun t ht ↦ (pi_norm_le_iff_of_nonneg (le_max_left _ _)).mpr ?_⟩
    exact fun _ ↦ (hM t ht).trans (le_max_right _ _)
  input_nonnegative t ω _ := input_nonnegative S A hG U t ω
  input_sensed t ω _ i :=
    U.off_sensed ω _ (records S A hG U ⌈t⌉₊ ω false).property t t.coe_nonneg i

theorem records_eq (H : ℝ≥0) (ω : Ω) (a : Unit) :
    (observed S A hG U).records H ω a = records S A hG U H ω := by
  funext c
  apply Subtype.ext
  exact carriedPathRecord_fresh I.reads I.pause A.pause_positive H.coe_nonneg
    (processPath (continuousPath S A hG U) H ω) c

theorem rawMode_eq (t : ℝ≥0) (ω : Ω) (a : Unit) :
    (observed S A hG U).rawMode t ω a = pulse S A hG U t ω := by
  funext i
  unfold ObservedContinuation.rawMode
  rw [records_eq]
  change max (if (t : ℝ) < 0 then 1 else 0) (pulse S A hG U t ω i) = _
  rw [ite_eq_right (not_lt.mpr t.coe_nonneg), max_eq_right]
  rcases pulse_binary S A hG U t ω i with hi | hi
  · exact (show pulse S A hG U t ω i = 0 from hi).ge
  · rw [show pulse S A hG U t ω i = 1 from hi]
    exact zero_le_one

def receipts : (observed S A hG U).CausalReceipts where
  emit t h ω _ := U.world t (h ()) ω
  progressive H := by
    let m : MeasurableSpace (Iic H × (ActionHistories Unit (fun _ ↦ N) × Ω)) :=
      (inferInstance : MeasurableSpace (Iic H)).prod
        ((inferInstance : MeasurableSpace (ActionHistories Unit (fun _ ↦ N))).prod
          (G.filtration H))
    have hmap : @Measurable _ _ m
        ((inferInstance : MeasurableSpace (Iic H ×
          {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})).prod (G.filtration H))
        (fun p ↦ ((p.1, p.2.1 ()), p.2.2)) := by
      let : MeasurableSpace Ω := G.filtration H
      exact (measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd.fst)).prodMk
        measurable_snd.snd
    have hm := (U.causal.history_progressive H).comp hmap
    let : MeasurableSpace (Iic H × (ActionHistories Unit (fun _ ↦ N) × Ω)) := m
    exact Measurable.of_eval fun _ : Unit ↦ hm
  actual t ω := by
    funext a
    change input S A hG U t ω = U.world t
      (actionPast t ((observed S A hG U).records ⌈t⌉₊ ω () false).val) ω
    rw [records_eq]
    rfl

end
end MindFormal.A1647OwnNoiseCover.G01
