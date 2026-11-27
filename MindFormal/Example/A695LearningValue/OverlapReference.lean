import MindFormal.Example.A695LearningValue.OverlapAlone
import MindFormal.Example.Overlap.TestEvent
import MindFormal.Tools.A695LearningValue.ForcingCongruence
import MindFormal.Tools.ScalarRestart

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory OverlapSource

theorem prefix_extend_eq {H : ℝ} (hH : 0 ≤ H) (a : HorizonTime H)
    {E : Type*} [TopologicalSpace E] (x : C(HorizonTime H, E))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) a) :
    (prefixPath a x).IccExtend a.property.1 s = x.IccExtend hH s := by
  have h1 : (prefixPath a x).IccExtend a.property.1 s = (prefixPath a x) ⟨s, hs⟩ :=
    Set.IccExtend_val a.property.1 (prefixPath a x) ⟨s, hs⟩
  have h2 : x.IccExtend hH s = x ⟨s, hs.1, hs.2.trans a.property.2⟩ :=
    Set.IccExtend_val hH x ⟨s, hs.1, hs.2.trans a.property.2⟩
  exact h1.trans h2.symm

/-- An input held on the open cue interval gives exactly the prefix of
the constructed constant-input comparison, including its terminal point. -/
theorem activity_prefix_constant (B : Bank) (u : ℝ → Fin 18 → ℝ)
    (R : ActivityReference B u) (v : Fin 18 → ℝ) (a : HorizonTime H)
    (hin : ∀ s ∈ Ioo (0 : ℝ) a, u s = v) :
    prefixPath a R.path = prefixPath a (constantReference B v).path := by
  have hH : 0 ≤ H := by norm_num [H]
  let S := constantReference B v
  let x := prefixPath a R.path
  let y := prefixPath a S.path
  let f := fun t ↦ heldTarget B (u t) (R.path.IccExtend hH t) - R.path.IccExtend hH t
  let g := fun t ↦ heldTarget B v (S.path.IccExtend hH t) - S.path.IccExtend hH t
  let fx := fun t ↦ heldDrift B v (x.IccExtend a.property.1 t)
  let gy := fun t ↦ heldDrift B v (y.IccExtend a.property.1 t)
  have hfx : Continuous fx := ((held_target_continuous B).comp
    (continuous_const.prodMk (x.IccExtend a.property.1).continuous)).sub
      (x.IccExtend a.property.1).continuous
  have hgy : Continuous gy := ((held_target_continuous B).comp
    (continuous_const.prodMk (y.IccExtend a.property.1).continuous)).sub
      (y.IccExtend a.property.1).continuous
  have hfi := forcing_prefix_integrable hH a f R.integrable
  have hgi := forcing_prefix_integrable hH a g S.integrable
  have hfxi : IntervalIntegrable fx volume 0 (a : ℝ) := hfx.intervalIntegrable 0 (a : ℝ)
  have hgyi : IntervalIntegrable gy volume 0 (a : ℝ) := hgy.intervalIntegrable 0 (a : ℝ)
  have hxe : reflectedForcing a.property.1 (fun _ ↦ true) fx hfxi 0 0 = x := by
    have he := reflectedForcing_prefix hH a (fun _ ↦ true) f R.integrable 0 0
    rw [R.equation] at he
    have hc := reflectedForcing_congr_Ioo a.property.1 (fun _ ↦ true) fx f hfxi hfi 0 0 (by
      intro s hs
      change heldDrift B v ((prefixPath a R.path).IccExtend a.property.1 s) =
        heldDrift B (u s) (R.path.IccExtend hH s)
      rw [prefix_extend_eq hH a R.path ⟨hs.1.le, hs.2.le⟩, hin s hs])
    exact hc.trans he
  have hye : reflectedForcing a.property.1 (fun _ ↦ true) gy hgyi 0 0 = y := by
    have he := reflectedForcing_prefix hH a (fun _ ↦ true) g S.integrable 0 0
    rw [S.equation] at he
    have hc := reflectedForcing_congr_Ioo a.property.1 (fun _ ↦ true) gy g hgyi hgi 0 0 (by
      intro s hs
      change heldDrift B v ((prefixPath a S.path).IccExtend a.property.1 s) =
        heldDrift B v (S.path.IccExtend hH s)
      rw [prefix_extend_eq hH a S.path ⟨hs.1.le, hs.2.le⟩])
    exact hc.trans he
  have hh := reflectedForcing_corridor_prefix a.property.1 (fun _ ↦ true) fx gy hfxi hgyi
    0 0 0 0 x y hxe hye (d0 := 0) (dw := 0) (L := (heldLip : ℝ)) (Δ := 0)
    le_rfl le_rfl heldLip.property le_rfl (by simp) ⟨a, a.property.1, le_rfl⟩
    (by intro s _; simp) (fun _ ↦ 0) intervalIntegrable_const (by intro s; simp) (by
      intro s _
      dsimp [fx, gy]
      rw [Set.IccExtend_val a.property.1 x s, Set.IccExtend_val a.property.1 y s]
      simpa only [dist_eq_norm, add_zero] using (held_drift_lipschitz B v).dist_le_mul (x s) (y s))
  ext s i
  have ht := hh s s.property.2
  simp only [zero_add, mul_zero, zero_mul] at ht
  have he : x s = y s := sub_eq_zero.mp (norm_le_zero_iff.mp ht)
  exact congrFun he i

theorem test_input_cue (d : Fin 4) (A : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 201) :
    testInput d A s = testCue d A := by
  simp [testInput, testTail, calendarInput, not_le.mpr hs.1, hs.2.le]

theorem test_input_blank (d : Fin 4) (A : ℝ) {s : ℝ} (hs : 201 < s) :
    testInput d A s = 0 := by
  simp [testInput, testTail, calendarInput, show ¬s ≤ 0 by linarith,
    not_le.mpr hs]

theorem test_reference_at_201 (d i : Fin 4) (j : Fin 9) (b : Fin 2) :
    (testReference d i).path ⟨201, by norm_num [H]⟩ (named j b) =
      nineFlow (nineCue d (testAmplitude i)) 201 j / 2 := by
  let a : HorizonTime H := ⟨201, by norm_num [H]⟩
  have he := activity_prefix_constant mainBank (testInput d (testAmplitude i))
    (testReference d i) (testCue d (testAmplitude i)) a (fun s hs ↦ test_input_cue d _ hs)
  have hp := congrArg (fun p : C(HorizonTime (a : ℝ), Fin 18 → ℝ) ↦
    p ⟨a, a.property.1, le_rfl⟩ (named j b)) he
  have hcopy := constant_reference_copy_all (nineCue d (testAmplitude i)) j b a
  rw [test_cue_lift] at hp
  change (testReference d i).path a (named j b) =
    (constantReference mainBank (liftNine (nineCue d (testAmplitude i)))).path a (named j b) at hp
  rw [hcopy] at hp
  rw [hp]
  unfold nineFlow
  have hv : (constantReference mainBank (liftNine (nineCue d (testAmplitude i)))).path.IccExtend
      (by norm_num [H]) 201 = (constantReference mainBank (liftNine (nineCue d (testAmplitude i)))).path a :=
    Set.IccExtend_val (by norm_num [H]) _ a
  rw [hv]
  ring

theorem shift_extend_eq {H : ℝ} (hH : 0 ≤ H) (a : HorizonTime H)
    {E : Type*} [TopologicalSpace E] (x : C(HorizonTime H, E))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (H - a)) :
    (shiftPath a x).IccExtend (sub_nonneg.mpr a.property.2) s = x.IccExtend hH (a + s) := by
  have h1 : (shiftPath a x).IccExtend (sub_nonneg.mpr a.property.2) s =
      (shiftPath a x) ⟨s, hs⟩ :=
    Set.IccExtend_val (sub_nonneg.mpr a.property.2) (shiftPath a x) ⟨s, hs⟩
  have has : (a : ℝ) + s ∈ Icc (0 : ℝ) H := by constructor <;> linarith [a.property.1, hs.1, hs.2]
  have h2 : x.IccExtend hH (a + s) = x ⟨a + s, has⟩ :=
    Set.IccExtend_val hH x ⟨a + s, has⟩
  exact h1.trans h2.symm

theorem source_target_blank (x : Fin 18 → ℝ) (j : Fin 9) (hj : j.val < 4) (b : Fin 2) :
    heldTarget mainBank 0 x (named j b) = 0 := by
  have hrow (l : Fin 18) : mainBank.matrix (named j b) l = 0 := by
    rw [main_bank_names, (name_copy j b).1, source_row j (name l) hj]
    norm_num
  norm_num [heldTarget, normalizedTarget, heldRaw, hrow, gate]

/-- The blank interval is part of the constructed comparison. Its source
rows have zero targets there, so its source activities decay by 18/19. -/
theorem test_reference_blank (d i : Fin 4) (j : Fin 9) (hj : j.val < 4) (b : Fin 2) :
    (testReference d i).path ⟨readDelay, by have := read_delay_bounds.1; linarith,
      read_delay_bounds.2.le⟩ (named j b) =
      (18 / 19) * (nineFlow (nineCue d (testAmplitude i)) 201 j / 2) := by
  have hH : 0 ≤ H := by norm_num [H]
  let R := testReference d i
  let c : HorizonTime H := ⟨201, by norm_num [H]⟩
  let x := pathCoordinate R.path (named j b)
  let y := shiftPath c x
  have hc : 0 ≤ H - (c : ℝ) := sub_nonneg.mpr c.property.2
  have hd := (reference_scalar_dynamics mainBank (testInput d (testAmplitude i)) R (named j b)).shift c
  have hy : ScalarDynamics hc y 0 (fun s ↦ (0 : ℝ) - y.IccExtend hc s) := by
    apply hd.congr_forcing
    intro s hs
    have htime : 201 < (c : ℝ) + s := by dsimp [c]; linarith [hs.1]
    change heldTarget mainBank (testInput d (testAmplitude i) (c + s))
      (R.path.IccExtend hH (c + s)) (named j b) - x.IccExtend hH (c + s) =
        0 - y.IccExtend hc s
    rw [test_input_blank d (testAmplitude i) htime, source_target_blank _ j hj b]
    have he := shift_extend_eq hH c x ⟨hs.1.le, hs.2.le⟩
    change 0 - x.IccExtend hH (c + s) = 0 - y.IccExtend hc s
    rw [he]
  have hh := ReflectedLinear.deterministic_identity hc (q := fun _ ↦ (0 : ℝ))
    continuous_const (fun _ _ ↦ le_rfl) y hy
  let t : HorizonTime (H - (c : ℝ)) :=
    ⟨blankDuration, blank_duration_bounds.1.le, by dsimp [c]; norm_num [H]; exact blank_duration_bounds.2.le⟩
  have he := hh t
  have ht : shiftTime c t = ⟨readDelay, by have := read_delay_bounds; constructor <;> linarith [hH]⟩ := by
    apply Subtype.ext
    rfl
  have hzero : shiftTime c ⟨0, le_rfl, hc⟩ = c := by
    apply Subtype.ext
    change (c : ℝ) + 0 = c
    ring
  change R.path (shiftTime c t) (named j b) =
    ReflectedLinear.response (fun _ ↦ 0) (R.path (shiftTime c ⟨0, le_rfl, hc⟩) (named j b)) t at he
  rw [ht, hzero] at he
  simpa only [R, c, ReflectedLinear.response, mul_zero, intervalIntegral.integral_zero, add_zero,
    show (t : ℝ) = blankDuration from rfl, blank_decay, test_reference_at_201] using he

end
end MindFormal.A695LearningValue
