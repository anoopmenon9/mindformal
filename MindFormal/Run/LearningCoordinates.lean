import MindFormal.Equations.AssembledDrift
import MindFormal.Equations.NativeCompletion
import MindFormal.Equations.NativeReads
import MindFormal.Equations.NativeRecursion
import MindFormal.Run.CompleteRunConstantAmplitude
import MindFormal.Run.LearningBrownianEvent
import MindFormal.Run.LearningRun
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.24, 05.21, 05.26: a coordinate of the actual constructed full state. -/
def LearningRun.coordinate (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω)
    (j : CoordinateIndex (Fin N) n T Λ) (t : ℝ) : ℝ :=
  (C.data.toPhysicalNoiseData.globalData z).state t j

/-- 04.24, 05.21, 05.26: the corresponding verified continuing reference coordinate. -/
def LearningRun.refCoordinate (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω)
    (j : CoordinateIndex (Fin N) n T Λ) (t : ℝ) : ℝ :=
  (C.reference z).path.IccExtend C.horizon.coe_nonneg t j

/-- 04.24, 05.21, 05.26: no stopped solution is supplied. Primitive
probability data and the verified learning reference/control imply this
coordinate comparison on the same constructed finite-horizon event. -/
theorem learningRun_coordinate_distance (C : LearningRun Ω N n T Λ J 𝒩)
    (z : Ω) (hz : z ∈ C.good) (j : CoordinateIndex (Fin N) n T Λ)
    (t : ℝ) (ht : t ∈ Icc 0 (C.horizon : ℝ)) :
    |C.coordinate z j t-C.refCoordinate z j t| ≤ C.control.error := by
  exact learning_state_distance C.control z hz j t ht

/-- 04.24 P5a, 04.33 TC13: a reference lead improvement beyond 4E
gives an actual endpoint lead improvement on the constructed event. Both
coordinates may be learned links: their reference writers continue running. -/
theorem learningRun_lead_growth (C : LearningRun Ω N n T Λ J 𝒩)
    (i j : CoordinateIndex (Fin N) n T Λ) {s t : ℝ}
    (hs : s ∈ Icc 0 (C.horizon : ℝ)) (ht : t ∈ Icc 0 (C.horizon : ℝ))
    (referenceMargin : ∀ z ∈ C.good, 4*C.control.error <
      (C.refCoordinate z i t-C.refCoordinate z j t)-
        (C.refCoordinate z i s-C.refCoordinate z j s)) :
    ∀ z ∈ C.good, C.coordinate z i s-C.coordinate z j s <
      C.coordinate z i t-C.coordinate z j t := by
  intro z hz
  have h1 := abs_le.mp (learningRun_coordinate_distance C z hz i t ht)
  have h2 := abs_le.mp (learningRun_coordinate_distance C z hz j t ht)
  have h3 := abs_le.mp (learningRun_coordinate_distance C z hz i s hs)
  have h4 := abs_le.mp (learningRun_coordinate_distance C z hz j s hs)
  have hm := referenceMargin z hz
  linarith [h1.1,h2.2,h3.2,h4.1]

/-- 04.26 R1, 04.33 TC13: the actual constructed native IV schedule. -/
def LearningRun.focus (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) :=
  (C.data.toPhysicalNoiseData.globalData z).native C.horizon true

/-- 04.26 R1--R6: reference attention score on the full physical state. -/
def LearningRun.refAttention (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (t : ℝ) : ℝ :=
  learningScoreReference C.reference C.data.reads.attention z i t

/-- 04.26 R1, 04.33 TC13: reference awareness and attention margins
at a release. Every rival that could qualify within the computed errors
has a strict 2EY score deficit. Multiple qualifying candidates are allowed. -/
def LearningFocusMargin (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) (z : Ω) (i : Fin N) (t : ℝ) : Prop :=
  C.data.reads.awarenessBar+C.control.error ≤ C.refCoordinate z (.inr (.inl i)) t ∧
  C.data.reads.attentionBar+C.control.scoreError _ hY ≤ C.refAttention z i t ∧
  ∀ j, j ≠ i → C.data.reads.awarenessBar-C.control.error ≤
      C.refCoordinate z (.inr (.inl j)) t →
    C.data.reads.attentionBar-C.control.scoreError _ hY ≤ C.refAttention z j t →
    C.refAttention z j t+2*C.control.scoreError _ hY < C.refAttention z i t

/-- 04.26 R1: the source awareness/attention/ranking margins imply an
immediate actual IV return at its actual release. Primitive data construct
the schedule; the ranking proof permits several eligible rivals and derives
strict superiority from the reference margin, rather than assuming a return. -/
theorem learningRun_focus_release (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) (z : Ω) (hz : z ∈ C.good)
    (k : ℕ) (i : Fin N)
    (ht : (C.focus z).release k ∈ Icc 0 (C.horizon : ℝ))
    (hm : LearningFocusMargin C hY z i ((C.focus z).release k)) :
    ((C.focus z).search k).event = some ((C.focus z).release k,i) := by
  let t := (C.focus z).release k
  let X := fun j ↦ C.coordinate z (.inr (.inl j)) t
  let Y := fun j ↦ learningScoreActual C.data.toPhysicalNoiseData C.data.reads.attention z j t
  have dx j := abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl j)) t ht)
  have dy j := abs_le.mp (learning_score_distance C.control _ hY z hz j t ht)
  have hi : C.data.reads.awarenessBar ≤ X i ∧ C.data.reads.attentionBar ≤ Y i := by
    dsimp [X,Y]
    have hw := hm.1
    have hy := hm.2.1
    change _ ≤ learningScoreReference C.reference C.data.reads.attention z i t at hy
    constructor <;> linarith [(dx i).1,(dy i).1]
  have hr (j) (hj : j ≠ i)
      (hx : C.data.reads.awarenessBar ≤ X j) (hy : C.data.reads.attentionBar ≤ Y j) :
      Y j < Y i := by
    have mx : C.data.reads.awarenessBar-C.control.error ≤
        C.refCoordinate z (.inr (.inl j)) t := by
      change C.data.reads.awarenessBar ≤ C.coordinate z (.inr (.inl j)) t at hx
      linarith [(dx j).2]
    have my : C.data.reads.attentionBar-C.control.scoreError _ hY ≤ C.refAttention z j t := by
      dsimp [Y] at hy
      change _ ≤ learningScoreReference C.reference C.data.reads.attention z j t
      linarith [(dy j).2]
    have mm := hm.2.2 j hj mx my
    dsimp [LearningRun.refAttention] at mm
    dsimp [Y]
    linarith [(dy j).2,(dy i).1]
  apply (native_release_iff ((C.focus z).search k) ht.2 i).mpr
  have qualify (j) :
      0 ≤ C.data.reads.guards true
        ((C.data.toPhysicalNoiseData.globalData z).realPath t) j ↔
      C.data.reads.awarenessBar ≤ X j ∧ C.data.reads.attentionBar ≤ Y j := by
    simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,ite_true,le_min_iff,
      sub_nonneg]
    rfl
  refine ⟨(qualify i).mpr hi,?_,?_⟩
  · intro j hj
    change Y j ≤ Y i
    by_cases hji : j = i
    · subst j; rfl
    · exact (hr j hji ((qualify j).mp hj).1 ((qualify j).mp hj).2).le
  · intro j hj he
    by_cases hji : j = i
    · subst j; rfl
    · have hlt := hr j hji ((qualify j).mp hj).1 ((qualify j).mp hj).2
      change Y j = Y i at he
      exact False.elim (hlt.ne he)

/-- 04.26 R4--R6, 04.33 TC10: a continuing reference attention score
strictly below iota-EY excludes every subsequent actual IV selection of the
specified content. This is all native slots through H, not just the next return. -/
theorem learningRun_focus_excluded (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) (i : Fin N) {finish : ℝ}
    (referenceEnd : ∀ z ∈ C.good, ∀ t ∈ Icc finish (C.horizon : ℝ),
      C.refAttention z i t < C.data.reads.attentionBar-C.control.scoreError _ hY) :
    ∀ z ∈ C.good, ∀ k t, finish ≤ t → ((C.focus z).search k).event ≠ some (t,i) := by
  intro z hz k t ht he
  have ha := ((C.focus z).search k).attained t i he
  have hl := native_event_time_lower (C.focus z) k t i he
  have ht0 : 0 ≤ t :=
    (mul_nonneg (Nat.cast_nonneg _) (C.focus z).positive_pause.le).trans hl
  have hq : C.data.reads.attentionBar ≤
      learningScoreActual C.data.toPhysicalNoiseData C.data.reads.attention z i t := by
    have h := ha.2.2
    change 0 ≤ C.data.reads.guards true _ i at h
    simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,ite_true,le_min_iff,
      sub_nonneg] at h
    exact h.2
  have hd := (abs_le.mp (learning_score_distance C.control _ hY z hz i t ⟨ht0,ha.2.1⟩)).2
  have hr := referenceEnd z hz t ⟨ht,ha.2.1⟩
  change learningScoreReference C.reference C.data.reads.attention z i t < _ at hr
  linarith

/-- 04.26 R6, 04.33 TC10: all-slot exclusion makes the actual item's
focus pulse vanish by finish+rho and throughout the remaining horizon.
Earlier selections can persist for one pause; other contents remain free to focus. -/
theorem learningRun_focus_pulse_end (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) (i : Fin N) {finish : ℝ}
    (referenceEnd : ∀ z ∈ C.good, ∀ t ∈ Icc finish (C.horizon : ℝ),
      C.refAttention z i t < C.data.reads.attentionBar-C.control.scoreError _ hY) :
    ∀ z ∈ C.good, ∀ t ∈ Icc 0 (C.horizon : ℝ), finish+C.data.pause true ≤ t →
      (C.data.toPhysicalNoiseData.globalData z).pulse t i = 0 := by
  intro z hz t ht hend
  rw [physicalGlobal_native_focus_field _ C.horizon t ht i]
  change nativeFocusPulse (C.focus z) t i = 0
  unfold nativeFocusPulse
  apply ite_eq_right
  rintro ⟨k,s,he,_,hp⟩
  change t < s+C.data.pause true at hp
  have hs : finish ≤ s := by linarith
  exact learningRun_focus_excluded C hY i referenceEnd z hz k s hs he

end
end MindFormal
