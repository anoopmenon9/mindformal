import MindFormal.Run.A630TwoRaces.NativePaths
import MindTag
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set GroupsWorld
open scoped NNReal

/-- 03.20.1. P: the actual physical IV/V reads. H: any physical state,
including zero activity and an empty output mask. C: attention qualification
is exactly awareness AND its own score, whereas action uses its distinct
score and the output mask. The guards are continuous maps by construction. -/
@[clause "03.20" 1]
theorem result_03_20_1_L633 {N n : ℕ} {T Λ : Type*}
    (R : PhysicalNativeReads N n T) (s : PhysicalState N n T Λ) (i : Fin N) :
    (0 ≤ R.guards true s i ↔ R.awarenessBar ≤ mindActivity s.val i ∧
      R.attentionBar ≤ R.attention (physicalReadState i s)) ∧
    (0 ≤ R.guards false s i ↔ R.outputs i = true ∧
      R.actionBar ≤ R.output (physicalReadState i s)) := guard_qualification R s i

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : MeasureTheory.Measure Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- 03.20.5. P: the actual native first searches of one continuing mind.
H: both entering records are empty (zero release), and the act is finite.
C: it precedes focus iff the full focus guard stays strictly negative through
that attained hit. The supremum includes time zero and empty maxima. -/
@[clause "03.20" 5]
theorem result_03_20_5_L633 (H : ℝ≥0) (ω : Ω) (a : A)
    (hO : r.release a ω false = 0) (hY : r.release a ω true = 0)
    (i : Fin (N a)) (t : ℝ) (hit : (firstSearch r H ω a false hO).event = some (t, i)) :
    firstTime (firstSearch r H ω a false hO) < firstTime (firstSearch r H ω a true hY) ↔
      guardMaximum (r.nativeGuard H ω a true) t < ((0 : ℝ) : WithBot ℝ) :=
  first_race_test _ _ i hit

/-- 03.20.6. P: the same actual native searches. H: empty entering records
and a finite first focus. C: the exact interchanged first-race test, with the
full output mask and all times through the attained focus included. -/
@[clause "03.20" 6]
theorem result_03_20_6_L633 (H : ℝ≥0) (ω : Ω) (a : A)
    (hO : r.release a ω false = 0) (hY : r.release a ω true = 0)
    (i : Fin (N a)) (t : ℝ) (hit : (firstSearch r H ω a true hY).event = some (t, i)) :
    firstTime (firstSearch r H ω a true hY) < firstTime (firstSearch r H ω a false hO) ↔
      guardMaximum (r.nativeGuard H ω a false) t < ((0 : ℝ) : WithBot ℝ) :=
  first_race_test _ _ i hit

/-- 03.20.7. P: actual IV and V on their common continuous history. H: both
first searches qualify at one time with empty entering records. C: equal
first times, both qualifications, and their respective current score maxima
and fixed priorities; this supplies no ordering between the two clocks. -/
@[clause "03.20" 7]
theorem result_03_20_7_L633 (H : ℝ≥0) (ω : Ω) (a : A)
    (hO : r.release a ω false = 0) (hY : r.release a ω true = 0)
    (i j : Fin (N a)) (t : ℝ)
    (hitO : (firstSearch r H ω a false hO).event = some (t, i))
    (hitY : (firstSearch r H ω a true hY).event = some (t, j)) :
    firstTime (firstSearch r H ω a false hO) = firstTime (firstSearch r H ω a true hY) ∧
      0 ≤ r.nativeGuard H ω a false t i ∧ 0 ≤ r.nativeGuard H ω a true t j ∧
      (∀ k, 0 ≤ r.nativeGuard H ω a false t k →
        r.nativeScore H ω a false t k ≤ r.nativeScore H ω a false t i) ∧
      (∀ k, 0 ≤ r.nativeGuard H ω a true t k →
        r.nativeScore H ω a true t k ≤ r.nativeScore H ω a true t j) ∧
      (∀ k, 0 ≤ r.nativeGuard H ω a false t k →
        r.nativeScore H ω a false t k = r.nativeScore H ω a false t i → i ≤ k) ∧
      (∀ k, 0 ≤ r.nativeGuard H ω a true t k →
        r.nativeScore H ω a true t k = r.nativeScore H ω a true t j → j ≤ k) :=
  simultaneous_qualifications _ _ i j hitO hitY

/-- 03.20.9. P: TR1.3--4 under the named fixed-target, fixed-value
and fixed-feedback holds. H: nonnegative starts and targets, positive rate,
and continuous nondecreasing reads. C: the finite minimum of the complete
zero/finite/infinite passage formula evaluates every first-hit time, and
the native selector uses the actual current score maximum and priority,
including awareness entry and time-zero qualification. -/
@[clause "03.20" 9]
theorem result_03_20_9_L633 {k : ℕ} {ν H : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (T z : Fin k → ℝ) (hT : ∀ i, 0 ≤ T i) (hz : ∀ i, 0 ≤ z i)
    (read : Fin k → C(NNReal, ℝ)) (hm : ∀ i, Monotone (read i))
    (bar : ℝ) (mask : Fin k → Bool)
    (S : NativeSearch
      (fun t i ↦ if mask i then read i (referenceActivity ν (T i) (z i) t).toNNReal - bar else -1)
      (fun t i ↦ read i (referenceActivity ν (T i) (z i) t).toNNReal) 0 H) :
    (∀ t ∈ Icc 0 H, firstTime S ≤ (t : WithTop ℝ) ↔
      heldFirstTime ν T z (fun i ↦ readRequirement (read i) bar)
        (Finset.univ.filter fun i ↦ mask i = true) ≤ (t : WithTop ℝ)) ∧
    (S.event = none ↔ (H : WithTop ℝ) <
      heldFirstTime ν T z (fun i ↦ readRequirement (read i) bar)
        (Finset.univ.filter fun i ↦ mask i = true)) ∧
    (∀ t i, S.event = some (t, i) ↔ 0 ≤ t ∧ t ≤ H ∧
      mask i = true ∧ bar ≤ read i (referenceActivity ν (T i) (z i) t).toNNReal ∧
      (∀ s, 0 ≤ s → s < t → ∀ j, mask j = true →
        read j (referenceActivity ν (T j) (z j) s).toNNReal < bar) ∧
      (∀ j, mask j = true → bar ≤ read j (referenceActivity ν (T j) (z j) t).toNNReal →
        read j (referenceActivity ν (T j) (z j) t).toNNReal ≤
          read i (referenceActivity ν (T i) (z i) t).toNNReal) ∧
      (∀ j, mask j = true → bar ≤ read j (referenceActivity ν (T j) (z j) t).toNNReal →
        read j (referenceActivity ν (T j) (z j) t).toNNReal =
          read i (referenceActivity ν (T i) (z i) t).toNNReal → i ≤ j)) :=
  held_action_evaluation hν hH T z hT hz read hm bar mask S

/-- 03.20.10. P: TR1.3--4 under the named fixed-target, fixed-value
and fixed-feedback holds. H: nonnegative starts and targets, positive rate,
and continuous nondecreasing reads. C: the finite minimum of the complete
zero/finite/infinite passage formula evaluates every first-hit time, and
the native selector uses the actual current score maximum and priority,
including awareness entry and time-zero qualification. -/
@[clause "03.20" 10]
theorem result_03_20_10_L633 {k : ℕ} {ν H : ℝ} (hν : 0 < ν)
    (T z : Fin k → ℝ) (hT : ∀ i, 0 ≤ T i) (hz : ∀ i, 0 ≤ z i)
    (read : Fin k → C(NNReal, ℝ)) (hm : ∀ i, Monotone (read i)) (α bar : ℝ)
    (S : NativeSearch
      (fun t i ↦ min (referenceActivity ν (T i) (z i) t - α)
        (read i (referenceActivity ν (T i) (z i) t).toNNReal - bar))
      (fun t i ↦ read i (referenceActivity ν (T i) (z i) t).toNNReal) 0 H) :
    (∀ t ∈ Icc 0 H, firstTime S ≤ (t : WithTop ℝ) ↔
      heldFirstTime ν T z (fun i ↦ focusRequirement α (readRequirement (read i) bar))
        Finset.univ ≤ (t : WithTop ℝ)) ∧
    (∀ t i, S.event = some (t, i) ↔ 0 ≤ t ∧ t ≤ H ∧
      (α ≤ referenceActivity ν (T i) (z i) t ∧
        bar ≤ read i (referenceActivity ν (T i) (z i) t).toNNReal) ∧
      (∀ s, 0 ≤ s → s < t → ∀ j, referenceActivity ν (T j) (z j) s < α ∨
        read j (referenceActivity ν (T j) (z j) s).toNNReal < bar) ∧
      (∀ j, α ≤ referenceActivity ν (T j) (z j) t →
        bar ≤ read j (referenceActivity ν (T j) (z j) t).toNNReal →
        read j (referenceActivity ν (T j) (z j) t).toNNReal ≤
          read i (referenceActivity ν (T i) (z i) t).toNNReal) ∧
      (∀ j, α ≤ referenceActivity ν (T j) (z j) t →
        bar ≤ read j (referenceActivity ν (T j) (z j) t).toNNReal →
        read j (referenceActivity ν (T j) (z j) t).toNNReal =
          read i (referenceActivity ν (T i) (z i) t).toNNReal → i ≤ j)) :=
  held_focus_evaluation hν T z hT hz read hm α bar S

/-- 03.20.26. P: a mind with no contents. H: arbitrary value kinds, trace
and horizon bands. C: there is exactly one empty state, and neither native
search can emit an event at any release or finite horizon. -/
@[clause "03.20" 26]
theorem result_03_20_26_L633 (n : ℕ) (T Λ : Type*) :
    (∃! _s : MindState (Fin 0) n T Λ, True) ∧
      (∀ (gO fO gY fY : ℝ → Fin 0 → ℝ) (rO rY H : ℝ)
        (O : NativeSearch gO fO rO H) (Y : NativeSearch gY fY rY H),
        O.event = none ∧ Y.event = none) := by
  constructor
  · refine ⟨0, trivial, ?_⟩
    intro s _
    funext c
    rcases c with ij | (i | (ibτ | il))
    · exact Fin.elim0 ij.1
    · exact Fin.elim0 i
    · exact Fin.elim0 ibτ.1
    · exact Fin.elim0 il.1
  · intro gO fO gY fY rO rY H O Y
    exact ⟨empty_search O, empty_search Y⟩

end
end MindFormal.A630TwoRaces
