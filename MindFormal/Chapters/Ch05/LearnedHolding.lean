import MindFormal.Chapters.Ch05.Coholding
import MindFormal.Run.ScalarGlobalMean
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 05.26 HW7/HW20: items continuously above need on the specified
actual interval. Changing the interval changes the read; lost-since-encoding
and recovered-at-read counts are therefore not conflated. -/
def learnedHoldingCount (C : LearningRun Ω N n T Λ J 𝒩) (need a b : ℝ) (z : Ω) : ℕ :=
  (Finset.univ.filter (fun i : Fin N ↦ ∀ t ∈ Icc a b,
    need ≤ C.coordinate z (.inr (.inl i)) t)).card

/-- 05.26 HW20: the corresponding full-learning reference count at a
specified threshold. Both raised and lowered thresholds are used below. -/
def learnedReferenceCount (C : LearningRun Ω N n T Λ J 𝒩) (need a b : ℝ) (z : Ω) : ℕ :=
  (Finset.univ.filter (fun i : Fin N ↦ ∀ t ∈ Icc a b,
    need ≤ C.refCoordinate z (.inr (.inl i)) t)).card

/-- 05.26 HW20: the actual interval holding count lies between the
verified continuing reference counts at need+E and need-E, on one event
of probability >=1-epsilon. No learning drift is charged as an omitted
writer, and no Tube, assumed solved run or invariant region is a premise. -/
theorem live_05_26 (C : LearningRun Ω N n T Λ J 𝒩) (need a b : ℝ)
    (window : Icc a b ⊆ Icc 0 (C.horizon : ℝ)) :
    1-C.control.failure ≤ C.data.μ.real {z |
      learnedReferenceCount C (need+C.control.error) a b z ≤ learnedHoldingCount C need a b z ∧
      learnedHoldingCount C need a b z ≤ learnedReferenceCount C (need-C.control.error) a b z} := by
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  constructor
  · apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    intro t ht
    have hd := (abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl i)) t (window ht))).1
    have hr := hi t ht
    linarith
  · apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    intro t ht
    have hd := (abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl i)) t (window ht))).2
    have hr := hi t ht
    linarith

/-- 05.26 HW18--HW20: the exact missing learned-invariant construction
is named in this theorem: it must supply the full zero-link teaching/native
reference and its two strict count margins, including acquisition survival
and every future writer. Given those REFERENCE counts, the actual late
count exceeds the early count on the constructed event. Existence of such
a reference remains supplied; this theorem does not claim to construct it. -/
theorem live_05_26_learned (C : LearningRun Ω N n T Λ J 𝒩) {need a b c d : ℝ}
    (earlyWindow : Icc a b ⊆ Icc 0 (C.horizon : ℝ))
    (lateWindow : Icc c d ⊆ Icc 0 (C.horizon : ℝ))
    (learnedInvariantReferenceConstruction : ∀ z ∈ C.good,
      learnedReferenceCount C (need-C.control.error) a b z <
        learnedReferenceCount C (need+C.control.error) c d z) :
    1-C.control.failure ≤ C.data.μ.real {z |
      learnedHoldingCount C need a b z < learnedHoldingCount C need c d z} := by
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  have lower : learnedReferenceCount C (need+C.control.error) c d z ≤
      learnedHoldingCount C need c d z := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    intro t ht
    have hd := (abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl i)) t
      (lateWindow ht))).1
    linarith [hi t ht]
  have upper : learnedHoldingCount C need a b z ≤
      learnedReferenceCount C (need-C.control.error) a b z := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    intro t ht
    have hd := (abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl i)) t
      (earlyWindow ht))).2
    linarith [hi t ht]
  exact upper.trans_lt ((learnedInvariantReferenceConstruction z hz).trans_le lower)

/-- 05.26 HW18--HW20 harmful construction: reversing the two supplied
invariant-reference count margins gives a strict actual holding loss on the
same finite-horizon construction. harmfulZeroLinkReferenceConstruction is
the separate missing acquisition/native/invariant-face proof; the helpful
construction's gap does not cover it. -/
theorem live_05_26_harm (C : LearningRun Ω N n T Λ J 𝒩) {need a b c d : ℝ}
    (earlyWindow : Icc a b ⊆ Icc 0 (C.horizon : ℝ))
    (lateWindow : Icc c d ⊆ Icc 0 (C.horizon : ℝ))
    (harmfulZeroLinkReferenceConstruction : ∀ z ∈ C.good,
      learnedReferenceCount C (need-C.control.error) c d z <
        learnedReferenceCount C (need+C.control.error) a b z) :
    1-C.control.failure ≤ C.data.μ.real {z |
      learnedHoldingCount C need c d z < learnedHoldingCount C need a b z} := by
  exact live_05_26_learned C lateWindow earlyWindow harmfulZeroLinkReferenceConstruction

/-- 05.26 HW20: projection of the actual global activity innovation. -/
def holdingScalarDriver (C : LearningRun Ω N n T Λ J 𝒩) (i : Fin N) (z : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ (C.data.toPhysicalNoiseData.globalData z).driver t (.inr (.inl i)), by
    fun_prop⟩

/-- 05.26 HW20: the scalar upper comparison uses the actual activity's
initial state and EXACT SAME global innovation, with target 1-g. -/
def holdingUpperOU (C : LearningRun Ω N n T Λ J 𝒩) (i : Fin N) (z : Ω) : C(ℝ≥0, ℝ) :=
  scalarGlobalOU (actualScalarRate C.data.toPhysicalNoiseData)
    (1-C.data.toPhysicalNoiseData.data.activity.g)
    ((C.data.toPhysicalNoiseData.start z).property.1 i)
    (holdingScalarDriver C i z)

/-- 05.26 HW20: the actual full learning activity is below the
constructed reflected OU at EVERY finite time. The universal full target
bound and same-innovation comparison are proved here, not supplied as an
infinite-horizon path-order hypothesis. All other writers and native focus continue. -/
theorem holding_upper_comparison (C : LearningRun Ω N n T Λ J 𝒩) (i : Fin N) (z : Ω)
    (t : ℝ≥0) : C.coordinate z (.inr (.inl i)) t ≤ holdingUpperOU C i z t := by
  let S := C.data.toPhysicalNoiseData
  have h := (actualScalar_comparison S t i z (lo := 0) (hi := 1-S.data.activity.g)
    ⟨t,t.coe_nonneg,le_rfl⟩ (fun s _ ↦ by
      let D := (S.globalData z).toFinite t
      have hb := assembledTarget_bounds D.data (D.world.input (D.coupledHistory false).val s)
        (historyPulse (D.pause true) (D.coupledHistory true).val s)
        ((D.response D.coupledHistory).IccExtend t.coe_nonneg s) i
      exact ⟨hb.1,hb.2.le⟩)).2
  have he := congrArg (fun f : C(HorizonTime (t : ℝ),ℝ) ↦ f ⟨t,t.coe_nonneg,le_rfl⟩)
    (scalarGlobalOU_restriction (actualScalarRate S) (1-S.data.activity.g)
      ((S.start z).property.1 i)
      (holdingScalarDriver C i z) t)
  change holdingUpperOU C i z t = actualScalarOU S t i (1-S.data.activity.g) z
    ⟨t,t.coe_nonneg,le_rfl⟩ at he
  rw [he]
  exact h

/-- 05.26 HW20 infinite-horizon LIMITATION: the exact missing downward
OU first-passage step is an explicit measurable finite-mean hypothesis for
the CONSTRUCTED same-innovation upper OU, hitting need/2 from above.
Given that step, the actual activity eventually falls below positive need
almost surely. The upward constantScalarPassage estimate cannot discharge
this downward mean; no finite corridor is extrapolated to all future time. -/
theorem live_05_26_no_perpetual (C : LearningRun Ω N n T Λ J 𝒩) (i : Fin N)
    {need : ℝ} (hn : 0 < need)
    (downwardOUFiniteMeanConstruction :
      Measurable (fun z ↦ scalarGlobalHit (-need/2) (-holdingUpperOU C i z)) ∧
      (∫⁻ z, scalarGlobalHit (-need/2) (-holdingUpperOU C i z) ∂C.data.μ) < ∞) :
    ∀ᵐ z ∂C.data.μ, ¬∀ t : ℝ≥0, need ≤ C.coordinate z (.inr (.inl i)) t := by
  have hf := ae_lt_top downwardOUFiniteMeanConstruction.1
    (ne_of_lt downwardOUFiniteMeanConstruction.2)
  filter_upwards [hf] with z hz
  intro hall
  let tau := scalarGlobalHit (-need/2) (-holdingUpperOU C i z)
  have hle : tau ≤ (tau.toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal (ne_of_lt hz)]
  obtain ⟨t,_,ht⟩ := (scalarGlobalHit_le_iff (-need/2) (-holdingUpperOU C i z) tau.toNNReal).mp hle
  have hc := holding_upper_comparison C i z t
  have ha := hall t
  change -need/2 ≤ -holdingUpperOU C i z t at ht
  linarith

end
end MindFormal
