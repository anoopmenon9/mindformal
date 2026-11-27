import MindFormal.Run.A784CutWellPosed.Program
import MindFormal.Run.GroupsWorld.ObservedPrimitive
set_option linter.style.header false

/-! Actual all-horizon native labels, read from compatible finite records.
The constructor keeps the original Brownian family and imposes no uniform
bound over counterfactual world histories. `LocalComplete` constructs the
equation-window field at this scope using state and input occupation stops. -/

namespace MindFormal.A897NativeProbability
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The literal slot in the actual finite native record, on either clock. -/
def horizonSlot (R : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (c : Bool) (k : ℕ) (ω : Ω) : ActionSlot (Fin (N a)) :=
  (R.records H ω a c).val.val k

theorem horizonSlot_measurable (R : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (c : Bool) (k : ℕ) :
    Measurable[ℱ H] (horizonSlot R H a c k) := by
  have hf : Measurable fun h : GroupClockHistories A N ↦ (h a c).val.val k :=
    (measurable_pi_apply k).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply c).comp
        (measurable_pi_apply a))))
  exact hf.comp (R.measurable_records H)

/-- A present label cannot change when the horizon is extended. Endpoint
hits and tied winners are retained by the native censoring operation. -/
theorem horizonSlot_retained (R : ObservedContinuation μ ℱ A N n V Λ J)
    {S T : ℝ≥0} (hST : S ≤ T) (a : A) (c : Bool) (k : ℕ) (ω : Ω)
    {i : Fin (N a)} (hi : (horizonSlot R S a c k ω).2 = Sum.inl i) :
    horizonSlot R S a c k ω = horizonSlot R T a c k ω := by
  have he := congrArg (fun h : ClockHistories (N a) ↦ (h c).val.val k)
    (R.records_prefix hST ω a)
  change horizonSlot R S a c k ω =
    (censorHistory S (R.records T ω a c).val).val k at he
  rw [censorHistory_val] at he
  split_ifs at he with ht
  · exact he
  · have hb := congrArg Prod.snd he
    rw [hi] at hb
    cases hb

/-- Correctness is presence of the actual requested label at some integer
deadline, rather than a read of a driver stopped at a fixed horizon. -/
def allNativeCorrect (R : ObservedContinuation μ ℱ A N n V Λ J) (a : A)
    (answer : Ω → ℕ → Fin (N a)) (k : ℕ) : Set Ω :=
  ⋃ H : ℕ, {ω | (horizonSlot R H a false k ω).2 = Sum.inl (answer ω k)}

def allNativeWrong (R : ObservedContinuation μ ℱ A N n V Λ J) (a : A)
    (answer : Ω → ℕ → Fin (N a)) (k : ℕ) : Set Ω :=
  ⋃ i : Fin (N a), allNativeCorrect R a (fun _ _ ↦ i) k \ {ω | i = answer ω k}

theorem allNativeCorrect_measurable (R : ObservedContinuation μ ℱ A N n V Λ J)
    (a : A) (answer : Ω → ℕ → Fin (N a))
    (ha : ∀ k, Measurable (fun ω ↦ answer ω k)) (k : ℕ) :
    MeasurableSet (allNativeCorrect R a answer k) := by
  let : MeasurableSingletonClass (Fin (N a) ⊕ Unit) := ⟨fun x ↦ by
    cases x with
    | inl i => simpa only [image_singleton] using
        (measurableSet_singleton i).inl_image
    | inr u => simpa only [image_singleton] using
        (measurableSet_singleton u).inr_image⟩
  exact MeasurableSet.iUnion fun H ↦ measurableSet_eq_fun
    (measurable_snd.comp ((horizonSlot_measurable R H a false k).mono (ℱ.le _) le_rfl))
    (measurable_inl.comp (ha k))

theorem allNativeWrong_measurable (R : ObservedContinuation μ ℱ A N n V Λ J)
    (a : A) (answer : Ω → ℕ → Fin (N a))
    (ha : ∀ k, Measurable (fun ω ↦ answer ω k)) (k : ℕ) :
    MeasurableSet (allNativeWrong R a answer k) :=
  MeasurableSet.iUnion fun i ↦
    (allNativeCorrect_measurable R a (fun _ _ ↦ i) (fun _ ↦ measurable_const) k).diff
      (measurableSet_eq_fun measurable_const (ha k))

/-- Compatibility, rather than an assumed global record, makes correct
and wrong disjoint across every pair of finite reading horizons. -/
theorem allNative_disjoint (R : ObservedContinuation μ ℱ A N n V Λ J)
    (a : A) (answer : Ω → ℕ → Fin (N a)) (k : ℕ) :
    Disjoint (allNativeCorrect R a answer k) (allNativeWrong R a answer k) := by
  apply Set.disjoint_left.mpr
  intro ω hc hw
  obtain ⟨H, hH⟩ := mem_iUnion.mp hc
  obtain ⟨i, hi, hia⟩ := mem_iUnion.mp hw
  obtain ⟨K, hK⟩ := mem_iUnion.mp hi
  have h1 := horizonSlot_retained R (le_max_left (H : ℝ≥0) K) a false k ω hH
  have h2 := horizonSlot_retained R (le_max_right (H : ℝ≥0) K) a false k ω hK
  have he : Sum.inl (answer ω k) = (Sum.inl i : Fin (N a) ⊕ Unit) := by
    calc
      Sum.inl (answer ω k) = (horizonSlot R H a false k ω).2 := hH.symm
      _ = (horizonSlot R (max (H : ℝ≥0) K) a false k ω).2 := congrArg Prod.snd h1
      _ = (horizonSlot R K a false k ω).2 := (congrArg Prod.snd h2).symm
      _ = Sum.inl i := hK
  exact hia (Sum.inl.inj he).symm

theorem allNative_absent (R : ObservedContinuation μ ℱ A N n V Λ J)
    (a : A) (answer : Ω → ℕ → Fin (N a)) (k : ℕ) (ω : Ω)
    (h : ∀ H : ℕ, (horizonSlot R H a false k ω).2 = Sum.inr ()) :
    ω ∉ allNativeCorrect R a answer k ∧ ω ∉ allNativeWrong R a answer k := by
  constructor
  · rintro hc
    obtain ⟨H, hH⟩ := mem_iUnion.mp hc
    change (horizonSlot R H a false k ω).2 = Sum.inl (answer ω k) at hH
    rw [h H] at hH
    cases hH
  · rintro hw
    obtain ⟨i, hi, _⟩ := mem_iUnion.mp hw
    obtain ⟨H, hH⟩ := mem_iUnion.mp hi
    change (horizonSlot R H a false k ω).2 = Sum.inl i at hH
    rw [h H] at hH
    cases hH

variable [Countable J] [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B} [ℱ.IsRightContinuous]

/-- An actual original-noise consumer of the preceding record results.
Only the admitted primitive causal group is supplied, not a solved path,
a support event, or a bound uniform over counterfactual histories. -/
def allHorizonObserved
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (G : PrimitiveGroup μ ℱ A N n V Λ J) : ObservedContinuation μ ℱ A N n V Λ J :=
  (A784CutWellPosed.canonicalReg (hB := hB) hnull G).observed

theorem allHorizonObserved_identifies
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (G : PrimitiveGroup μ ℱ A N n V Λ J) :
    ∀ᵐ ω ∂μ, ∀ (k : ℕ) a (t : ℝ≥0), t ≤ k →
      (allHorizonObserved (hB := hB) hnull G).path a t ω =
        (G.finalStage hB k hnull).state a t ω :=
  A784CutWellPosed.canonicalRun_identifies (hB := hB) hnull G

theorem allHorizonObserved_start
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (G : PrimitiveGroup μ ℱ A N n V Λ J) :
    ∀ᵐ ω ∂μ, ∀ a, (allHorizonObserved (hB := hB) hnull G).path a 0 ω = G.start a ω :=
  (A784CutWellPosed.canonicalRun (hB := hB) hnull G).initial

end
end MindFormal.A897NativeProbability
