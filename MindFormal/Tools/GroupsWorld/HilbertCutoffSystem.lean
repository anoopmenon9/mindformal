import MindFormal.Tools.GroupsWorld.HilbertCutoff
import MindFormal.Tools.GroupsWorld.HilbertLocality
import MindFormal.Tools.GroupsWorld.ContinuousPasting
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Compatible reflected state cutoffs on the original common ground.
Coverage of their exits is a separate nonexplosion conclusion. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLocalCoeff
variable (c : HSLocalCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
  (reflect : PathReflection I) {T : ℝ≥0} {x₀ : Ω → I → ℝ}

theorem truncated_agree_until
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {R S : ℝ≥0} (hRS : R ≤ S) {Z Z' : ℝ≥0 → Ω → I → ℝ}
    (hZ : (c.truncate R).IsSolution (T := T) hB reflect x₀ Z)
    (hZ' : (c.truncate S).IsSolution (T := T) hB reflect x₀ Z') :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ exitTime Z R ω → Z t ω = Z' t ω := by
  apply HSLipschitzCoeff.eq_of_agree_until hB
    (isStoppingTime_exitTime hZ.2.1 hZ.1 R) hnull reflect (c.truncate R) (c.truncate S) hZ hZ'
  exact .of_forall fun ω s hs0 hs ↦
    c.truncate_agree hRS (norm_le_of_le_exitTime (hZ.1 ω) hs0 hs) (s, ω)

theorem exists_cutoff_system
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) :
    ∃ Z : ℕ → ℝ≥0 → Ω → I → ℝ,
      (∀ n : ℕ, (c.truncate n).IsSolution (T := T) hB reflect x₀ (Z n)) ∧
      (∀ n, IsStoppingTime ℱ (exitTime (Z n) n)) ∧
      (∀ n m : ℕ, n ≤ m → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
        (t : WithTop ℝ≥0) ≤ exitTime (Z n) n ω → Z n t ω = Z m t ω) ∧
      (∀ (n : ℕ) (ω : Ω) (s : ℝ≥0), 0 < s →
        (s : WithTop ℝ≥0) ≤ exitTime (Z n) n ω →
          (c.truncate n).drift (s, ω) (Z n s ω) = c.drift (s, ω) (Z n s ω) ∧
            (c.truncate n).amp (s, ω) (Z n s ω) = c.amp (s, ω) (Z n s ω)) := by
  choose Z hZ _ using fun n : ℕ ↦
    (c.truncate n).exists_unique_solution (T := T) hB reflect hnull hx₀ hx₀2
  refine ⟨Z, hZ, fun n ↦ isStoppingTime_exitTime (hZ n).2.1 (hZ n).1 n,
    fun n m hnm ↦ c.truncated_agree_until hB reflect hnull (by exact_mod_cast hnm)
      (hZ n) (hZ m), ?_⟩
  exact fun n ω s hs0 hs ↦
    c.truncate_eq (norm_le_of_le_exitTime ((hZ n).1 ω) hs0 hs) (s, ω)

end HSLocalCoeff

omit [Fintype I] [IsProbabilityMeasure μ] in
theorem exists_continuous_state_pasting [Finite I]
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (Z : ℕ → ℝ≥0 → Ω → I → ℝ) (τ : ℕ → Ω → WithTop ℝ≥0)
    (ha : ∀ n, StronglyAdapted ℱ (Z n))
    (hc : ∀ n, ∀ᵐ ω ∂μ, Continuous fun t ↦ Z n t ω)
    (hcover : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) < τ n ω)
    (hcons : ∀ n m, n ≤ m → ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ τ n ω → Z n t ω = Z m t ω) :
    ∃ X : ℝ≥0 → Ω → I → ℝ, StronglyAdapted ℱ X ∧
      (∀ ω, Continuous fun t ↦ X t ω) ∧
      (∀ᵐ ω ∂μ, ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ n ω → X t ω = Z n t ω) := by
  classical
  let _ := Fintype.ofFinite I
  have hi (i : I) := exists_continuous_pasting hnull (fun n t ω ↦ Z n t ω i) τ
    (fun n t ↦ (continuous_apply i).comp_stronglyMeasurable (ha n t))
    (fun n ↦ (hc n).mono fun ω hω ↦ (continuous_apply i).comp hω) hcover
    (fun n m hnm ↦ (hcons n m hnm).mono fun ω hω t ht ↦ congrFun (hω t ht) i)
  choose X hXa hXc hXread using hi
  refine ⟨fun t ω i ↦ X i t ω, ?_, fun ω ↦ continuous_pi fun i ↦ hXc i ω, ?_⟩
  · intro t
    have hm : ∀ i, StronglyMeasurable[ℱ t] (X i t) := fun i ↦ hXa i t
    let : MeasurableSpace Ω := ℱ t
    exact (measurable_pi_iff.mpr fun i ↦ (hm i).measurable).stronglyMeasurable
  · filter_upwards [ae_all_iff.mpr hXread] with ω hω n t ht
    exact funext fun i ↦ hω i n t ht

end
end MindFormal.GroupsWorld
