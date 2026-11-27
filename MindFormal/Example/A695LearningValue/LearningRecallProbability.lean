import MindFormal.Example.A695LearningValue.LearningRecallError

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory ProbabilityTheory ReflectedOU Filter Topology
open A595Carried A595Carried.Omission
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B)

def limitingRecall (L : ℝ≥0) (γ C α : ℝ) : ℝ :=
  ((halfNormal (γ/Real.sqrt 2)).prod B.μ).real
    {p | α ≤ probeMaximum (mixedSourceGround B) L γ C (.inr (.inl 1)) p}

/-- The limiting read is the moving-target passage instrument averaged
against the entering reflected OU distribution derived from the actual blank. -/
theorem limitingRecall_strict (L : ℝ≥0) (hL : 0 < L)
    {γ α C D : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hCD : C < D) :
    limitingRecall B L γ C α < limitingRecall B L γ D α := by
  let := B.probability
  have hσ : 0 < γ/Real.sqrt 2 := div_pos hγ (Real.sqrt_pos.2 (by norm_num))
  exact recall_mixture_probability_strict (mixedSourceGround B) L hL (.inr (.inl 1))
    (halfNormal (γ/Real.sqrt 2)) hγ hα hCD (halfNormal_mass_below hσ hα)

set_option maxHeartbeats 800000 in
-- Typed maps keep the two continuous-path spaces out of elaboration searches.
/-- Native recall converges with positive activity noise retained at its
actual scale. Every comparison path uses adjacent windows of the original row;
all other writers, traces, values and possible native events are charged. -/
theorem sequence_recall_tendsto (D : Display 2) (a L : ℝ≥0)
    {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hblank : ∀ u : ℝ, (a : ℝ) < u → D.input u=0) :
    Tendsto (fun n ↦ B.μ.real {z | α ≤ sequenceMaximum B hB D a L hγ n z}) atTop
      (𝓝 (limitingRecall B L γ (trainedCoefficient D a) α)) := by
  let := B.probability
  let C := trainedCoefficient D a
  let ν := (gaussianReal 0 (1/2)).prod B.μ
  let σ := γ/Real.sqrt 2
  let σn := fun n ↦ chi 1 γ (recallLast n)
  let Z := fun n (p : ℝ × Ω) ↦ probeMaximum (mixedSourceGround B) L γ C
    (.inr (.inl 1)) (normalStartPair (σn n) p)
  let W := fun p : ℝ × Ω ↦ probeMaximum (mixedSourceGround B) L γ C
    (.inr (.inl 1)) (normalStartPair σ p)
  have hσ : 0 < σ := div_pos hγ (Real.sqrt_pos.2 (by norm_num))
  have hn : Tendsto σn atTop (𝓝 σ) := by
    simpa only [σn,σ,recallLast_coe] using recall_chi_tendsto γ
  have hm := probeMaximum_measurable (mixedSourceGround B) L γ C (.inr (.inl 1))
  have hZ (n : ℕ) : Measurable (Z n) := hm.comp (normalStartPair_measurable (σn n))
  have hW : Measurable W := hm.comp (normalStartPair_measurable σ)
  have hl : ∀ᵐ p ∂ν, Tendsto (fun n ↦ Z n p) atTop (𝓝 (W p)) := by
    apply ae_of_all
    intro p
    have ha := (hn.const_mul (Real.sqrt 2)).mul_const |p.1|
    exact ((probeMaximum_start_continuous (mixedSourceGround B) L γ C
      (.inr (.inl 1)) p.2).tendsto _).comp ha
  have hz : ν {p | W p=α}=0 :=
    normalProbe_no_atom (mixedSourceGround B) L (.inr (.inl 1)) hγ hα hσ C
  have hLaw (n : ℕ) : IdentDistrib
      (windowProbeMaximum (mixedSourceGround B) (recallMid a n) (recallLast n)
        L γ C (.inr (.inl 1))) (Z n) B.μ ν := by
    refine window_probe_identDistrib (mixedSourceGround B) hB _ _ _ ?_ hγ C _
    change (0 : ℝ) < (recallLast n : ℝ)
    rw [recallLast_coe]
    exact mul_pos (by norm_num) (recallStep_pos n)
  have ht := passage_transfer_tendsto B.μ ν
    (sequenceMaximum B hB D a L hγ)
    (fun n ↦ windowProbeMaximum (mixedSourceGround B) (recallMid a n) (recallLast n)
      L γ C (.inr (.inl 1))) Z W α hZ hW hl hz hLaw
    (sequenceError a L γ C) (recall_error_tendsto a L γ C)
    (sequenceBad B hB D a L hγ) (sequenceBad_tendsto B hB D a L hγ)
    (sequence_maximum_error B hB D a L hγ hblank)
  have he : ν.real {p | α ≤ W p}=limitingRecall B L γ C α :=
    (normalStartPair_law (μ := B.μ) hσ.le).measureReal_eq
      (measurableSet_le measurable_const hm)
  simpa only [he] using ht

/-- Distinct complete training coefficients yield a strict recall order
at sufficiently small finite positive parameters, on the original native runs. -/
theorem sequence_recall_order (D E : Display 2) (a L : ℝ≥0) (hL : 0 < L)
    {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hD : ∀ u : ℝ, (a : ℝ) < u → D.input u=0)
    (hE : ∀ u : ℝ, (a : ℝ) < u → E.input u=0)
    (hDE : trainedCoefficient D a < trainedCoefficient E a) :
    ∀ᶠ n in atTop,
      B.μ.real {z | α ≤ sequenceMaximum B hB D a L hγ n z} <
        B.μ.real {z | α ≤ sequenceMaximum B hB E a L hγ n z} :=
  (sequence_recall_tendsto B hB D a L hγ hα hD).eventually_lt
    (sequence_recall_tendsto B hB E a L hγ hα hE)
    (limitingRecall_strict B L hL hγ hα hDE)

end
end MindFormal.A695LearningValue.LearningLeading
