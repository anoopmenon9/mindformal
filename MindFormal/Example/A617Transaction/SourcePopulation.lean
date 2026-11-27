import MindFormal.Example.A617Transaction.SourcePerturbation
import MindFormal.Example.A617Transaction.SourceQuestion
import MindFormal.Tools.A617Transaction.SourceSamples
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A617Transaction.Source
noncomputable section
open Set MeasureTheory OmissionTests
open scoped NNReal BigOperators

def sourceReceiver (i : Fin 2) : Fin 6 := ⟨i.val,lt_trans i.isLt (by decide)⟩

theorem reference_source_gain {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    (∀ i : Fin 2,0 < mindRelation (referenceState D t) (sourceReceiver i) 2-
      mindRelation (referenceState D 0) (sourceReceiver i) 2) ∧
    (∀ i : Fin 2,mindRelation (referenceState D t) (sourceReceiver i) 2-
      mindRelation (referenceState D 0) (sourceReceiver i) 2=
        D*(1-Real.exp (-(1/2:ℝ)*tc7Levels (sourceReceiver i)*t))) := by
  have hc (i : Fin 2) : perturbation D (sourceReceiver i) 2=-D := by
    rw [perturbation,twoColumnDeficit_cue tc7Levels (by decide)]
    have hi : sourceReceiver i < (2:Fin 6) := i.isLt
    simp [deficit,hi]
  constructor
  · intro i
    apply compensatedRow_positive_increment 1 (1/2) tc7Levels (tc7Drives (sourceReceiver i)) (tc7Levels (sourceReceiver i))
      (perturbation D (sourceReceiver i)) 2 (by norm_num) (by norm_num) (tc7Levels_properties.1 (sourceReceiver i)) hD ht (hc i)
  · intro i
    change compensatedRow 1 (1/2) tc7Levels (tc7Drives (sourceReceiver i)) (tc7Levels (sourceReceiver i)) (perturbation D (sourceReceiver i)) t 2-
      compensatedRow 1 (1/2) tc7Levels (tc7Drives (sourceReceiver i)) (tc7Levels (sourceReceiver i)) (perturbation D (sourceReceiver i)) 0 2=_
    rw [compensatedRow_increment _ _ _ _ _ _ _ (hc i)]
    congr 3
    ring

def referenceContrast (D t : ℝ) : ℝ :=
  mindRelation (referenceState D t) 0 2-mindRelation (referenceState D t) 1 2

theorem reference_contrast (D t : ℝ) :
    referenceContrast D t=sourceContrast (referenceContrast D 0) 1 1 D D (3/50) (1/20) t := by
  have hc (i : Fin 2) : perturbation D (sourceReceiver i) 2=-D := by
    rw [perturbation,twoColumnDeficit_cue tc7Levels (by decide)]
    have hi : sourceReceiver i < (2:Fin 6) := i.isLt
    simp [deficit,hi]
  have hi (i : Fin 2) := compensatedRow_increment 1 (1/2) tc7Levels (tc7Drives (sourceReceiver i))
    (tc7Levels (sourceReceiver i)) (perturbation D (sourceReceiver i)) 2 (hc i) t
  have h0 := hi 0
  have h1 := hi 1
  norm_num [tc7Levels,sourceReceiver,neg_mul] at h0 h1
  dsimp only [referenceContrast,referenceState,mindRelation,tc7State,Sum.elim_inl]
  dsimp only [sourceContrast]
  norm_num only [one_mul,tc7Levels,Fin.val_zero,Fin.val_one,Nat.cast_ofNat] at *
  simp only [neg_mul] at *
  linarith

theorem reference_repetitions {D : ℝ} (hD : 0 < D) :
    referenceContrast D 0 < referenceContrast D sourceCycle ∧
    referenceContrast D (2*sourceCycle) < referenceContrast D sourceCycle := by
  rw [reference_contrast D sourceCycle,reference_contrast D (2*sourceCycle)]
  simpa only [sourceContrast,mul_zero,Real.exp_zero,sub_self,mul_one,mul_zero,
    zero_mul,add_zero,sub_zero] using source_repetition_samples (referenceContrast D 0) hD

private theorem finite_positive_lower_bound {K : Type*} [Finite K] [Nonempty K]
    (f : K → ℝ) (hf : ∀ k,0 < f k) : ∃ r : ℝ,0 < r ∧ ∀ k,r ≤ f k := by
  classical
  let := Fintype.ofFinite K
  obtain ⟨k,hk,hm⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨f k,hf k,fun j ↦ hm j (Finset.mem_univ j)⟩

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε)

/-- One positive amplitude and one initial-bias radius work for every
member of a finite protocol family. Sources, mind coefficients and bias
distribution need not be changed when the repetition count changes. -/
theorem finite_parameters {K : Type*} [Finite K] [Nonempty K]
    (D : ℝ) (H : K → ℝ≥0) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (L : K → ℝ) (ρ r : ℝ),0 < ρ ∧ 0 < r ∧ ∀ k,
      0 < L k ∧ sourceExcursionFailure (H k) (fun _ : Unit ↦ L k) < η ∧
      ρ ≤ noise hν hlam ε hε D δ (L k) (H k) ∧ r ≤ biasRadius hν hlam ε hε D δ (H k) := by
  classical
  choose L hL hbill using fun k ↦ source_levels (H k) hη
  obtain ⟨ρ,hρ,hρb⟩ := finite_positive_lower_bound
    (fun k ↦ noise hν hlam ε hε D δ (L k) (H k))
    (fun k ↦ noise_pos hν hlam ε hε D hδ (hL k) (H k))
  obtain ⟨r,hr,hrb⟩ := finite_positive_lower_bound
    (fun k ↦ biasRadius hν hlam ε hε D δ (H k))
    (fun k ↦ biasRadius_pos hν hlam ε hε D hδ (H k))
  exact ⟨L,ρ,r,hρ,hr,fun k ↦ ⟨hL k,hbill k,hρb k,hrb k⟩⟩

/-- Native finite-prefix perturbations for all three repetition counts,
on the SAME original ground with the SAME initial bias and positive mind.
The later query callbacks are actual causal-world inputs, not focus/state
commands. Any post-acquisition source test still pays its printed S4--S7
read/retention, qualification, rival and earlier-record margins. -/
theorem finite_active_family {K Ω : Type*} [Finite K] [Nonempty K] [MeasurableSpace Ω]
    (D : ℝ) (H : K → ℝ≥0) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ρ r : ℝ,∃ hρ : 0 < ρ,0 < r ∧
      ∀ (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
        (θ : Ω → ℝ) (hθ : Measurable[G.filtration 0] θ),
        (∀ ω,|θ ω| ≤ r) →
        ∀ (f : K → ℝ × FiniteActionHistory (Fin 6) → Fin 6 → ℝ)
          (hf : ∀ k,Measurable (f k)) (U : K → ℝ) (hU : ∀ k,0 ≤ U k)
          (hfb : ∀ k h i,0 ≤ f k h i ∧ f k h i ≤ U k),
          ∃ good : K → Set Ω,∀ k,
            let E := nativeExperiment hν hlam ε hε D ρ hρ (H k) (f k) (hf k) (U k) (hU k) (hfb k) G hG θ hθ
            MeasurableSet (good k) ∧ good k ⊆ {ω | E.data.toPhysicalBrownianData.Good ω} ∧
            1-η ≤ G.μ.real (good k) ∧ ∀ ω ∈ good k,∀ t ∈ Icc 0 (H k:ℝ),
              ‖(E.data.toPhysicalBrownianData.globalData ω).state t-referenceState D t‖ < δ ∧
              (E.data.toPhysicalBrownianData.globalData ω).pulse t=heldMode (some 0) ∧
              (E.data.toPhysicalBrownianData.globalData ω).input t=0 := by
  obtain ⟨L,ρ,r,hρ,hr,hp⟩ := finite_parameters hν hlam ε hε D H hδ hη
  refine ⟨ρ,r,hρ,hr,?_⟩
  intro G hG θ hθ hθb f hf U hU hfb
  have hall (k : K) := active_acquisition hν hlam ε hε D ρ hρ hδ (hp k).1
    (H k) (f k) (hf k) (U k) (hU k) (hfb k) G hG θ hθ (hp k).2.2.1
    (fun ω ↦ (hθb ω).trans (hp k).2.2.2)
  choose good hgm hgs hmass hstate using hall
  refine ⟨good,fun k ↦ ⟨hgm k,hgs k,?_,hstate k⟩⟩
  exact (show 1-η ≤ 1-min 1 (sourceExcursionFailure (H k) (fun _ : Unit ↦ L k)) by
    linarith [min_le_right (1:ℝ) (sourceExcursionFailure (H k) (fun _ : Unit ↦ L k)),(hp k).2.1]).trans (hmass k)

end
end MindFormal.A617Transaction.Source
