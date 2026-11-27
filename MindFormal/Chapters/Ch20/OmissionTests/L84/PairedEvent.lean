import MindFormal.Chapters.Ch20.OmissionTests.L84.ContinuedEvent
import MindFormal.Chapters.Ch20.OmissionTests.L84.StoppedPrefix
import MindFormal.Chapters.Ch20.OmissionTests.L84.ValueGrowth

set_option linter.style.header false

/-! One measurable event for both actual positive-noise programs.
This combines the native continued examination with the common source
excursion. Its cut-time link separation is a learned conclusion only;
common rest and the later first action are not asserted here. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal Topology

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
variable {Ω : Type*} [MeasurableSpace Ω]

def pairedFailure : ℝ := 2/51+2/41

theorem paired_failure_small : 0 ≤ pairedFailure ∧ pairedFailure < 1/2 := by
  norm_num [pairedFailure]

theorem paired_source_failure : sourceExcursionFailure 5 (fun _ : Unit ↦ 20) ≤ 2/41 := by
  have he : (41 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
  have hi : Real.exp (-40 : ℝ) ≤ 1/41 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  norm_num [sourceExcursionFailure]
  linarith

/-- Both worlds retain their original innovations on this event.
The noise amplitude is fixed once for the common mind, and every required
row is positive. No desired later response or relation is an input. -/
theorem paired_common_event (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    let S := fun b ↦ (pairedExperiment hν hlam G hG (pairedNoise hν hlam)
      (paired_noise_positive hν hlam) b).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ 1-pairedFailure ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ b, (S b).Good ω) ∧
        (∀ b, ∀ t ∈ Icc (0 : ℝ) 5, ∀ j,
          |((S b).globalData ω).driver t.toNNReal j| ≤ 20*pairedNoise hν hlam) ∧
        (∀ t ∈ Icc (0 : ℝ) 3,
          ‖((S true).globalData ω).state t-maskedExamState t‖ ≤ 1/1000 ∧
          ((S true).globalData ω).pulse t = heldMode (some 2)) ∧
        ((S true).globalData ω).W 3 0 2 < 2001 ∧
        3999 < ((S true).globalData ω).W 3 1 3 ∧
        ((S true).globalData ω).W 3 1 3 < 4001 := by
  intro S
  have : IsProbabilityMeasure (S false).μ := G.probability
  obtain ⟨world,hwm,hcm,hcg,hcp⟩ := continued_native_event hν hlam G hG
  let A : Set Ω := {ω | (S false).Good ω}
  have hAm : MeasurableSet A :=
    ((S false).filtration.le 0) _ (physicalBrownian_good_measurable (S false))
  have hAe : ∀ᵐ ω ∂(S false).μ, ω ∈ A := physicalBrownian_good_ae (S false)
  have hmass : 1-(2/51 : ℝ) ≤ (S false).μ.real world := by
    change 1-(2/51 : ℝ) ≤ G.μ.real world
    linarith
  obtain ⟨good,hgm,hsub,hm,hn⟩ := noise_excursion_event (S false).driver
    5 (fun _ ↦ 20) (fun _ ↦ by norm_num) world A hwm hAm hAe hmass
  refine ⟨good,hgm,?_,?_⟩
  · have hf : (S false).driver.failure 5 (fun _ ↦ 20) ≤ 2/41 := paired_source_failure
    have hmin : min 1 ((2/51 : ℝ)+(S false).driver.failure 5 (fun _ ↦ 20)) ≤ pairedFailure :=
      (min_le_right _ _).trans (by dsimp [pairedFailure]; linarith)
    change 1-min 1 ((2/51 : ℝ)+(S false).driver.failure 5 (fun _ ↦ 20)) ≤
      G.μ.real good at hm
    linarith
  · intro ω hω
    have hworld := (hsub hω).1
    have hgood (b : Bool) : (S b).Good ω := by
      cases b
      · exact (hsub hω).2
      · exact hcg ω hworld
    refine ⟨hgood,?_,fun t ht ↦ ⟨(hcp ω hworld).1 t ht |>.1,
      (hcp ω hworld).1 t ht |>.2.1⟩,
      (hcp ω hworld).2.1,(hcp ω hworld).2.2.1,(hcp ω hworld).2.2.2⟩
    intro b t ht j
    have ht5 : t.toNNReal ≤ (5 : ℝ≥0) := by
      exact Real.toNNReal_le_iff_le_coe.mpr ht.2
    have hrow : (S false).driver.allow (fun _ ↦ 20) j ≤ 20*pairedNoise hν hlam := by
      change (∑ _ : Unit, |pairedNoise hν hlam *
        (match j with | .inr (.inr (.inr _)) => 0 | _ => 1)| * 20) ≤ _
      rcases j with j | (j | (j | j)) <;>
        simp [abs_of_pos (paired_noise_positive hν hlam),
          (paired_noise_positive hν hlam).le,mul_comm]
    have hb := (hn ω hω t.toNNReal ht5 j).trans hrow
    have hd : (S b).driver = (S false).driver := rfl
    simpa only [PhysicalNoiseData.globalData,hgood b,dite_true,ContinuousMap.coe_mk,hd]
      using hb

end
end MindFormal.OmissionTests.L84
