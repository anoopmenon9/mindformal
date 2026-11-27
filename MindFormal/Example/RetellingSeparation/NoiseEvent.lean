import MindFormal.Example.RetellingSeparation.NoiseSize
import MindFormal.Run.Ground
import MindFormal.Tools.BrownianMaximal
import MindFormal.Tools.SequentialEvents
set_option linter.style.header false

/-! S5. All the synchronous and permutation couplings can use one original
source family. Charging its 255 sources once is stronger than charging 2805
run-coordinate occurrences. The measurable hull also removes the null set
where Brownian continuity or the zero-time identity fails. -/
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

theorem original_noise_event (G : EquationGround Ω Sources)
    {failure : ℝ} (hf : 0 < failure) (hf1 : failure < 1 / 10) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-failure ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ j : Sources,
        Continuous (fun t ↦ G.brownian j t ω) ∧ G.brownian j 0 ω=0 ∧
        ∀ t ≤ horizon, |noiseSize failure * G.brownian j t ω| ≤ innovationAllowance := by
  let := G.probability
  let bad : Sources → Set Ω := fun j ↦
    {ω | innovationAllowance ≤ pathSupAbs (G.brownian j) horizon (noiseSize failure) ω}
  have hb j : G.μ.real (bad j) ≤ failure / 10000 := by
    exact (brownian_maximal_bound (G.isBrownian j) horizon (by norm_num [horizon])
      (noiseSize failure) innovationAllowance (noiseSize_positive hf hf1) allowance_pos).trans_eq
        (by simpa only [neg_div] using noiseSize_calibration hf hf1)
  have hQ : ∀ᵐ ω ∂G.μ, ∀ j : Sources,
      Continuous (fun t ↦ G.brownian j t ω) ∧ G.brownian j 0 ω=0 := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [(G.isBrownian j).cont, (G.isBrownian j).eval_zero_ae_eq_zero]
      with ω hc hz
    exact ⟨hc,hz⟩
  obtain ⟨good,hm,_,hg,hp⟩ := finite_certificate_event G.μ univ MeasurableSet.univ
    (ε := 0) (by simp) bad (fun _ ↦ failure/10000) hb hQ
  have hsum : (∑ _ : Sources, failure/10000) = 255*(failure/10000) := by
    simp []
  have hprice : min (1:ℝ) (0+∑ _ : Sources, failure/10000) ≤ failure := by
    rw [hsum]
    exact (min_le_right _ _).trans (by linarith)
  refine ⟨good,hm,by linarith,?_⟩
  intro ω hω j
  obtain ⟨hq,hn⟩ := hg ω hω
  refine ⟨(hq j).1,(hq j).2,?_⟩
  intro t ht
  have hs : |noiseSize failure * G.brownian j t ω| ≤
      pathSupAbs (G.brownian j) horizon (noiseSize failure) ω := by
    apply le_csSup
    · exact (isCompact_Icc.image ((hq j).1.const_mul _).abs).bddAbove
    · exact ⟨t,⟨bot_le,ht⟩,rfl⟩
  exact hs.trans (le_of_lt (lt_of_not_ge (hn j)))

end
end MindFormal.RetellingSeparation
