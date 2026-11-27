import MindFormal.Example.RetellingSeparation.Experiment
import MindFormal.Example.RetellingSeparation.NoiseEvent
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem run_event (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    {failure : ℝ} (hf : 0 < failure) (hf1 : failure < 1 / 10)
    (use : Use) (sourceQuery high : Bool) (X : PhysicalState 15 1 Unit Unit) :
    let E := experiment (noiseSize failure) (noiseSize_positive hf hf1)
      G hG use sourceQuery high X
    ∃ good : Set Ω, MeasurableSet good ∧ 1-failure ≤ G.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ≤ horizon, ∀ c, |(E.supportHistory ω).driver t c| ≤ innovationAllowance := by
  dsimp only
  let E := experiment (noiseSize failure) (noiseSize_positive hf hf1)
    G hG use sourceQuery high X
  let := G.probability
  obtain ⟨base,hm,hp,hbase⟩ := original_noise_event G hf hf1
  have hQ : ∀ᵐ ω ∂G.μ, E.own.data.toPhysicalNoiseData.Good ω ∧
      ∀ t ≤ horizon, ∀ c, E.ownPath t ω c =
        match c with
        | .inl ij => noiseSize failure*G.brownian (.inl ij) t ω
        | .inr (.inl i) => noiseSize failure*G.brownian (.inr (.inl i)) t ω
        | .inr (.inr (.inl (i,_,_))) => noiseSize failure*G.brownian (.inr (.inr i)) t ω
        | .inr (.inr (.inr _)) => 0 := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
      own_innovations (noiseSize failure) (noiseSize_positive hf hf1)
        G hG use sourceQuery high X] with ω h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨good,hgm,hsub,hg,hgp⟩ := finite_certificate_event G.μ base hm hp
    (fun _ : Fin 0 ↦ (∅ : Set Ω)) (fun _ ↦ (0:ℝ)) (by intro i; exact i.elim0) hQ
  simp only [Finset.sum_const_zero,add_zero] at hgp
  refine ⟨good,hgm,?_,?_⟩
  · simpa using (le_trans (sub_le_sub_left (min_le_right (1:ℝ) failure) 1) hgp)
  · intro ω hω
    have hq := (hg ω hω).1
    refine ⟨hq.1,?_⟩
    intro t ht c
    rw [E.own_driver_eq hq.1, hq.2 t ht c]
    rcases c with c | (c | (⟨i,a,b⟩ | c))
    · exact (hbase ω (hsub hω) (.inl c)).2.2 t ht
    · exact (hbase ω (hsub hω) (.inr (.inl c))).2.2 t ht
    · exact (hbase ω (hsub hω) (.inr (.inr i))).2.2 t ht
    · simpa only [abs_zero] using allowance_pos.le

end
end MindFormal.RetellingSeparation
