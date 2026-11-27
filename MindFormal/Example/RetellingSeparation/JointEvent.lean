import MindFormal.Example.RetellingSeparation.RunEvent
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def originalInnovation (G : EquationGround Ω Sources) (s : ℝ) (t : ℝ≥0)
    (ω : Ω) : Coord → ℝ
  | .inl ij => s*G.brownian (.inl ij) t ω
  | .inr (.inl i) => s*G.brownian (.inr (.inl i)) t ω
  | .inr (.inr (.inl (i,_,_))) => s*G.brownian (.inr (.inr i)) t ω
  | .inr (.inr (.inr _)) => 0

/-- All compared worlds use the same original Brownian family. Increasing
the finite list of streams costs no additional excursion probability: only
null exceptional sets for the solved runs are removed from the one event. -/
theorem joint_run_event {I : Type*} [Finite I]
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    {failure : ℝ} (hf : 0 < failure) (hf1 : failure < 1 / 10)
    (use : I → Use) (sourceQuery high : I → Bool)
    (X : I → PhysicalState 15 1 Unit Unit) :
    let s := noiseSize failure
    let hs := noiseSize_positive hf hf1
    let E := fun i ↦ experiment s hs G hG (use i) (sourceQuery i) (high i) (X i)
    ∃ good : Set Ω, MeasurableSet good ∧ 1-failure ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ i,
        (E i).own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ≤ horizon, ∀ c, |((E i).supportHistory ω).driver t c| ≤ innovationAllowance) ∧
        (∀ t ≤ horizon, ∀ c, ((E i).supportHistory ω).driver t c =
          originalInnovation G s t ω c) := by
  classical
  dsimp only
  let s := noiseSize failure
  let hs := noiseSize_positive hf hf1
  let E := fun i ↦ experiment s hs G hG (use i) (sourceQuery i) (high i) (X i)
  let := G.probability
  obtain ⟨base,hm,hp,hbase⟩ := original_noise_event G hf hf1
  have hQ : ∀ᵐ ω ∂G.μ, ∀ i,
      (E i).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ≤ horizon, ∀ c, (E i).ownPath t ω c = originalInnovation G s t ω c := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [physicalBrownian_good_ae (E i).own.data.toPhysicalNoiseData,
      own_innovations s hs G hG (use i) (sourceQuery i) (high i) (X i)] with ω h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨good,hgm,hsub,hg,hgp⟩ := finite_certificate_event G.μ base hm hp
    (fun _ : Fin 0 ↦ (∅ : Set Ω)) (fun _ ↦ (0:ℝ)) (by intro i; exact i.elim0) hQ
  simp only [Finset.sum_const_zero,add_zero] at hgp
  refine ⟨good,hgm,?_,?_⟩
  · simpa using (le_trans (sub_le_sub_left (min_le_right (1:ℝ) failure) 1) hgp)
  · intro ω hω i
    have hq := (hg ω hω).1 i
    have hid (t : ℝ≥0) (ht : t ≤ horizon) (c : Coord) :
        ((E i).supportHistory ω).driver t c = originalInnovation G s t ω c := by
      rw [(E i).own_driver_eq hq.1,hq.2 t ht c]
    refine ⟨hq.1,?_,hid⟩
    intro t ht c
    rw [hid t ht c]
    rcases c with c | (c | (⟨i,a,b⟩ | c))
    · exact (hbase ω (hsub hω) (.inl c)).2.2 t ht
    · exact (hbase ω (hsub hω) (.inr (.inl c))).2.2 t ht
    · exact (hbase ω (hsub hω) (.inr (.inr i))).2.2 t ht
    · simpa only [originalInnovation,abs_zero] using allowance_pos.le

end
end MindFormal.RetellingSeparation
