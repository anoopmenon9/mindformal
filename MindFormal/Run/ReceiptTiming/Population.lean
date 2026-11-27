import MindFormal.Run.Ground
import MindFormal.Tools.BrownianMaximal

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

/-- One event on all original sources. A union bound pays the source count
once; this estimate uses no independence between people or receipt arms. -/
theorem original_source_tube (G : EquationGround Ω J) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (hH : 0 < H) (ε b : ℝ) (hε : 0 < ε) (hb : 0 < b) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-2*Fintype.card J*Real.exp (-(b^2/(2*H*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ j t, t ≤ H → ε*|G.brownian j t ω| ≤ b := by
  have : IsProbabilityMeasure G.μ := G.probability
  let bad : J → Set Ω := fun j ↦
    {ω | ∃ q : ℚ, b/ε < |G.brownian j (rationalGridTime H q) ω|}
  have hbad (j : J) : MeasurableSet (bad j) := by
    simp only [bad,ofPred_exists]
    apply MeasurableSet.iUnion
    intro q
    exact measurableSet_lt measurable_const
      (((G.adapted j _).mono (G.filtration.le _)).measurable.abs)
  have hp (j : J) : G.μ.real (bad j) ≤ 2*Real.exp (-(b^2/(2*H*ε^2))) := by
    have hs : bad j ⊆ {ω | ∃ t ≤ H, b/ε ≤ |G.brownian j t ω|} := by
      rintro ω ⟨q,hq⟩
      exact ⟨rationalGridTime H q,min_le_right _ _,hq.le⟩
    have hx := brownian_continuous_absolute (G.isBrownian j) H hH (b/ε) (div_pos hb hε)
    have he : -(b/ε)^2/(2*(H:ℝ)) = -(b^2/(2*H*ε^2)) := by field_simp
    rw [he] at hx
    exact (measureReal_mono hs).trans hx
  have hu : G.μ.real (⋃ j,bad j) ≤ 2*Fintype.card J*Real.exp (-(b^2/(2*H*ε^2))) := by
    apply (measureReal_iUnion_fintype_le bad).trans
    calc
      ∑ j,G.μ.real (bad j) ≤ ∑ _ : J,2*Real.exp (-(b^2/(2*H*ε^2))) :=
        Finset.sum_le_sum fun j _ ↦ hp j
      _ = _ := by simp; ring
  let full : Set Ω := {ω | ∀ j,Continuous (fun t ↦ G.brownian j t ω)}
  have ha : ∀ᵐ ω ∂G.μ, ω ∈ full := ae_all_iff.mpr fun j ↦ (G.isBrownian j).cont
  have hn : G.μ fullᶜ = 0 := ae_iff.mp ha
  have hmfull : MeasurableSet full := by
    simpa only [compl_compl] using (G.filtration.le 0 _ (hG fullᶜ hn)).compl
  have hmu : MeasurableSet (⋃ j,bad j) := MeasurableSet.iUnion hbad
  have he : (⋃ j,bad j)ᶜ ∩ full =ᵐ[G.μ] (⋃ j,bad j)ᶜ := by
    filter_upwards [ha] with ω hω
    simp [hω]
  have hmass : G.μ.real ((⋃ j,bad j)ᶜ ∩ full) = 1-G.μ.real (⋃ j,bad j) := by
    rw [measureReal_def,measure_congr he,← measureReal_def,
      measureReal_compl hmu]
    simp
  refine ⟨(⋃ j,bad j)ᶜ ∩ full,hmu.compl.inter hmfull,by rw [hmass]; linarith,?_⟩
  intro ω hω j t ht
  by_contra h
  have hbig : b/ε < |G.brownian j t ω| := (div_lt_iff₀ hε).mpr (by
    simpa [mul_comm] using lt_of_not_ge h)
  obtain ⟨q,hq⟩ := (continuous_crossing_rational_grid (hω.2 j).abs H (b/ε)).mp ⟨t,ht,hbig⟩
  exact hω.1 (mem_iUnion.mpr ⟨j,q,hq⟩)

end
end MindFormal.ReceiptTiming
