import MindFormal.Tools.A617Settling.FiniteEnergy
set_option linter.style.header false

/-! The joint simple-process stochastic sums and energies converge to their
actual original-filtration integrals, on grids containing any fixed test times. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem simpleVec_ae (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (V : J → bdd ℱ T) :
    (itoVec hB T (fun j ↦ emb μ T (V j)) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ∑ j, simpleIto B j (V j).val T ω := by
  have hj j : (ito hB j T (emb μ T (V j)) : Ω → ℝ) =ᵐ[μ]
      simpleIto B j (V j).val T := by
    simpa only [ito, itoAt_emb] using coeFn_stoppedLM hB j T T (V j)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ ito hB j T (emb μ T (V j))),
    ae_all_iff.mpr hj] with ω hω hh
  exact hω.trans (Finset.sum_congr rfl fun j _ ↦ hh j)

theorem simpleVec_tendsto (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (V : ℕ → J → bdd ℱ T) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (hf : ∀ j, Tendsto (fun n ↦ emb μ T (V n j)) atTop (𝓝 (f j))) :
    TendstoInMeasure μ (fun n ω ↦ ∑ j, simpleIto B j (V n j).val T ω)
      atTop (itoVec hB T f : Ω → ℝ) := by
  have hl : Tendsto (fun n ↦ itoVec hB T (fun j ↦ emb μ T (V n j)))
      atTop (𝓝 (itoVec hB T f)) := by
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      ((ito hB j T).continuous.tendsto (f j)).comp (hf j)
  exact TendstoInMeasure.congr_left (fun n ↦ simpleVec_ae hB T (V n))
    (tendstoInMeasure_of_tendsto_Lp hl)

theorem gridSum_tendsto (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (V : ℕ → J → bdd ℱ T) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (D : Finset ℝ≥0)
    (hf : ∀ j, Tendsto (fun n ↦ emb μ T (V n j)) atTop (𝓝 (f j))) :
    TendstoInMeasure μ
      (fun n ↦ BrownianFiltration.gridSum B (bandTime (fun j ↦ (V n j).val) T D)
        (bandValue (fun j ↦ (V n j).val) T D)
        ((bandGrid (fun j ↦ (V n j).val) T D).card - 1))
      atTop (itoVec hB T f : Ω → ℝ) := by
  apply TendstoInMeasure.congr_left _ (simpleVec_tendsto hB T V f hf)
  intro n
  apply Eventually.of_forall
  intro ω
  have h := simpleIto_eq_gridSum (B := B) (fun j ↦ (V n j).val) T D
    (k := (bandGrid (fun j ↦ (V n j).val) T D).card - 1) le_rfl ω
  simpa only [bandTime_last] using h

theorem gridEnergy_tendsto (T : ℝ≥0) (V : ℕ → J → bdd ℱ T)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (D : Finset ℝ≥0)
    (hf : ∀ j, Tendsto (fun n ↦ emb μ T (V n j)) atTop (𝓝 (f j))) :
    TendstoInMeasure μ
      (fun n ↦ BrownianFiltration.gridBracket (bandTime (fun j ↦ (V n j).val) T D)
        (bandValue (fun j ↦ (V n j).val) T D)
        ((bandGrid (fun j ↦ (V n j).val) T D).card - 1))
      atTop (rowEnergyPath (finiteRow T f) T) := by
  exact TendstoInMeasure.congr_left (fun n ↦ finiteSimple_energy T (V n) D)
    (rowEnergy_tendsto _ _ (finiteRow_tendsto T _ f hf) T)

end
end MindFormal.A617Settling
