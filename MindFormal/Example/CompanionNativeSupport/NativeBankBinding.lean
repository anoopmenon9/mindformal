import MindFormal.Example.CompanionNativeSupport.SourceExchangeability
import MindFormal.Example.CompanionNativeSupport.ReleaseRemoval
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue A699Shared A705SupportPrograms
open AccessibleOutcome DeterministicBrownianShift.Joint
open scoped NNReal
open A617PaperConsumers.Formation (Billed billedRow)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem marginal_sources (G : EquationGround Ω (Bool × Coord)) (c : CouplingParameter) :
    (fun ω ↦ marginalPaths c (sourcePaths (groundBrownian G) horizon ω)) =ᵐ[G.μ]
      sourcePaths (originalBrownian (coupledGround G c)) horizon :=
  coupled_compact_sources G c horizon

theorem native_time_binding (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter) :
    ∀ᵐ ω ∂G.μ, ∀ race,
      firstTime ((experiment (coupledGround G c)
        (coupledGround_completed G hG c)).supportHistory ω) race =
      sourceTime race c (sourcePaths (groundBrownian G) horizon ω) := by
  filter_upwards [marginal_sources G c,
    original_history_binding (coupledGround G c) (coupledGround_completed G hG c)]
      with ω hs hh race
  change ((nativeActionHistory _).val 0).1 = _
  rw [hh race]
  change _ = originalPathSystem.recordTime horizon
    (marginalPaths c (sourcePaths (groundBrownian G) horizon ω)) race 0
  rw [hs]
  rfl

theorem original_driver_paths (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    ∀ᵐ ω ∂B.μ, ∀ t : HorizonTime (horizon : ℝ), ∀ j : NoiseRows,
      ((experiment B hB).supportHistory ω).driver ⟨t,t.property.1⟩ (noisyIndex j) =
        loadedCompactPath Shared.amplitude horizon
          (sourcePaths (originalBrownian B) horizon ω (noisyIndex j)) t := by
  have hm : ∀ᵐ ω ∂B.μ, ∀ j t,
      continuousSource (originalBrownian B) j t ω = B.brownian j t ω :=
    ae_all_iff.mpr fun j ↦ (B.isBrownian j).mk_ae_forall_eq
  have hz : ∀ᵐ ω ∂B.μ, ∀ j, B.brownian j 0 ω = 0 :=
    ae_all_iff.mpr fun j ↦ (B.isBrownian j).eval_zero_ae_eq_zero
  filter_upwards [hm,hz,original_driver_noisy B hB] with ω hm hz hd t j
  have he := congrArg (fun z ↦ z (noisyIndex j)) (hd ⟨t,t.property.1⟩ t.property.2)
  have hl (a : NoiseRows → ℝ) : fullLoading (Λ := Unit) originalLoading a (noisyIndex j) =
      Shared.amplitude * a j := by
    rcases j with ij | (i | iba) <;> rfl
  rw [hl] at he
  simpa only [loadedCompactPath,ContinuousMap.coe_mk,sourcePaths,BrownianTube.horizonPath,
    hm,hz,sub_zero] using he

theorem native_tube_iff (R : PhysicalGlobalData 6 2 Unit Unit)
    (w : CompactSources horizon Coord)
    (hd : ∀ t : HorizonTime (horizon : ℝ), ∀ j : NoiseRows,
      R.driver ⟨t,t.property.1⟩ (noisyIndex j) =
        loadedCompactPath Shared.amplitude horizon (w (noisyIndex j)) t) :
    singleTube w ↔ ∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
      |R.driver t.toNNReal (billedRow d)| ≤ radius := by
  have hidx (j : NoiseRows) : billedRow j = noisyIndex j := by
    rcases j with ij | (i | iba) <;> rfl
  simp_rw [hidx]
  constructor
  · intro hh t ht j
    let s : HorizonTime (horizon : ℝ) := ⟨t,ht⟩
    have hs : (⟨(s : ℝ),s.property.1⟩ : ℝ≥0) = t.toNNReal :=
      Subtype.ext (Real.coe_toNNReal t ht.1).symm
    have hp := hd s j
    rw [hs] at hp
    change |R.driver t.toNNReal (noisyIndex j)| ≤ radius
    rw [hp,← Real.norm_eq_abs]
    exact ((ContinuousMap.norm_coe_le_norm _ s).trans (hh j))
  · intro hh j
    apply (ContinuousMap.norm_le _ (by norm_num [radius])).mpr
    intro t
    have ht : (⟨(t : ℝ),t.property.1⟩ : ℝ≥0) = (t : ℝ).toNNReal :=
      Subtype.ext (Real.coe_toNNReal _ t.property.1).symm
    rw [← hd t j,ht,Real.norm_eq_abs]
    exact hh t t.property j

/-- The canonical symmetric source tube equals the actual native paired
good tube almost surely, including every original innovation coordinate. -/
theorem native_paired_tube_binding (G : EquationGround Ω (Bool × Coord))
    (hG : CompletedEquationGround G) (c : CouplingParameter) :
    ∀ᵐ ω ∂G.μ, pairedTube c (sourcePaths (groundBrownian G) horizon ω) ↔
      PairedGood G hG c ω := by
  filter_upwards [marginal_sources G identicalParameter,marginal_sources G c,
    original_driver_paths (coupledGround G identicalParameter)
      (coupledGround_completed G hG identicalParameter),
    original_driver_paths (coupledGround G c) (coupledGround_completed G hG c),
    physicalBrownian_good_ae (experiment (coupledGround G identicalParameter)
      (coupledGround_completed G hG identicalParameter)).own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae (experiment (coupledGround G c)
      (coupledGround_completed G hG c)).own.data.toPhysicalNoiseData]
      with ω h0 h1 hd0 hd1 hg0 hg1
  have hb0 := native_tube_iff _ _ hd0
  have hb1 := native_tube_iff _ _ hd1
  change (singleTube _ ∧ singleTube _) ↔ (_ ∧ _ ∧ _)
  rw [h0,h1,hb0,hb1]
  exact ⟨fun h ↦ ⟨hg0,hg1,fun t ht j ↦ ⟨h.1 t ht j,h.2 t ht j⟩⟩,
    fun h ↦ ⟨fun t ht j ↦ (h.2.2 t ht j).1,fun t ht j ↦ (h.2.2 t ht j).2⟩⟩

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
