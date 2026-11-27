import MindFormal.Example.A695LearningValue.MeanExpectation
import MindFormal.Example.A695LearningValue.MeanSymmetry

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.NativeMean
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def valueRow (i : Fin 4) (b : Fin 2) : Coord := .inr (.inr (.inl (i,b,())))

def valueSource (i : Fin 4) (b : Fin 2) : Sources :=
  A630GameLearning.Source.originalSource (valueRow i b)

variable {Ω : Type*} [MeasurableSpace Ω]

def innovation (noise : ℝ) (B : EquationGround Ω Sources) (b : Fin 2)
    (t : ℝ) (ω : Ω) : ℝ :=
  noise*(B.brownian (valueSource 0 b) t.toNNReal ω-
    B.brownian (valueSource 1 b) t.toNNReal ω)

theorem innovation_integrable (noise : ℝ) (B : EquationGround Ω Sources)
    (b : Fin 2) (t : ℝ) : Integrable (innovation noise B b t) B.μ :=
  (((B.isBrownian _).toIsPreBrownianReal.integrable_eval _).sub
    ((B.isBrownian _).toIsPreBrownianReal.integrable_eval _)).const_mul noise

theorem innovation_mean (noise : ℝ) (B : EquationGround Ω Sources)
    (b : Fin 2) (t : ℝ) : (∫ ω,innovation noise B b t ω ∂B.μ)=0 := by
  unfold innovation
  rw [integral_const_mul,integral_sub
    ((B.isBrownian _).toIsPreBrownianReal.integrable_eval _)
    ((B.isBrownian _).toIsPreBrownianReal.integrable_eval _),
    (B.isBrownian _).toIsPreBrownianReal.integral_eval,
    (B.isBrownian _).toIsPreBrownianReal.integral_eval,sub_self,mul_zero]

/-- This is the actual original-row integral equation, with its
innovation term still present. The two III drifts share the live residual. -/
theorem value_contrast_equation {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B) (b : Fin 2) :
    ∀ᵐ ω ∂B.μ, ∀ t, 0 ≤ t →
      v (native hn B hB false ω) 0 b t-v (native hn B hB false ω) 1 b t=
        (∫ s in (0:ℝ)..t,contrast (native hn B hB false ω) b s)+
          innovation noise B b t ω := by
  filter_upwards [native_fields hn B hB false,native_primary hn B hB false]
    with ω hf hp t ht
  let G := native hn B hB false ω
  have he (i : Fin 4) : v G i b t=
      (∫ s in (0:ℝ)..t,valueDrift G i b s)+
        noise*B.brownian (valueSource i b) t.toNNReal ω := by
    have hh := physicalGlobal_coordinate_equation G t ht (valueRow i b)
    have hs : G.state 0 (valueRow i b)=0 := by rw [native_zero];rfl
    have hw : G.driver t.toNNReal (valueRow i b)=
        noise*B.brownian (valueSource i b) t.toNNReal ω := by
      rw [hf.1]
      rfl
    simp only [valueRow,add_zero] at hh
    change v G i b t=G.state 0 (valueRow i b)+_+G.driver t.toNNReal (valueRow i b) at hh
    rw [hs,zero_add,hw] at hh
    simp_rw [valueDrift_original G (native_drift hn B hB false ω) hp] at hh
    exact hh
  have hI := intervalIntegral.integral_sub (μ:=volume)
    ((valueDrift_continuous G 0 b).intervalIntegrable 0 t)
    ((valueDrift_continuous G 1 b).intervalIntegrable 0 t)
  change _=_+innovation noise B b t ω
  rw [he 0,he 1]
  change _=(∫ s in (0:ℝ)..t,valueDrift G 0 b s-valueDrift G 1 b s)+_
  rw [hI]
  unfold innovation
  ring

theorem original_mean_equation {noise : ℝ} (hn : 0 < noise) (hn1 : noise ≤ 1)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (b : Fin 2) {t : ℝ} (ht : t ∈ Ioc 0 (horizon : ℝ)) :
    ((∫ ω,v (native hn B hB false ω) 0 b t ∂B.μ)-
      (∫ ω,v (native hn B hB false ω) 1 b t ∂B.μ))/t^2=
        ∫ ω,normalizedIntegral hn B hB b t ω ∂B.μ := by
  have hq : Integrable (normalizedIntegral hn B hB b t) B.μ :=
    ((integrable_exponential B (C:=4) (K:=1) (by norm_num)).const_mul 10000).mono'
      (normalized_measurable hn B hB b t).aestronglyMeasurable
      (normalized_bound hn hn1 B hB b ht)
  have hid (ω : Ω) : (∫ s in (0:ℝ)..t,contrast (native hn B hB false ω) b s)=
      t^2*normalizedIntegral hn B hB b t ω := by
    unfold normalizedIntegral
    field_simp [ne_of_gt ht.1]
  have hi : Integrable (fun ω ↦
      ∫ s in (0:ℝ)..t,contrast (native hn B hB false ω) b s) B.μ := by
    simp_rw [hid]
    exact hq.const_mul _
  rw [← integral_sub (native_value_integrable hn hn1 B hB false 0 b ⟨ht.1.le,ht.2⟩)
    (native_value_integrable hn hn1 B hB false 1 b ⟨ht.1.le,ht.2⟩)]
  rw [integral_congr_ae ((value_contrast_equation hn B hB b).mono
    (fun _ hω ↦ hω t ht.1.le)),integral_add hi (innovation_integrable noise B b t),
    innovation_mean,add_zero]
  simp_rw [hid]
  rw [integral_const_mul]
  exact mul_div_cancel_left₀ _ (ne_of_gt (sq_pos_of_pos ht.1))

/-- Same primary deliveries and entering W/v/r, exchanged initial
activities, and distinct genuine native mean curves on the original grounds.
Both ground source families remain independent standard Brownian families. -/
theorem mean_pair_limit {noise : ℝ} (hn : 0 < noise) (hn1 : noise ≤ 1)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B) (b : Fin 2) :
    Tendsto (fun t ↦
      ((∫ ω,v (native hn B hB false ω) 0 b t ∂B.μ)-
        (∫ ω,v (native hn (oppositeGround B) hB true ω) 0 b t ∂B.μ))/t^2)
      (𝓝[>] (0:ℝ)) (𝓝 (drift.η b/160)) := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ((∫ ω,v (native hn B hB false ω) 0 b t ∂B.μ)-
        (∫ ω,v (native hn (oppositeGround B) hB true ω) 0 b t ∂B.μ))/t^2=
        ∫ ω,normalizedIntegral hn B hB b t ω ∂B.μ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num [horizon] : (0:ℝ) < horizon)).filter_mono
        nhdsWithin_le_nhds] with t ht htH
    have hs : (∫ ω,v (native hn (oppositeGround B) hB true ω) 0 b t ∂B.μ)=
        ∫ ω,v (native hn B hB false ω) 1 b t ∂B.μ := by
      apply integral_congr_ae
      filter_upwards [native_swapped hn B hB horizon (by norm_num [horizon])]
        with ω hω
      dsimp only [v]
      rw [hω t ⟨ht.le,htH.le⟩]
      norm_num [ContentPermutation.state,ContentPermutation.coord,mindValue,
        swap,Equiv.swap_apply_def]
    rw [hs]
    exact original_mean_equation hn hn1 B hB b ⟨ht,htH.le⟩
  exact Tendsto.congr' (he.mono (fun _ h ↦ h.symm))
    (normalized_mean_limit hn hn1 B hB b)

theorem mean_pair_strict {noise : ℝ} (hn : 0 < noise) (hn1 : noise ≤ 1)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B) (b : Fin 2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∫ ω,v (native hn (oppositeGround B) hB true ω) 0 b t ∂B.μ) <
        ∫ ω,v (native hn B hB false ω) 0 b t ∂B.μ := by
  have hη : 0 < drift.η b/160 := by rw [drift_eta];split_ifs <;> norm_num
  filter_upwards [(mean_pair_limit hn hn1 B hB b).eventually (Ioi_mem_nhds hη),
    self_mem_nhdsWithin] with t ht ht0
  have hh := (div_pos_iff_of_pos_right (sq_pos_of_pos ht0)).mp ht
  exact sub_pos.mp hh

theorem positive_loading (noise : ℝ) (c : Coord) (hc : traceRow c = false) :
    (constantNoise noise).matrix c (A630GameLearning.Source.originalSource c)=noise := by
  rw [loading_row,hc]
  simp only [Bool.false_eq_true,ite_false,ite_true]

theorem common_entering_bank {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B) (ω : Ω) :
    (∀ i j, mindRelation ((native hn B hB false ω).state 0) i j=
      mindRelation ((native hn (oppositeGround B) hB true ω).state 0) i j) ∧
    (∀ i b, v (native hn B hB false ω) i b 0=
      v (native hn (oppositeGround B) hB true ω) i b 0) ∧
    (∀ i, r (native hn B hB false ω) i 0=
      r (native hn (oppositeGround B) hB true ω) i 0) ∧
    x (native hn B hB false ω) 0 0-x (native hn (oppositeGround B) hB true ω) 0 0=1/8 := by
  dsimp only [v,r,x]
  rw [native_zero,native_zero]
  refine ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ ↦ rfl,?_⟩
  norm_num [start,mindActivity]

end
end MindFormal.A695LearningValue.NativeMean
