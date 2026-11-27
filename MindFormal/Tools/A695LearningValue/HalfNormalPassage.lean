import MindFormal.Tools.A695LearningValue.RecallMixture
import MindFormal.Tools.ReflectedOU.Moments

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory ReflectedOU Filter Topology
open DeterministicBrownianShift.Joint
open scoped NNReal

theorem halfNormal_singleton {σ : ℝ} (hσ : 0 < σ) (α : ℝ) :
    halfNormal σ {α} = 0 := by
  have hv : (σ^2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  let : NullSingletonClass (gaussianReal 0 (σ^2).toNNReal) := nullSingletonClass_gaussianReal hv
  rw [halfNormal,Measure.map_apply measurable_abs (measurableSet_singleton α)]
  apply measure_mono_null (t := ({α} ∪ {-α} : Set ℝ)) ?_
    (measure_union_null (measure_singleton α) (measure_singleton (-α)))
  intro x hx
  change |x| = α at hx
  rcases le_total 0 x with hx0 | hx0
  · exact Or.inl (by simpa only [mem_singleton_iff,abs_of_nonneg hx0] using hx)
  · exact Or.inr (by
      rw [abs_of_nonpos hx0] at hx
      simpa only [mem_singleton_iff] using neg_eq_iff_eq_neg.mp hx)

theorem halfNormal_mass_below {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    0 < halfNormal σ (Ico 0 α) := by
  have hv : (σ^2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  by_contra hn
  have hz := nonpos_iff_eq_zero.mp (not_lt.mp hn)
  rw [halfNormal,Measure.map_apply measurable_abs measurableSet_Ico] at hz
  have hg : gaussianReal 0 (σ^2).toNNReal (Ioo 0 α) = 0 := by
    apply measure_mono_null _ hz
    intro x hx
    change |x| ∈ Ico 0 α
    rw [abs_of_pos hx.1]
    exact ⟨hx.1.le,hx.2⟩
  have hh := gaussianReal_absolutelyContinuous' 0 hv hg
  have hpos : 0 < volume (Ioo (0 : ℝ) α) := by simp [hα]
  exact hpos.ne' hh

variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

def probeMaximum (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (γ K : ℝ) (j : J)
    (p : ℝ × Ω) : ℝ :=
  pathMaximum (centeredOU H p.1 γ (K • recallForcing (H : ℝ)) (sourcePaths hB H p.2 j))

omit [Finite J] [IsProbabilityMeasure μ] in
theorem probeMaximum_measurable (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (γ K : ℝ) (j : J) : Measurable (probeMaximum hB H γ K j) :=
  (pathMaximum_continuous (H : ℝ)).measurable.comp
    ((centeredOU_joint_continuous H γ).measurable.comp
      (measurable_fst.prodMk (measurable_const.prodMk
        (((measurable_pi_apply j).comp (sourcePaths_measurable hB H)).comp measurable_snd))))

omit [Finite J] [IsProbabilityMeasure μ] in
theorem probeMaximum_start_continuous (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (γ K : ℝ) (j : J) (ω : Ω) :
    Continuous (fun a : ℝ ↦ probeMaximum hB H γ K j (a,ω)) := by
  change Continuous (fun a : ℝ ↦ pathMaximum (centeredOU H a γ
    (K • recallForcing (H : ℝ)) (sourcePaths hB H ω j)))
  have hp : Continuous (fun a : ℝ ↦ (a,
      (K • recallForcing (H : ℝ),sourcePaths hB H ω j))) :=
    continuous_id.prodMk continuous_const
  have hc : Continuous (fun a : ℝ ↦ centeredOU H a γ
      (K • recallForcing (H : ℝ)) (sourcePaths hB H ω j)) :=
    (centeredOU_joint_continuous H γ).comp hp
  exact (pathMaximum_continuous (H : ℝ)).comp hc

def normalStartPair (σ : ℝ) (p : ℝ × Ω) : ℝ × Ω :=
  (Real.sqrt 2*σ*|p.1|,p.2)

omit [Finite J] [IsProbabilityMeasure μ] in
theorem normalStartPair_measurable (σ : ℝ) : Measurable (normalStartPair (Ω := Ω) σ) := by
  unfold normalStartPair
  fun_prop

omit [Finite J] in
theorem normalStartPair_law {σ : ℝ} (hσ : 0 ≤ σ) :
    HasLaw (normalStartPair (Ω := Ω) σ) ((halfNormal σ).prod μ)
      ((gaussianReal 0 (1/2)).prod μ) := by
  refine ⟨(normalStartPair_measurable σ).aemeasurable,?_⟩
  have he : Prod.map (fun x : ℝ ↦ Real.sqrt 2*σ*|x|) (id : Ω → Ω) =
      normalStartPair (Ω := Ω) σ := by funext ⟨x,ω⟩; rfl
  have hp := Measure.map_prod_map (gaussianReal 0 (1/2)) μ
    (by fun_prop : Measurable (fun x : ℝ ↦ Real.sqrt 2*σ*|x|)) measurable_id
  rw [he,halfNormal_scale hσ,Measure.map_id] at hp
  exact hp.symm

theorem normalProbe_no_atom (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (j : J) {γ α σ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hσ : 0 < σ)
    (K : ℝ) : ((gaussianReal 0 (1/2)).prod μ)
      {p | probeMaximum hB H γ K j (normalStartPair σ p)=α}=0 := by
  have he := (normalStartPair_law (μ := μ) hσ.le).measure_eq
    (p := fun p ↦ probeMaximum hB H γ K j p=α)
    (measurableSet_eq_fun (probeMaximum_measurable hB H γ K j) measurable_const)
  apply he.trans
  exact ou_mixture_no_atom hB H j (halfNormal σ) hγ hα
    (by
      rw [halfNormal]
      exact (ae_map_iff measurable_abs.aemeasurable measurableSet_Ici).mpr
        (.of_forall fun x ↦ abs_nonneg x))
    (halfNormal_singleton hσ α) (K • recallForcing (H : ℝ)) (by simp [recallForcing_zero])

set_option maxHeartbeats 800000 in
-- Joint continuity crosses the two compact path spaces and their source map.
/-- Half-normal entering laws are represented on one Gaussian ground.
Continuity of the complete reflected map and the positive-level no-atom
theorem give passage convergence, including the random entering state. -/
theorem halfNormal_probe_tendsto (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (j : J) {γ α σ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hσ : 0 < σ)
    (K : ℝ) (σn : ℕ → ℝ) (hn : Tendsto σn atTop (𝓝 σ)) :
    Tendsto (fun n ↦ ((gaussianReal 0 (1/2)).prod μ).real
      {p | α ≤ probeMaximum hB H γ K j (normalStartPair (σn n) p)}) atTop
      (𝓝 (((gaussianReal 0 (1/2)).prod μ).real
        {p | α ≤ probeMaximum hB H γ K j (normalStartPair σ p)})) := by
  let ν := (gaussianReal 0 (1/2)).prod μ
  have hm := probeMaximum_measurable hB H γ K j
  have hl (p : ℝ × Ω) : Tendsto
      (fun n ↦ probeMaximum hB H γ K j (normalStartPair (σn n) p)) atTop
      (𝓝 (probeMaximum hB H γ K j (normalStartPair σ p))) := by
    have ha := (hn.const_mul (Real.sqrt 2)).mul_const |p.1|
    have hp : Tendsto (fun n ↦ (Real.sqrt 2*σn n*|p.1|,
        (K • recallForcing (H : ℝ),sourcePaths hB H p.2 j))) atTop
        (𝓝 (Real.sqrt 2*σ*|p.1|,(K • recallForcing (H : ℝ),sourcePaths hB H p.2 j))) :=
      ha.prodMk_nhds tendsto_const_nhds
    have hc : Tendsto (fun n ↦ centeredOU H (Real.sqrt 2*σn n*|p.1|) γ
        (K • recallForcing (H : ℝ)) (sourcePaths hB H p.2 j)) atTop
        (𝓝 (centeredOU H (Real.sqrt 2*σ*|p.1|) γ
          (K • recallForcing (H : ℝ)) (sourcePaths hB H p.2 j))) :=
      ((centeredOU_joint_continuous H γ).tendsto _).comp hp
    simpa only [probeMaximum,normalStartPair,Function.comp_def] using
      ((pathMaximum_continuous (H : ℝ)).tendsto _).comp hc
  have hz : ν {p | probeMaximum hB H γ K j (normalStartPair σ p) = α} = 0 := by
    have he := (normalStartPair_law (μ := μ) hσ.le).measure_eq
      (p := fun p ↦ probeMaximum hB H γ K j p = α)
      (measurableSet_eq_fun hm measurable_const)
    apply he.trans
    exact ou_mixture_no_atom hB H j (halfNormal σ) hγ hα
      (by
        rw [halfNormal]
        exact (ae_map_iff measurable_abs.aemeasurable measurableSet_Ici).mpr
          (.of_forall fun x ↦ abs_nonneg x))
      (halfNormal_singleton hσ α) (K • recallForcing (H : ℝ)) (by simp [recallForcing_zero])
  have ht := passage_measure_tendsto ν atTop
    (fun n p ↦ probeMaximum hB H γ K j (normalStartPair (σn n) p))
    (fun p ↦ probeMaximum hB H γ K j (normalStartPair σ p)) α
    (fun n ↦ hm.comp (normalStartPair_measurable (σn n)))
    (hm.comp (normalStartPair_measurable σ)) (.of_forall hl) hz
  exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp ht

end
end MindFormal.A695LearningValue
