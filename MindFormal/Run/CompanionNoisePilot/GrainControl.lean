import MindFormal.Run.CompanionNoisePilot.GrainNoise
import MindFormal.Tools.Skorokhod
import MindFormal.Tools.BrownianTubeSupport
import MindFormal.Tools.BrownianFiltration
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def coarseGrainLoading (γ : ℝ) (ε : Fin 2 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] CoarseGrain :=
  ContinuousLinearMap.pi fun c ↦ ∑ j : Fin 4,
    coarseGrainMatrix γ ε c j • ContinuousLinearMap.proj j

theorem coarseGrainLoading_apply (γ ε) (b : Fin 4 → ℝ) (c) :
    coarseGrainLoading γ ε b c = ∑ j : Fin 4, coarseGrainMatrix γ ε c j * b j := by
  simp [coarseGrainLoading]

def grainControlInverse (γ : ℝ) (ε : Fin 2 → ℝ) : CoarseGrain →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    if j = 0 then (1 / (2 * γ)) • ContinuousLinearMap.proj (.inr (.inl 0))
    else if j = 1 then (1 / 2 : ℝ) • ContinuousLinearMap.proj (.inl (0,0))
    else if j = 2 then (1 / ε 0) • ContinuousLinearMap.proj (.inr (.inr (.inl (0,0,()))))
    else (-1 / ε 1) • ContinuousLinearMap.proj (.inr (.inr (.inl (0,1,()))))

/-- The original four sources span all coarse noisy coordinates. The
trace row is zero and is recovered only when the proposed D4 innovation is zero. -/
theorem grain_loading_inverse {γ : ℝ} {ε : Fin 2 → ℝ}
    (hγ : γ ≠ 0) (hε : ∀ i, ε i ≠ 0) (s : CoarseGrain)
    (hs : ∀ i l, mindTrace s i l = 0) :
    coarseGrainLoading γ ε (grainControlInverse γ ε s) = s := by
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,h,a⟩ | ⟨i,l⟩))
  all_goals fin_cases i
  · fin_cases j
    simp [coarseGrainLoading_apply,coarseGrainMatrix,grainControlInverse]
  · simp [coarseGrainLoading_apply,coarseGrainMatrix,grainControlInverse]
    field_simp
  · cases a
    fin_cases h <;>
      simp [coarseGrainLoading_apply,coarseGrainMatrix,grainControlInverse]
    all_goals field_simp [hε 0,hε 1]
  · simpa [coarseGrainLoading_apply,coarseGrainMatrix,mindTrace] using (hs 0 l).symm

def grainControl (γ : ℝ) (ε : Fin 2 → ℝ)
    (R : C(HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ), CoarseGrain))
    (j : Fin 4) (t : ℝ≥0) : ℝ :=
  grainControlInverse γ ε (R.IccExtend (by norm_num) (t : ℝ)) j

theorem grainControl_continuous (γ ε R j) : Continuous (grainControl γ ε R j) :=
  (continuous_apply j).comp ((grainControlInverse γ ε).continuous.comp
    ((R.IccExtend (by norm_num)).continuous.comp NNReal.continuous_coe))

theorem grainControl_zero (γ ε) (R : C(HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ), CoarseGrain))
    (hR : R ⟨0, by norm_num, by norm_num⟩ = 0) (j) : grainControl γ ε R j 0 = 0 := by
  change grainControlInverse γ ε (Set.IccExtend (by norm_num) R (0 : ℝ)) j = 0
  rw [show Set.IccExtend (by norm_num) R (0 : ℝ) =
    R ⟨0,by norm_num,by norm_num⟩ from
      Set.IccExtend_val (by norm_num) R ⟨0,by norm_num,by norm_num⟩,hR]
  simp

theorem grainControl_recovers {γ : ℝ} {ε : Fin 2 → ℝ}
    (hγ : γ ≠ 0) (hε : ∀ i, ε i ≠ 0)
    (R : C(HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ), CoarseGrain))
    (hR : ∀ t i l, mindTrace (R t) i l = 0) (t : HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ)) :
    coarseGrainLoading γ ε (fun j ↦ grainControl γ ε R j ⟨t,t.property.1⟩) = R t := by
  change coarseGrainLoading γ ε (grainControlInverse γ ε
    (Set.IccExtend (by norm_num) R (t : ℝ))) = R t
  rw [Set.IccExtend_val]
  exact grain_loading_inverse hγ hε _ (hR t)

/-- Positive full-state tube probability is derived from the original four
independent Brownian sources, including both separate value sources. The
control is constructed by the inverse noisy loading, retaining zero D4 rows. -/
theorem grain_original_control_tube {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {B : Fin 4 → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    {γ : ℝ} {ε : Fin 2 → ℝ} (hγ : γ ≠ 0) (hε : ∀ i, ε i ≠ 0)
    (R : C(HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ), CoarseGrain))
    (hR0 : R ⟨0, by norm_num, by norm_num⟩ = 0)
    (hR : ∀ t i l, mindTrace (R t) i l = 0) {dw : ℝ} (hdw : 0 < dw) :
    0 < μ {ω | ∀ t : HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ),
      ‖constantLoading (coarseGrainMatrix γ ε) B ⟨t,t.property.1⟩ ω - R t‖ ≤ dw} := by
  let L := coarseGrainLoading γ ε
  let r : ℝ := dw / (‖L‖ + 1)
  have hr : 0 < r := div_pos hdw (by positivity)
  have hp := BrownianTube.joint_brownian_translatedTube hB.brownian hB.joint_independent
    (grainControl γ ε R) (grainControl_continuous γ ε R) (grainControl_zero γ ε R hR0)
    (⟨1, by norm_num⟩ : ℝ≥0) (fun _ ↦ r) (fun _ ↦ hr)
  apply hp.trans_le (measure_mono ?_)
  intro ω hω t
  have hn : ‖(fun j ↦ B j ⟨t,t.property.1⟩ ω) -
      (fun j ↦ grainControl γ ε R j ⟨t,t.property.1⟩)‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro j
    exact (hω j ⟨t,t.property.1⟩ (by exact_mod_cast t.property.2)).le
  have he : constantLoading (coarseGrainMatrix γ ε) B ⟨t,t.property.1⟩ ω - R t =
      L ((fun j ↦ B j ⟨t,t.property.1⟩ ω) -
        (fun j ↦ grainControl γ ε R j ⟨t,t.property.1⟩)) := by
    rw [map_sub,grainControl_recovers hγ hε R hR t]
    rfl
  rw [he]
  calc
    ‖L _‖ ≤ ‖L‖ * ‖(fun j ↦ B j ⟨t,t.property.1⟩ ω) -
        (fun j ↦ grainControl γ ε R j ⟨t,t.property.1⟩)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * r := mul_le_mul_of_nonneg_left hn (norm_nonneg L)
    _ ≤ (‖L‖ + 1) * r := by nlinarith [hr.le]
    _ = dw := by dsimp [r]; field_simp

end
end MindFormal.CompanionNoisePilot
