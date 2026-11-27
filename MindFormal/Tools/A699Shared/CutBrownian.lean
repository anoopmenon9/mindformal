import MindFormal.Tools.A699Shared.CutFiltration
import MindFormal.Tools.A699Shared.PastVersion
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The past-sample version preserves the complete original Brownian
ground, including cross-source independence and independence from the
whole filtration. No usual-conditions assumption is added. -/
theorem pastVersion_brownian [Countable J] (hB : BrownianFiltration μ ℱ B) :
    BrownianFiltration μ ℱ (fun j ↦ pastVersion (B j)) := by
  have he : ∀ᵐ ω ∂μ, ∀ j t, B j t ω = pastVersion (B j) t ω :=
    (ae_all_iff.mpr fun j ↦ pastVersion_ae (hB.brownian j).cont).mono
      fun _ h j t ↦ (h j t).symm
  refine ⟨fun j ↦ ?_, fun j ↦ (pastVersion_progressive (hB.adapted j)).stronglyAdapted,
    hB.joint_independent.congr (fun j ↦ he.mono fun _ h ↦ funext (h j)), ?_⟩
  · refine ⟨(hB.brownian j).toIsPreBrownianReal.congr (fun t ↦ he.mono fun _ h ↦ h j t), ?_⟩
    filter_upwards [he, (hB.brownian j).cont] with ω hω hc
    simpa only [← hω] using hc
  · intro s
    let F := fun ω (p : J × ℝ≥0) ↦ B p.1 (s + p.2) ω - B p.1 s ω
    let G := fun ω (p : J × ℝ≥0) ↦
      pastVersion (B p.1) (s + p.2) ω - pastVersion (B p.1) s ω
    have hi : @IndepFun Ω Ω (J × ℝ≥0 → ℝ) mΩ (ℱ s) inferInstance id F μ := by
      change Indep (MeasurableSpace.comap id (ℱ s)) (MeasurableSpace.comap F _) μ
      rw [MeasurableSpace.comap_id]
      exact hB.future_independent s
    have hg : F =ᵐ[μ] G := he.mono fun ω h ↦ by
      funext p
      dsimp [F, G]
      rw [h, h]
    have hi' := hi.congr EventuallyEq.rfl hg
    change Indep (MeasurableSpace.comap id (ℱ s)) (MeasurableSpace.comap G _) μ at hi'
    rwa [MeasurableSpace.comap_id] at hi'

/-- Finite stopping-time sampling of a progressive process remains
adapted to elapsed full information, even when continuity holds only
almost surely. -/
theorem progressive_cut_adapted {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyProgressive ℱ X) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    StronglyAdapted (cutFiltration hτ) (fun t ω ↦ X (τ ω + t) ω) := by
  intro t
  exact (GroupsWorld.measurable_progressive_sample hX (cut_add_stopping hτ t)).stronglyMeasurable

def cutBrownian (B : J → ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (j : J) (t : ℝ≥0) (ω : Ω) : ℝ :=
  pastVersion (B j) (τ ω + t) ω - pastVersion (B j) (τ ω) ω

/-- All cut sources agree, simultaneously at every elapsed time, with
the original increments on one original probability-one event. -/
theorem cutBrownian_original [Countable J] (hB : BrownianFiltration μ ℱ B)
    (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ j t, cutBrownian B τ j t ω = B j (τ ω + t) ω - B j (τ ω) ω := by
  filter_upwards [ae_all_iff.mpr fun j ↦ pastVersion_ae (hB.brownian j).cont] with ω hω
  intro j t
  simp only [cutBrownian, hω]

/-- Takes the original finite Brownian ground and any finite stopping
cut. Provides a full Brownian filtration at elapsed time, constructed on
the same probability space and equal to the original source increments.
Consumers use this ground for cut equations and conditional increments;
future world randomness retains its original joint dependence. -/
theorem cut_brownian_ground [Finite J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    BrownianFiltration μ (cutFiltration hτ) (cutBrownian B τ) := by
  let C := fun j ↦ pastVersion (B j)
  have hC := pastVersion_brownian hB
  have ha : ∀ j, StronglyAdapted (cutFiltration hτ) (cutBrownian B τ j) := by
    intro j t
    have hp := progressive_cut_adapted (pastVersion_progressive (hB.adapted j)) hτ
    have hzero := (hp 0).mono ((cutFiltration hτ).mono (show 0 ≤ t from zero_le))
    change StronglyMeasurable[cutFiltration hτ t]
      (fun ω ↦ pastVersion (B j) (τ ω + t) ω - pastVersion (B j) (τ ω) ω)
    simpa only [Pi.sub_def, add_zero] using (hp t).sub hzero
  have hb (j) : IsBrownianReal (cutBrownian B τ j) μ := cut_source_brownian hC hτ j
  refine ⟨hb, ha, ?_, cut_source_future_indep hC hτ⟩
  let : Fintype J := Fintype.ofFinite J
  have hm (j) : Measurable (fun ω t ↦ cutBrownian B τ j t ω) :=
    Measurable.of_eval fun t ↦ ((ha j t).mono ((cutFiltration hτ).le t)).measurable
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hm j).aemeasurable)).mpr
  change μ.map (BrownianFiltration.futureAt C τ) = _
  rw [hC.map_futureAt hτ]
  congr 1
  funext j
  exact ((hb j).toIsPreBrownianReal.hasLaw_gaussianLimit (hm j).aemeasurable).map_eq.symm

end
end MindFormal.A699Shared
