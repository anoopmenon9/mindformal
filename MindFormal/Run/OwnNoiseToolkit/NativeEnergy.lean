import MindFormal.Run.OwnNoiseToolkit.NativeStopped
import MindFormal.Tools.OwnNoiseToolkit.ACStieltjes
import MindFormal.Tools.StoppedNeighbourhood
set_option linter.style.header false

/-! The original correlated row has finite pathwise energy by native nonexplosion.
Its accumulated energy has an adapted continuous version on the original completed
filtration, without imposing finite expected energy on the original row. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration

namespace OwnNoiseToolkit

theorem intervalIntegrable_of_integrableOn_nnreal (T : ℝ≥0) (g : ℝ≥0 → ℝ)
    (hg : IntegrableOn g (Ioc 0 T) MathFin.ItoIntegralL2.timeMeasure) :
    IntervalIntegrable (fun x : ℝ ↦ g x.toNNReal) volume 0 T := by
  have he := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
  have himg : NNReal.toReal '' Ioc 0 T = Ioc (0 : ℝ) T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
    · rintro ⟨hx, hT⟩
      exact ⟨⟨x, hx.le⟩, ⟨by exact_mod_cast hx, by exact_mod_cast hT⟩, rfl⟩
  have h : Integrable ((fun x : ℝ ↦ g x.toNNReal) ∘ NNReal.toReal)
      ((volume.comap NNReal.toReal).restrict (Ioc 0 T)) := by
    simpa only [Function.comp_def, Real.toNNReal_coe,
      MathFin.ItoIntegralL2.timeMeasure, IntegrableOn] using hg
  rw [he.restrict_comap, himg, ← he.integrable_map_iff, he.map_comap,
    Measure.restrict_restrict he.measurableSet_range] at h
  have hs : Set.range NNReal.toReal ∩ Ioc (0 : ℝ) T = Ioc (0 : ℝ) T :=
    inter_eq_right.mpr fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  rw [hs] at h
  exact ⟨h, by simp⟩

/-- A merely integrable density has a continuous primitive, held after the
working horizon. The bound is pathwise integrability, not a uniform density cap. -/
theorem continuous_runInt_clamp {Ω : Type*} (T : ℝ≥0) (u : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (hi : IntegrableOn (fun s ↦ u s ω) (Ioc 0 T)
      MathFin.ItoIntegralL2.timeMeasure) :
    Continuous (fun t : ℝ≥0 ↦ runInt u (min t T) ω) := by
  have hi' := intervalIntegrable_of_integrableOn_nnreal T (fun s ↦ u s ω) hi
  have hp := intervalIntegral.continuousOn_primitive_interval' hi' left_mem_uIcc
  rw [uIcc_of_le T.coe_nonneg] at hp
  have hc : Continuous (fun t : ℝ≥0 ↦ ((min t T : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp (continuous_id.min continuous_const)
  have he : (fun t : ℝ≥0 ↦ runInt u (min t T) ω) =
      fun t ↦ ∫ x in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), u x.toNNReal ω := by
    funext t
    exact setIntegral_Ioc_timeMeasure _ _
  rw [he]
  exact hp.comp_continuous hc (fun t ↦ ⟨(min t T).coe_nonneg,
    by exact_mod_cast min_le_right t T⟩)

end OwnNoiseToolkit

namespace StateExperiment
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

def nativeEnergyDensity (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := ∑ j, (E.nativeLinearRep a j (t, ω)) ^ 2

theorem nativeEnergyDensity_predictable (a : CoordinateIndex (Fin N) n T Λ → ℝ) :
    IsStronglyPredictable E.ground.filtration (E.nativeEnergyDensity a) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
  change StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ E.nativeEnergyDensity a z.1 z.2)
  convert Finset.stronglyMeasurable_sum Finset.univ (fun j _ ↦
    (E.nativeLinearRep_measurable a j).pow 2) using 1
  ext z
  simp only [nativeEnergyDensity, Finset.sum_apply, Pi.pow_apply]

theorem nativeEnergyDensity_nonneg (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 ≤ E.nativeEnergyDensity a t ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- This good event is derived from existing native levels. -/
def nativeEnergyGood (a : CoordinateIndex (Fin N) n T Λ → ℝ) (ω : Ω) : Prop :=
  IntegrableOn (fun t ↦ E.nativeEnergyDensity a t ω) (Ioc 0 E.horizon)
    MathFin.ItoIntegralL2.timeMeasure

theorem nativeEnergyGood_ae (a : CoordinateIndex (Fin N) n T Λ → ℝ) :
    ∀ᵐ ω ∂E.ground.μ, E.nativeEnergyGood a ω := by
  have := E.ground.probability
  have hlev (k : ℕ) (j : J) : ∀ᵐ ω ∂E.ground.μ,
      IntegrableOn (fun s ↦ (E.levelLinearRow a k j (s, ω)) ^ 2)
        (Ioc 0 E.horizon) MathFin.ItoIntegralL2.timeMeasure :=
    ae_integrableOn_section (Lp.memLp (E.levelLinearRow a k j)).integrable_sq
  filter_upwards [E.ownPath_ae_level, E.nativeLinearRep_native a,
    ae_all_iff.mpr fun k ↦ E.levelLinear_ident a k,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hlev k)] with ω ⟨k, hk⟩ hr hl hi
  have his : IntegrableOn (fun s ↦ ∑ j, (E.levelLinearRow a k j (s, ω)) ^ 2)
      (Ioc 0 E.horizon) MathFin.ItoIntegralL2.timeMeasure :=
    integrable_finsetSum Finset.univ fun j _ ↦ hi k j
  apply his.congr
  filter_upwards [hr, (hl k hk).2] with s hs hl
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun x : ℝ ↦ x ^ 2)
    ((hl j).trans (hs j).symm)

theorem nativeEnergyGood_measurable (a : CoordinateIndex (Fin N) n T Λ → ℝ) :
    MeasurableSet[E.ground.filtration 0] {ω | E.nativeEnergyGood a ω} := by
  simpa only [compl_ofPred, not_not] using
    (E.completed _ (ae_iff.mp (E.nativeEnergyGood_ae a))).compl

/-- Original accumulated correlated energy, extended by zero on its null
exceptional set and held after the working horizon. -/
def nativeEnergy (a : CoordinateIndex (Fin N) n T Λ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if E.nativeEnergyGood a ω then runInt (E.nativeEnergyDensity a) (min t E.horizon) ω
    else 0

theorem nativeEnergy_adapted (a : CoordinateIndex (Fin N) n T Λ → ℝ) :
    StronglyAdapted E.ground.filtration (E.nativeEnergy a) := by
  have hU := stronglyAdapted_runInt (show Progressive E.ground.filtration
    (E.nativeEnergyDensity a) from (E.nativeEnergyDensity_predictable a).isStronglyProgressive)
  intro t
  have hm := E.ground.filtration.mono (bot_le : (0 : ℝ≥0) ≤ t) _
    (E.nativeEnergyGood_measurable a)
  exact ((hU (min t E.horizon)).mono (E.ground.filtration.mono (min_le_left _ _))).ite
    hm stronglyMeasurable_const

theorem nativeEnergy_continuous (a : CoordinateIndex (Fin N) n T Λ → ℝ) (ω : Ω) :
    Continuous (fun t ↦ E.nativeEnergy a t ω) := by
  classical
  by_cases hg : E.nativeEnergyGood a ω
  · simp only [nativeEnergy, ite_eq_left hg]
    exact OwnNoiseToolkit.continuous_runInt_clamp E.horizon _ ω hg
  · simpa only [nativeEnergy, ite_eq_right hg] using
      (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : ℝ))

theorem nativeEnergy_zero (a : CoordinateIndex (Fin N) n T Λ → ℝ) (ω : Ω) :
    E.nativeEnergy a 0 ω = 0 := by
  classical
  simp [nativeEnergy, runInt]

theorem nativeEnergy_nonneg (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 ≤ E.nativeEnergy a t ω := by
  classical
  unfold nativeEnergy
  split_ifs
  · exact integral_nonneg fun s ↦ E.nativeEnergyDensity_nonneg a s ω
  · exact le_rfl

/-- One event identifies the continuous controller at all finite times in
the working horizon with the energy of the original correlated loading. -/
theorem nativeEnergy_original (a : CoordinateIndex (Fin N) n T Λ → ℝ) :
    ∀ᵐ ω ∂E.ground.μ, ∀ H ≤ E.horizon,
      ENNReal.ofReal (E.nativeEnergy a H ω) = sqIntegral H
        (fun z j ↦ ∑ c, a c * E.ownLoading z.2 z.1 c j) ω := by
  classical
  filter_upwards [E.nativeEnergyGood_ae a, E.nativeLinearRep_native a] with ω hg hr H hH
  rw [nativeEnergy, ite_eq_left hg, min_eq_left hH, runInt,
    ofReal_integral_eq_lintegral_ofReal
      (hg.mono_set (Ioc_subset_Ioc_right hH))
      (Eventually.of_forall fun s ↦ E.nativeEnergyDensity_nonneg a s ω)]
  apply lintegral_congr_ae
  have hrH := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) hr
  filter_upwards [hrH] with s hs
  rw [nativeEnergyDensity, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Closed hitting of the derived continuous energy controller; no
right-continuity of the original filtration is added. -/
def nativeEnergyExit (a : CoordinateIndex (Fin N) n T Λ → ℝ) (Q : ℝ≥0) :
    Ω → WithTop ℝ≥0 := exitTime (fun t ω (_ : Unit) ↦ E.nativeEnergy a t ω) Q

theorem nativeEnergyExit_stopping (a : CoordinateIndex (Fin N) n T Λ → ℝ) (Q : ℝ≥0) :
    IsStoppingTime E.ground.filtration (E.nativeEnergyExit a Q) := by
  apply isStoppingTime_exitTime
  · intro t
    have he := (E.nativeEnergy_adapted a t).measurable
    let : MeasurableSpace Ω := E.ground.filtration t
    exact (measurable_pi_iff.mpr fun _ ↦ he).stronglyMeasurable
  · intro ω
    exact continuous_pi fun _ ↦ E.nativeEnergy_continuous a ω

theorem nativeEnergyExit_pos (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    {Q : ℝ≥0} (hQ : 0 < Q) (ω : Ω) : 0 < E.nativeEnergyExit a Q ω := by
  apply exitTime_pos (continuous_pi fun _ ↦ E.nativeEnergy_continuous a ω)
  simpa only [nativeEnergy_zero, ← Pi.zero_def, norm_zero] using
    (show (0 : ℝ) < Q from hQ)

theorem nativeEnergy_le_before_exit (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    (Q : ℝ≥0) (ω : Ω) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ E.nativeEnergyExit a Q ω) :
    E.nativeEnergy a t ω ≤ Q := by
  by_cases ht0 : t = 0
  · simp only [ht0, nativeEnergy_zero]
    exact Q.coe_nonneg
  · have h := norm_le_of_le_exitTime
      (continuous_pi fun _ : Unit ↦ E.nativeEnergy_continuous a ω)
      (pos_iff_ne_zero.mpr ht0) ht
    exact (le_abs_self (E.nativeEnergy a t ω)).trans
      ((norm_le_pi_norm (fun _ : Unit ↦ E.nativeEnergy a t ω) ()).trans h)

end StateExperiment
end
end MindFormal
