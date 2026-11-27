import MindFormal.Chapters.Ch05.RetellingBracket
import MindFormal.Run.OwnBox
import MindFormal.Tools.StoppedNeighbourhood
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.Retelling
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def scaledDriver (E : StateExperiment Ω N n T Λ J)
    (b : CoordinateIndex (Fin N) n T Λ → ℝ) (t : ℝ≥0) (ω : Ω) :=
  fun c ↦ (E.supportHistory ω).driver t c / b c

theorem scaledDriver_continuous (E : StateExperiment Ω N n T Λ J)
    (b : CoordinateIndex (Fin N) n T Λ → ℝ) (ω : Ω) :
    Continuous (fun t ↦ scaledDriver E b t ω) := by
  unfold scaledDriver
  fun_prop

theorem scaledDriver_adapted (E : StateExperiment Ω N n T Λ J)
    (b : CoordinateIndex (Fin N) n T Λ → ℝ) :
    StronglyAdapted E.ground.filtration (scaledDriver E b) := by
  intro t
  have hm := physicalBrownian_good_measurable E.own.data.toPhysicalNoiseData
  have hm' : MeasurableSet[E.ground.filtration t]
      {ω | E.own.data.toPhysicalNoiseData.Good ω} :=
    E.ground.filtration.mono bot_le _ hm
  have hc : ∀ c, Measurable[E.ground.filtration t] (fun ω ↦ scaledDriver E b t ω c) := by
    intro c
    have hd := E.ownDriver.adapted c t
    have he : (fun ω ↦ scaledDriver E b t ω c) = fun ω ↦
        (if E.own.data.toPhysicalNoiseData.Good ω then E.ownPath t ω c else 0) / b c := by
      funext ω
      simp only [scaledDriver,StateExperiment.supportHistory,PhysicalNoiseData.globalData]
      split_ifs <;> rfl
    rw [he]
    let : MeasurableSpace Ω := E.ground.filtration t
    exact (hd.measurable.ite hm' measurable_const).div_const _
  let : MeasurableSpace Ω := E.ground.filtration t
  exact (measurable_pi_iff.mpr hc).stronglyMeasurable

/-- A genuine stopping time of the normalized original innovations. -/
def noiseExit (E : StateExperiment Ω N n T Λ J)
    (b : CoordinateIndex (Fin N) n T Λ → ℝ) : Ω → WithTop ℝ≥0 :=
  exitTime (scaledDriver E b) 1

theorem noiseExit_stopping (E : StateExperiment Ω N n T Λ J)
    (b : CoordinateIndex (Fin N) n T Λ → ℝ) :
    IsStoppingTime E.ground.filtration (noiseExit E b) :=
  isStoppingTime_exitTime (scaledDriver_adapted E b) (scaledDriver_continuous E b) 1

theorem coordinate_linear (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ) :
    E.linearNoise (Pi.single c 1) = fun t ω ↦ E.ownPath t ω c := by
  funext t ω
  change (∑ c', (Pi.single c (1 : ℝ) : CoordinateIndex (Fin N) n T Λ → ℝ) c' * E.ownPath t ω c') = _
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hdc; simp [Pi.single_eq_of_ne hdc]
  · intro hc; exact (hc (Finset.mem_univ c)).elim

/-- Removing the physical first exit: strict allowances for the stopped
original coordinates prevent the first normalized innovation exit itself. -/
theorem remove_noiseExit (E : StateExperiment Ω N n T Λ J)
    (b : CoordinateIndex (Fin N) n T Λ → ℝ) (hb : ∀ c, 0 < b c)
    {H : ℝ≥0} {ω : Ω} (hgood : E.own.data.toPhysicalNoiseData.Good ω)
    (hbound : ∀ c t, t ≤ H →
      |stoppedProcess (E.linearNoise (Pi.single c 1)) (noiseExit E b) t ω| < b c) :
    (H : WithTop ℝ≥0) < noiseExit E b ω ∧
      ∀ t ≤ H, ∀ c, |(E.supportHistory ω).driver t c| < b c := by
  have hstrict : ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ noiseExit E b ω →
      ‖scaledDriver E b t ω‖ < (1 : ℝ) := by
    intro t ht hs
    apply (pi_norm_lt_iff zero_lt_one).mpr
    intro c
    rw [Real.norm_eq_abs,scaledDriver,abs_div,abs_of_pos (hb c)]
    apply (div_lt_one (hb c)).mpr
    have h := hbound c t ht
    rw [coordinate_linear,stoppedProcess_eq_of_le hs] at h
    rwa [E.own_driver_eq hgood]
  have hexit : (H : WithTop ℝ≥0) < noiseExit E b ω := by
    by_contra hn
    have hσH := le_of_not_gt hn
    let r := stopTime (noiseExit E b ω) H
    have hr : (r : WithTop ℝ≥0) = noiseExit E b ω := by
      change (stopTime (noiseExit E b ω) H : WithTop ℝ≥0) = _
      rw [coe_stopTime,min_eq_right hσH]
    have hrH : r ≤ H := stopTime_le _ _
    obtain ⟨s,hs,hreach⟩ := (exitTime_le_iff (scaledDriver_continuous E b ω) r).mp hr.ge
    exact (not_le.mpr (hstrict s (hs.trans hrH) (by rw [← hr]; exact_mod_cast hs))) hreach
  refine ⟨hexit,?_⟩
  intro t ht c
  have h := hbound c t ht
  rw [coordinate_linear,stoppedProcess_eq_of_le
    ((show (t : WithTop ℝ≥0) ≤ H from WithTop.coe_le_coe.mpr ht).trans hexit.le)] at h
  rwa [E.own_driver_eq hgood]

end
end MindFormal.Retelling
