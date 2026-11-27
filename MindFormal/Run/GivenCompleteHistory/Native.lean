import MindFormal.Run.GivenCompleteHistory.Read
import MindFormal.Tools.GivenCompleteHistory.Time
set_option linter.style.header false

namespace MindFormal.GivenCompleteHistory
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

def writer (a : A) (ω : Ω) (t : ℝ≥0) :=
  assembledDrift (E.observed.member a).drift (E.observed.input t ω a)
    (E.observed.rawMode t ω a) (E.observed.path a t ω)

/-- The original stopped rows are retained rather than replaced by an
unidentified scalar innovation or a finite-source approximation. -/
def innovation (k : ℕ) (a : A)
    (i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (ω : Ω) (t : ℝ) : ℝ :=
  rowCont hB k ((E.equations.window k).rows a i) t.toNNReal ω

/-- Every original source retains its actual loading on the same sample,
time and stopped window; no scalar replacement driver is introduced. -/
theorem original_loading (k : ℕ) : ∀ᵐ ω ∂μ,
    ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ a i j,
    (E.equations.window k).rows a i j (t, ω) =
      if t ≤ (E.equations.window k).time ω then
        (E.observed.member a).amplitude
          (E.observed.path a t ω, E.observed.input t ω a,
            E.observed.rawMode t ω a) i j else 0 :=
  (E.equations.window k).rows_native

/-- On the installed stopping windows, the predictable representative is
integrable and equals the actual full native writer under the time integral.
The equality is simultaneous in time, member and coordinate. -/
theorem window_dynamics : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (T : ℝ≥0),
    T ≤ (E.equations.window k).time ω →
    IntegrableOn (writer E a ω) (Ioc 0 T) timeMeasure ∧
    ∀ t : ℝ≥0, t ≤ T →
      E.observed.path a t ω = E.observed.path a 0 ω +
        (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal) +
        E.observed.push a t ω +
        fun i ↦ innovation E k a i ω t := by
  have hi (k : ℕ) (a : A) := ae_integrableOn_section
    (((E.equations.window k).drift_square a).integrable one_le_two)
  filter_upwards [ae_all_iff.mpr fun k ↦ (E.equations.window k).equation,
    ae_all_iff.mpr fun k ↦ (E.equations.window k).drift_native,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hi k)] with ω he hn hiω k a T hT
  let w := E.equations.window k
  have hTk : T ≤ (k : ℝ≥0) := hT.trans (w.time_le ω)
  have hagree (t : ℝ≥0) (ht : t ≤ T) :
      (fun s ↦ w.drift a (s, ω)) =ᵐ[timeMeasure.restrict (Ioc 0 t)] writer E a ω := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl
      (ht.trans hTk)) (hn k), ae_restrict_mem measurableSet_Ioc] with s hs hst
    simpa only [writer, ite_eq_left (hst.2.trans (ht.trans hT))] using hs a
  refine ⟨((hiω k a).mono_set (Ioc_subset_Ioc le_rfl hTk)).congr_fun_ae
    (hagree T le_rfl), ?_⟩
  intro t ht
  have hh := he k a t (ht.trans hTk)
  rw [min_eq_left (ht.trans hT)] at hh
  have hd : driftPath (w.drift a) k t ω =
      ∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal := by
    rw [driftPath, min_eq_left (ht.trans hTk)]
    rw [integral_congr_ae (hagree t ht), setIntegral_Ioc_timeMeasure]
  rw [hd] at hh
  simpa only [innovation, Real.toNNReal_coe] using hh

/-- Every finite actual horizon is contained in one original window.
There is no global square-integrability or boundedness premise. -/
theorem finite_horizon_dynamics : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ,
    T ≤ (E.equations.window k).time ω ∧ ∀ a,
      IntegrableOn (writer E a ω) (Ioc 0 T) timeMeasure ∧
      ∀ t : ℝ≥0, t ≤ T →
        E.observed.path a t ω = E.observed.path a 0 ω +
          (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal) +
          E.observed.push a t ω + fun i ↦ innovation E k a i ω t := by
  filter_upwards [window_dynamics E, E.equations.coverage] with ω he hc T
  obtain ⟨k, hk⟩ := hc T
  exact ⟨k, hk, fun a ↦ he k a T hk⟩

theorem coordinate_dynamics : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (T : ℝ≥0),
    T ≤ (E.equations.window k).time ω → ∀ c,
    IntervalIntegrable (fun s : ℝ ↦ writer E a ω s.toNNReal c) volume 0 T ∧
    ∀ t : ℝ≥0, t ≤ T →
      E.observed.path a t ω c = E.observed.path a 0 ω c +
        (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal c) +
        E.observed.push a t ω c + innovation E k a c ω t := by
  filter_upwards [window_dynamics E] with ω he k a T hT c
  have hi := intervalIntegrable_of_time (he k a T hT).1
  let L : MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj c
  refine ⟨⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩, ?_⟩
  intro t ht
  have hit := hi.mono_set (by
    rw [uIcc_of_le t.coe_nonneg, uIcc_of_le T.coe_nonneg]
    exact Icc_subset_Icc le_rfl (show (t : ℝ) ≤ T from ht))
  have hh := congrFun ((he k a T hT).2 t ht) c
  have hL := L.intervalIntegral_comp_comm hit
  change (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal c) =
    (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal) c at hL
  simpa only [Pi.add_apply, ← hL] using hh

theorem innovation_continuous : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a c,
    Continuous (innovation E k a c ω) := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr
    fun c ↦ rowCont_continuous hB k ((E.equations.window k).rows a c)] with ω he k a c
  exact (he k a c).comp continuous_real_toNNReal

end
end MindFormal.GivenCompleteHistory
