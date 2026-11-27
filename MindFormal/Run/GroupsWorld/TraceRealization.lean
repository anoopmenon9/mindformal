import MindFormal.Tools.GroupsWorld.LocalDeterministicCoordinate
import MindFormal.Run.TraceSolution
import MindFormal.Run.GroupsWorld.InputProperties
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! D4 on the constructed countable-source path, followed by its physical
orthant invariance. Trace positivity is derived from the actual integral;
trace reflection is absent. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {c : HSLocalCoeff ℱ (CoordinateIndex C n V Λ) J}
  {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ}

theorem realization_trace_integral
    (r : c.Realization hB H (.floor mindFloor) s₀) (rate : Λ → ℝ)
    (hβ : ∀ z s i l, mindTrace (c.drift z s) i l =
      rate l * (mindActivity s i - mindTrace s i l))
    (ha : ∀ z s i l j, c.amp z s (.inr (.inr (.inr (i, l)))) j = 0) :
    ∀ᵐ ω ∂μ, ∀ t i l, mindTrace (r.path t ω) i l = mindTrace (s₀ ω) i l +
      ∫ s in Ioc 0 (min t H), rate l *
        (mindActivity (r.path s ω) i - mindTrace (r.path s ω) i l) ∂timeMeasure := by
  have he (i : C) (l : Λ) := r.deterministic_coordinate
    (.inr (.inr (.inr (i, l)))) rfl
    (fun s ↦ rate l * (mindActivity s i - mindTrace s i l))
    (fun z s ↦ hβ z s i l) (fun z s j ↦ ha z s i l j)
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (he i)] with ω heω t i l
  exact heω i l t

theorem realization_trace_nonnegative
    (r : c.Realization hB H (.floor mindFloor) s₀) (rate : Λ → ℝ)
    (hrate : ∀ l, 0 ≤ rate l)
    (hstart : ∀ᵐ ω ∂μ, ∀ i l, 0 ≤ mindTrace (s₀ ω) i l)
    (hβ : ∀ z s i l, mindTrace (c.drift z s) i l =
      rate l * (mindActivity s i - mindTrace s i l))
    (ha : ∀ z s i l j, c.amp z s (.inr (.inr (.inr (i, l)))) j = 0) :
    ∀ᵐ ω ∂μ, ∀ t i l, 0 ≤ mindTrace (r.path t ω) i l := by
  filter_upwards [realization_trace_integral r rate hβ ha, r.floor_nonneg,
    r.frozen, hstart] with ω he hn hf hs t i l
  let a : ℝ → ℝ := fun v ↦ mindActivity (r.path v.toNNReal ω) i
  let b : ℝ → ℝ := fun v ↦ mindTrace (r.path v.toNNReal ω) i l
  have hca : Continuous a := by
    dsimp only [a, mindActivity]
    exact ((continuous_pi_iff.mp (r.continuous ω)) (.inr (.inl i))).comp
      continuous_real_toNNReal
  have hcb : Continuous b := by
    dsimp only [b, mindTrace]
    exact ((continuous_pi_iff.mp (r.continuous ω)) (.inr (.inr (.inr (i, l))))).comp
      continuous_real_toNNReal
  have hode : ∀ v ∈ Icc (0 : ℝ) (min t H : ℝ≥0), b v = mindTrace (s₀ ω) i l +
      ∫ s in (0 : ℝ)..v, rate l * (a s - b s) := by
    intro v hv
    have hvH : v.toNNReal ≤ H := by
      exact Real.toNNReal_le_iff_le_coe.mpr
        (hv.2.trans (by exact_mod_cast min_le_right t H))
    have h := he v.toNNReal i l
    rw [min_eq_left hvH, setIntegral_Ioc_timeMeasure, Real.coe_toNNReal _ hv.1] at h
    exact h
  have hp := trace_integral_nonnegative (min t H).coe_nonneg (hrate l) (hs i l) a b
    hca hcb (fun v _ ↦ hn _ (.inr (.inl i)) rfl) hode
  change 0 ≤ mindTrace (r.path (Real.toNNReal ((min t H : ℝ≥0) : ℝ)) ω) i l at hp
  simpa only [Real.toNNReal_coe, hf t] using hp

namespace NativeInputRealization

theorem trace_nonnegative {d : MindDriftData C n V Λ}
    {a : NativeHSLoading C n V Λ J} {u q : ℝ≥0 → Ω → C → ℝ}
    (r : NativeInputRealization d a hB H s₀ u q)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hrate : ∀ l, 0 ≤ d.rate l)
    (hstart : ∀ᵐ ω ∂μ, ∀ i l, 0 ≤ mindTrace (s₀ ω) i l) :
    ∀ᵐ ω ∂μ, ∀ t i l, 0 ≤ mindTrace (r.path t ω) i l := by
  apply r.transfer hu hlocal (fun p ↦ ∀ t i l, 0 ≤ mindTrace (p t) i l)
  intro k
  apply realization_trace_nonnegative (r.bounded k) d.rate hrate hstart
  · intro z s i l
    rw [r.drift_eq]
    rfl
  · intro z s i l j
    rw [r.amp_eq]
    exact a.trace_zero _ _ _ i l j

theorem physical {d : MindDriftData C n V Λ}
    {a : NativeHSLoading C n V Λ J} {u q : ℝ≥0 → Ω → C → ℝ}
    (r : NativeInputRealization d a hB H s₀ u q)
    (hu : Progressive ℱ u)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hrate : ∀ l, 0 ≤ d.rate l)
    (hstart : ∀ᵐ ω ∂μ, ∀ i l, 0 ≤ mindTrace (s₀ ω) i l) :
    ∀ᵐ ω ∂μ, ∀ t, PhysicalMindState (r.path t ω) := by
  filter_upwards [r.activity_nonneg hu hlocal, r.trace_nonnegative hu hlocal hrate hstart]
    with ω ha hr t
  exact ⟨ha t, hr t⟩

end NativeInputRealization

end
end MindFormal.GroupsWorld
