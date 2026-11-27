import MindFormal.Run.OwnRun
import MindFormal.Run.ScoreCorridor
import MindFormal.Run.EvaluatedGlobalRun
import MindFormal.Equations.SupportRead
import MindFormal.Tools.SequentialEvents
import MindFormal.Tools.DampedHistory
set_option linter.style.header false

/-! One support history, on the constructed mind's own noise. This file
reuses the complete physical run, so the signed writers, value banks,
world returns, native records, clocks, and full competing pool remain in
the object. The bridge here uses the ordinary activity floor. -/
namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The complete physical history evaluated on the mind's own innovations. -/
abbrev supportHistory (E : StateExperiment Ω N n T Λ J) (ω : Ω) :=
  E.own.data.toPhysicalNoiseData.globalData ω

/-- The common denominator includes every transformed support. -/
def supportPool (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) : ℝ :=
  pool (E.supportHistory ω).data.activity.σ ((E.supportHistory ω).J t)

/-- Buffered awareness is a read of the same ongoing physical state. -/
def aware (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t bar : ℝ) : Set (Fin N) :=
  {i | bar ≤ (E.supportHistory ω).x t i}

/-- All pool contributors are retained; its floor keeps division valid. -/
theorem support_pool_pos (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) :
    0 < E.supportPool ω t :=
  pool_pos _ _ (E.supportHistory ω).data.activity.σ_pos
    (fun _ ↦ (E.supportHistory ω).data.transform.nonneg _)

/-- The actual cumulative activity innovation and minimal floor regulator. -/
def supportInnovation (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i : Fin N) (t : ℝ) : ℝ :=
  (E.supportHistory ω).driver t.toNNReal (.inr (.inl i)) +
    (E.supportHistory ω).realPush t i

/-- Exact reflected support history, with moving writers, values, complete
pool and the actual own innovation. No stochastic integral against a
future-dependent integrating factor is introduced. -/
theorem support_integrating_factor (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (i : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    let G := E.supportHistory ω
    G.x t i = expConv G.data.activity.ν (G.x 0 i)
      (fun s ↦ G.target i s - E.supportInnovation ω i s) t +
        E.supportInnovation ω i t := by
  let G := E.supportHistory ω
  apply damped_history G.data.activity.ν_pos ht
  · exact ((continuous_apply _).comp G.state.continuous).continuousOn
  · exact (((continuous_apply _).comp (G.driver.continuous.comp (by fun_prop))).add
      ((continuous_apply _).comp G.realPush.continuous)).continuousOn
  · change G.driver (0 : ℝ).toNNReal (.inr (.inl i)) + G.realPush 0 i = 0
    simp only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply,
      (physicalGlobal_reflection_field G i).1, add_zero]
  · exact G.target_integrable i ht
  · intro a b ha hab _
    have h := G.activity_increment i ha hab
    change G.x b i - G.x a i =
      (∫ s in a..b, G.data.activity.ν * (G.target i s - G.x s i)) +
        (G.driver b.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))) +
        (G.realPush b i - G.realPush a i) at h
    change G.x b i - G.x a i =
      (∫ s in a..b, G.data.activity.ν * (G.target i s - G.x s i)) +
        (G.driver b.toNNReal (.inr (.inl i)) + G.realPush b i -
          (G.driver a.toNNReal (.inr (.inl i)) + G.realPush a i))
    linarith

/-- AS1.1 on the actual moving support: both the active and clipped
branches use the same full pool, with no held writer or frozen value. -/
theorem support_excess (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (t bar : ℝ) (i : Fin N) :
    (E.supportHistory ω).target i t - bar =
      max (SupportRead.excess (E.supportHistory ω).data.activity.σ
        (E.supportHistory ω).data.activity.g ((E.supportHistory ω).J t) bar i /
          E.supportPool ω t) (-bar) :=
  SupportRead.clipped_excess _ _ _ _ _ (E.support_pool_pos ω t).ne'

/-- The entire native coordinate history obeys its original integral
equation. Activity includes the minimal floor push; every writer and trace
retains its own drift and the actual cumulative innovation. -/
theorem support_history_equation (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (t : ℝ) (ht : 0 ≤ t) (c : CoordinateIndex (Fin N) n T Λ) :
    let G := E.supportHistory ω
    G.state t c = G.state 0 c +
      (∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c) +
      G.driver t.toNNReal c +
      (match c with | .inr (.inl i) => G.realPush t i | _ => 0) :=
  physicalGlobal_coordinate_equation _ t ht c

/-- On a bounded excursion of the actual own driver, complete target
history gives a simultaneous activity enclosure. The existing comparison
proves the sharper 2b allowance, which also pays the source's 4b bill. -/
theorem support_history_enclosure (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (hω : E.own.data.toPhysicalNoiseData.Good ω) (H : ℝ≥0)
    (b : Fin N → ℝ)
    (hb : ∀ i s, s ≤ H → |E.ownPath s ω (.inr (.inl i))| ≤ b i) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(E.supportHistory ω).x t i - (E.supportHistory ω).targetConv i t| ≤ 2 * b i := by
  intro t ht i
  apply (E.supportHistory ω).activity_near_targetConv i (t1 := H) ?_ t ht
  intro s hs
  rw [E.own_driver_eq hω]
  exact hb i s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)

/-- AS1.10: the aware set lies between two explicit convolution margins
throughout the read, using one joint event for all contents. -/
theorem support_aware_sandwich (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (hω : E.own.data.toPhysicalNoiseData.Good ω) (H : ℝ≥0)
    (b : Fin N → ℝ)
    (hb : ∀ i s, s ≤ H → |E.ownPath s ω (.inr (.inl i))| ≤ b i)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (bar : ℝ) :
    {i | bar + 2 * b i ≤ (E.supportHistory ω).targetConv i t} ⊆ E.aware ω t bar ∧
    E.aware ω t bar ⊆ {i | bar - 2 * b i ≤ (E.supportHistory ω).targetConv i t} := by
  have he := E.support_history_enclosure ω hω H b hb t ht
  constructor <;> intro i hi <;>
    have hx := abs_le.mp (he i)
  · change bar ≤ (E.supportHistory ω).x t i
    change bar + 2 * b i ≤ _ at hi
    linarith [hx.1]
  · change bar ≤ (E.supportHistory ω).x t i at hi
    change bar - 2 * b i ≤ _
    linarith [hx.2]

/-- The finite support-history enclosure has an explicit probability bill
on the mind's own state-dependent activity rows and common ground. Correlated
sources and moving targets are allowed. Each global activity-row bound is
named; neither a comparison path nor an independent-noise claim is supplied. -/
theorem support_history_failure_bound (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (b G : Fin N → ℝ) (hb : ∀ i, 0 < b i) (hG : ∀ i, 0 < G i)
    (hrow : ∀ i z, z ∈ instanceArgumentDomain →
      ∑ j, (E.mind.amplitude z (.inr (.inl i)) j) ^ 2 ≤ G i ^ 2) :
    E.ground.μ.real {ω | ∃ t ∈ Icc (0 : ℝ) H, ∃ i,
      2 * b i < |(E.supportHistory ω).x t i - (E.supportHistory ω).targetConv i t|} ≤
      ∑ i, 2 * Real.exp (-(b i) ^ 2 / (2 * (G i ^ 2 * H))) := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  let bad (i : Fin N) : Set Ω := {ω | ∃ s ≤ H, b i ≤ |E.ownPath s ω (.inr (.inl i))|}
  have hsub : {ω | ∃ t ∈ Icc (0 : ℝ) H, ∃ i,
      2 * b i < |(E.supportHistory ω).x t i - (E.supportHistory ω).targetConv i t|}
      ≤ᵐ[E.ground.μ] ⋃ i, bad i := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω hfail
    by_contra hn
    have hsmall : ∀ i s, s ≤ H → |E.ownPath s ω (.inr (.inl i))| ≤ b i := by
      intro i s hs
      by_contra hbad
      exact hn (Set.mem_iUnion.mpr ⟨i, s, hs, (lt_of_not_ge hbad).le⟩)
    obtain ⟨t, ht, i, hi⟩ := hfail
    exact (not_lt_of_ge (E.support_history_enclosure ω hω H b hsmall t ht i)) hi
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
  apply (measureReal_iUnion_fintype_le bad).trans
  exact Finset.sum_le_sum (fun i _ ↦ E.own_tail (.inr (.inl i)) (hG i) (hrow i) H (hb i))

end
end MindFormal.StateExperiment
