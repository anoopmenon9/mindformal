import MindFormal.Tools.A699Shared.GlobalMoving
import MindFormal.Tools.A699Shared.MovingAtoms
import MindFormal.Tools.A699Shared.QuorumClosure
import MindFormal.Tools.A699Shared.LiftMeasurable
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory ReflectedOU
open scoped NNReal ENNReal

variable {Ω I : Type*} {W : I → ℝ≥0 → Ω → ℝ}

def movingQuorumProcess (H ν : ℝ≥0) (T : I → ℝ → ℝ)
    (hT : ∀ i, IntervalIntegrable (T i) volume 0 H) (start χ : I → ℝ)
    (hc : ∀ i ω, Continuous fun t ↦ W i t ω) (t : ℝ≥0) (ω : Ω) (i : I) : ℝ :=
  globalMoving H ν (T i) (hT i) (start i) (fun s ↦ χ i * W i s ω) ((hc i ω).const_mul (χ i)) t

def movingQuorumDriver (H ν : ℝ≥0) (T : I → ℝ → ℝ)
    (hT : ∀ i, IntervalIntegrable (T i) volume 0 H) (start χ : I → ℝ)
    (hc : ∀ i ω, Continuous fun t ↦ W i t ω) (ω : Ω) (i : I) : C(HorizonTime (H : ℝ), ℝ) :=
  A617Judgment.weightedTarget H.coe_nonneg ν (start i) (T i) (hT i) +
    lift H.coe_nonneg ν (loadedPath (χ i) (hc i) H ω)

theorem movingQuorumProcess_continuous (H ν : ℝ≥0) (T : I → ℝ → ℝ)
    (hT : ∀ i, IntervalIntegrable (T i) volume 0 H) (start χ : I → ℝ)
    (hs : ∀ i, 0 ≤ start i) (hc : ∀ i ω, Continuous fun t ↦ W i t ω) (ω : Ω) :
    Continuous fun t ↦ movingQuorumProcess H ν T hT start χ hc t ω :=
  continuous_pi fun i ↦ globalMoving_continuous H ν (T i) (hT i) (hs i) _ _

theorem movingQuorumProcess_compact (H ν : ℝ≥0) (T : I → ℝ → ℝ)
    (hT : ∀ i, IntervalIntegrable (T i) volume 0 H) (start χ : I → ℝ)
    (hs : ∀ i, 0 ≤ start i) (hc : ∀ i ω, Continuous fun t ↦ W i t ω)
    (hz : ∀ i ω, W i 0 ω = 0) (ω : Ω) (i : I) (t : HorizonTime (H : ℝ)) :
    movingQuorumProcess H ν T hT start χ hc ⟨t, t.property.1⟩ ω i =
      movingScalar H.coe_nonneg ν (T i) (hT i) (start i) (loadedPath (χ i) (hc i) H ω) t := by
  have hw : restrictScalar H (fun s ↦ χ i * W i s ω) ((hc i ω).const_mul (χ i)) =
      loadedPath (χ i) (hc i) H ω := by
    ext s
    simp only [restrictScalar, loadedPath, ContinuousMap.coe_mk, hz, sub_zero]
    congr 2
    exact Real.toNNReal_of_nonneg s.property.1
  have he := congrArg (fun x : C(HorizonTime (H : ℝ), ℝ) ↦ x t)
    (restrict_globalMoving H ν (T i) (hT i) (hs i)
      (fun s ↦ χ i * W i s ω) ((hc i ω).const_mul (χ i)))
  rw [hw] at he
  simpa only [movingQuorumProcess, restrictScalar, ContinuousMap.coe_mk,
    Real.toNNReal_of_nonneg t.property.1, NNReal.mk] using he

theorem movingQuorumProcess_formula (H ν : ℝ≥0) (T : I → ℝ → ℝ)
    (hT : ∀ i, IntervalIntegrable (T i) volume 0 H) (start χ : I → ℝ)
    (hs : ∀ i, 0 ≤ start i) (hc : ∀ i ω, Continuous fun t ↦ W i t ω)
    (hz : ∀ i ω, W i 0 ω = 0) (ω : Ω) (i : I) (t : HorizonTime (H : ℝ)) :
    movingQuorumProcess H ν T hT start χ hc ⟨t, t.property.1⟩ ω i =
      Real.exp (-(ν : ℝ) * t) * floorReflection (movingQuorumDriver H ν T hT start χ hc ω i) t := by
  rw [movingQuorumProcess_compact H ν T hT start χ hs hc hz]
  exact movingScalar_reflected H.coe_nonneg ν (T i) (hT i) (hs i) _
    (loadedPath_zero _ _ _ _) t

variable [mΩ : MeasurableSpace Ω] [Finite I] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- The constructed independent moving comparisons satisfy weak/strict
quorum equivalence. Endpoint atom exclusion and immediate post-hit entry
are derived from their equations and the original Brownian filtration. -/
theorem movingQuorum_closed_strict (hW : BrownianFiltration μ ℱ W)
    {ν H : ℝ≥0} (hν : 0 < ν) (hH : 0 < H) (T : I → ℝ → ℝ)
    (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (hTn : ∀ i t, t ∈ Icc (0 : ℝ) H → 0 ≤ T i t)
    (start χ b : I → ℝ) (hs : ∀ i, 0 ≤ start i) (hχ : ∀ i, 0 < χ i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i ω, Continuous fun t ↦ W i t ω) (hz : ∀ i ω, W i 0 ω = 0) (m : ℕ) :
    ∀ᵐ ω ∂μ,
      (∃ t : HorizonTime (H : ℝ), ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s,
        b i ≤ Real.exp (-(ν : ℝ) * t) *
          floorReflection (movingQuorumDriver H ν T hT start χ hc ω i) t) ↔
      ∃ t : HorizonTime (H : ℝ), ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s,
        b i < Real.exp (-(ν : ℝ) * t) *
          floorReflection (movingQuorumDriver H ν T hT start χ hc ω i) t := by
  let := Fintype.ofFinite I
  let X := movingQuorumProcess H ν T hT start χ hc
  have hXc := movingQuorumProcess_continuous H ν T hT start χ hs hc
  have hXa (i : I) : StronglyAdapted ℱ (fun t ω ↦ X t ω i) :=
    globalMoving_adapted ℱ H ν (T i) (hT i) (start i) _ _
      (fun t ↦ (hW.adapted i t).const_mul (χ i))
  have hx : ∀ᵐ ω ∂μ, ∀ i, ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ X t ω i) ((continuous_apply i).comp (hXc ω)))
      (restrictScalar H (fun t ↦ χ i * W i t ω) ((hc i ω).const_mul (χ i)))
      (fun s ↦ ν * (T i (s.toNNReal : ℝ) - X s.toNNReal ω i)) := by
    apply ae_of_all
    intro ω i
    apply (globalMoving_dynamics H ν (T i) (hT i) (hs i)
      (fun s ↦ χ i * W i s ω) ((hc i ω).const_mul (χ i))).congr_forcing
    intro s hsH
    dsimp only
    rw [Real.coe_toNNReal _ hsH.1.le]
    rfl
  have hr := quorum_strict_after hW ν H χ hχ W hc (ae_of_all _ (fun _ _ _ ↦ rfl))
    X hXc hXa (fun t _ i ↦ T i t)
    (ae_of_all _ (fun _ i t ht ↦ hTn i t ⟨t.coe_nonneg, ht⟩)) hx b m
  have ha (i : I) : μ {ω | X H ω i = b i} = 0 := by
    have he (ω : Ω) : X H ω i = movingScalar H.coe_nonneg ν (T i) (hT i) (start i)
        (loadedPath (χ i) (hc i) H ω) ⟨H, H.coe_nonneg, le_rfl⟩ :=
      movingQuorumProcess_compact H ν T hT start χ hs hc hz ω i ⟨H, H.coe_nonneg, le_rfl⟩
    simp_rw [he]
    exact moving_endpoint_atom_version (hW.brownian i)
      (fun t ↦ (hW.adapted i t).measurable.mono (ℱ.le t) le_rfl) (hc i)
      hν (hχ i) H (T i) (hT i) (hs i) (hb i) _ hH
  have hh := quorum_closed_strict_ae μ X hXc b m H ha (hr.mono (fun ω hω hhit ↦ by
    obtain ⟨t, _, ht, _, s, hsm, hi⟩ := hω hhit 1 (by norm_num)
    exact ⟨t, ht.le, s, hsm, hi⟩))
  filter_upwards [hh] with ω hω
  have he (t : HorizonTime (H : ℝ)) (i : I) : X ⟨t, t.property.1⟩ ω i =
      Real.exp (-(ν : ℝ) * t) * floorReflection (movingQuorumDriver H ν T hT start χ hc ω i) t :=
    movingQuorumProcess_formula H ν T hT start χ hs hc hz ω i t
  constructor
  · rintro ⟨t, s, hsm, hi⟩
    have hhit : quorumHit X b m ω ≤ H := (quorumHit_le_iff X b m ω (hXc ω) H).mpr
      ⟨⟨t, t.property.1⟩, t.property.2,
        (quorumCount_iff b (X ⟨t, t.property.1⟩ ω) m).mpr
          ⟨s, hsm, fun i hi' ↦ (he t i).symm ▸ hi i hi'⟩⟩
    obtain ⟨u, hu, s, hsm, hi⟩ := hω.mp hhit
    exact ⟨⟨u, u.coe_nonneg, hu⟩, s, hsm, fun i hi' ↦ he _ i ▸ hi i hi'⟩
  · rintro ⟨t, s, hsm, hi⟩
    exact ⟨t, s, hsm, fun i hi' ↦ (hi i hi').le⟩

end
end MindFormal.A699Shared
