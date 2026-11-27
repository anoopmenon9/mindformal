import MindFormal.Tools.A699Shared.HeldGeometry
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

def heldPath (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (T start : ℝ)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) : C(HorizonTime (H : ℝ), ℝ) :=
  scalarOU H.coe_nonneg ν T start (loadedCompactPath G H w)

theorem heldPath_measurable (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0) (T start : ℝ) :
    Measurable (heldPath ν G H T start) :=
  ou_path_measurable H.coe_nonneg ν T (fun _ ↦ start) _ measurable_const
    (loadedCompactPath_measurable G H)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

def heldEvent (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0)
    (start α T : ℝ) : Set Ω :=
  {ω | compactFirstHit H.coe_nonneg α
    (heldPath ν G H T start (sourcePaths hB H ω ())) ≤ H}

omit [IsProbabilityMeasure μ] in
theorem heldEvent_measurable (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (G : ℝ)
    (H : ℝ≥0) (start α T : ℝ) : MeasurableSet (heldEvent hB ν G H start α T) :=
  measurableSet_le ((compactFirstHit_measurable H.coe_nonneg α).comp
    ((heldPath_measurable ν G H T start).comp
      ((measurable_pi_apply ()).comp (sourcePaths_measurable hB H)))) measurable_const

def heldPassage (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (G : ℝ) (H : ℝ≥0)
    (start α T : ℝ) : ℝ := μ.real (heldEvent hB ν G H start α T)

/-- An equivalent probability law converts one actual held scalar target
to any other. Takes the original filtered Brownian source, arbitrary
nonnegative start, real targets and nonzero loading. Provides the full
constructed path law and an explicit event price; the same physical floor
regulator is identified pathwise. No passage law is supplied. -/
theorem held_change_law (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0)
    {G : ℝ} (hG : G ≠ 0) (H : ℝ≥0) {start : ℝ} (hs : 0 ≤ start) (T S : ℝ) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ μ ∧ μ ≪ Q) ∧
      (∀ A : Set Ω, MeasurableSet A → |Q.real A - μ.real A| ≤
        Real.sqrt (Real.exp ((H : ℝ) * ((ν : ℝ) * (S - T) / G) ^ 2) - 1)) ∧
      IdentDistrib
        (fun ω ↦ heldPath ν G H T start (sourcePaths hB H ω ()))
        (fun ω ↦ heldPath ν G H S start (sourcePaths hB H ω ())) Q μ := by
  let c : ℝ := (ν : ℝ) * (S - T) / G
  let U : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
  let u : ℝ≥0 → Ω → Unit → ℝ := fun _ _ _ ↦ c
  have hu : Progressive ℱ u := fun _ ↦ stronglyMeasurable_const
  have hU (t : ℝ≥0) (ω : Ω) : ‖u t ω‖ ≤ U := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg c)).mpr
    intro _
    exact le_rfl
  obtain ⟨Q, hQ, heqv, hp, W, hW, hw⟩ := progressive_change_with_price hB hu U hU H
  refine ⟨Q, hQ, heqv, ?_, ?_⟩
  · intro A hA
    have hh := hp A hA
    have hUeq : (U : ℝ) = |c| := rfl
    rw [hUeq, Fintype.card_unique, Nat.cast_one, mul_one, sq_abs] at hh
    exact hh
  · have he : (fun ω ↦ heldPath ν G H T start (sourcePaths hB H ω ())) =ᵐ[μ]
        fun ω ↦ heldPath ν G H S start (W ω ()) := by
      filter_upwards [hw, common_source_version hB] with ω hω hv
      apply held_scalar_eq H.coe_nonneg ν S hs _ _
      · apply held_target_shift H.coe_nonneg ν T S _ _ _
          (scalarOU_dynamics H.coe_nonneg ν T hs _)
        intro t
        rw [loadedCompactPath_zero, loadedCompactPath_zero]
        change G * (W ω () ⟨⟨t, t.property.1⟩, bot_le, t.property.2⟩ -
          W ω () ⟨0, le_rfl, bot_le⟩) - 0 =
          G * (continuousSource hB () ⟨t, t.property.1⟩ ω - continuousSource hB () 0 ω) - 0 + _
        rw [hω () _, hω () _, hv () _, hv () _]
        simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero]
        rw [setIntegral_Ioc_timeMeasure]
        change G * (B () ⟨t, t.property.1⟩ ω - (∫ _ in (0 : ℝ)..(t : ℝ), c) - B () 0 ω) = _
        rw [intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        dsimp [c]
        field_simp
        ring
      · exact scalarOU_initial H.coe_nonneg ν T hs _
    have hm : Measurable (fun w : Unit → C(Icc (0 : ℝ≥0) H, ℝ) ↦
        heldPath ν G H S start (w ())) :=
      (heldPath_measurable ν G H S start).comp (measurable_pi_apply ())
    exact (IdentDistrib.of_ae_eq
      (((heldPath_measurable ν G H T start).comp
        ((measurable_pi_apply ()).comp (sourcePaths_measurable hB H))).aemeasurable)
      (heqv.1.ae_le he)).trans (hW.comp hm)

theorem heldPassage_price (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0)
    {G : ℝ} (hG : G ≠ 0) (H : ℝ≥0) {start : ℝ} (hs : 0 ≤ start) (α T S : ℝ) :
    |heldPassage hB ν G H start α T - heldPassage hB ν G H start α S| ≤
      Real.sqrt (Real.exp ((H : ℝ) * ((ν : ℝ) * (S - T) / G) ^ 2) - 1) := by
  obtain ⟨Q, _, _, hp, hd⟩ := held_change_law hB ν hG H hs T S
  have hA : MeasurableSet {x : C(HorizonTime (H : ℝ), ℝ) |
      compactFirstHit H.coe_nonneg α x ≤ H} :=
    measurableSet_le (compactFirstHit_measurable H.coe_nonneg α) measurable_const
  have he := congrArg ENNReal.toReal (hd.measure_mem_eq hA)
  have hprice := hp (heldEvent hB ν G H start α T) (heldEvent_measurable hB ν G H start α T)
  change Q.real (heldEvent hB ν G H start α T) = heldPassage hB ν G H start α S at he
  rw [he, abs_sub_comm] at hprice
  exact hprice

/-- The constructed reflected first-passage chance is continuous in its
held target, including the zero-target endpoint. Quantitative continuity
comes from equivalent path laws, so no boundary atom is assumed. -/
theorem heldPassage_continuous (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0)
    {G : ℝ} (hG : G ≠ 0) (H : ℝ≥0) {start : ℝ} (hs : 0 ≤ start) (α : ℝ) :
    Continuous (heldPassage hB ν G H start α) := by
  apply continuous_iff_continuousAt.mpr
  intro T
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Continuous (fun S : ℝ ↦
      Real.sqrt (Real.exp ((H : ℝ) * ((ν : ℝ) * (S - T) / G) ^ 2) - 1)) := by fun_prop
  have he : ∀ᶠ S in 𝓝 T,
      Real.sqrt (Real.exp ((H : ℝ) * ((ν : ℝ) * (S - T) / G) ^ 2) - 1) < ε :=
    (hc.continuousAt.eventually_lt_const (by simpa using hε))
  filter_upwards [he] with S hS
  rw [Real.dist_eq, abs_sub_comm]
  exact (heldPassage_price hB ν hG H hs α T S).trans_lt hS

end
end MindFormal.A699Shared
