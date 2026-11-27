import MindFormal.Tools.A699Shared.MovingAtoms
import MindFormal.Tools.A699Shared.HitAtoms
import MindFormal.Tools.A761WidthSharpness.Sources

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The two-coordinate positive-threshold corner is not hit.

`shifted_endpoint_atom`: a reflected decaying scalar driven by a Brownian
source plus any fixed continuous forcing that starts at zero has no atom at
a positive level at any positive time. `polar_pair`: two such scalars, the
first driven by one source and the second by a multiple of that source plus
an independent one, both starting below the level, first reach it at the
same time by `H` with probability zero. -/

namespace MindFormal.A773ChangeOfMeasure
noncomputable section
open Set MeasureTheory ProbabilityTheory A699Shared DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- The decaying reflected scalar with zero target. -/
def decayScalar (H : ℝ≥0) (ν : ℝ≥0) (start : ℝ) (w : C(HorizonTime (H : ℝ), ℝ)) :
    C(HorizonTime (H : ℝ), ℝ) :=
  movingScalar H.coe_nonneg ν (fun _ ↦ 0) intervalIntegrable_const start w

/-- The compact horizon of `ℝ≥0` inside the real horizon. -/
def horizonEmbed (H : ℝ≥0) : C(Icc (0 : ℝ≥0) H, HorizonTime (H : ℝ)) :=
  ⟨fun s ↦ ⟨((s : ℝ≥0) : ℝ), Set.mem_Icc.mpr ⟨(s : ℝ≥0).coe_nonneg,
    by exact_mod_cast s.property.2⟩⟩, by fun_prop⟩

/-- A fixed forcing as a compact source path, divided by the loading. -/
def forcingSource (H : ℝ≥0) (G : ℝ) (f : C(HorizonTime (H : ℝ), ℝ)) :
    C(Icc (0 : ℝ≥0) H, ℝ) :=
  ⟨fun s ↦ f (horizonEmbed H s) / G, (f.continuous.comp (horizonEmbed H).continuous).div_const G⟩

theorem loaded_add_forcing (H : ℝ≥0) {G : ℝ} (hG : G ≠ 0) (f : C(HorizonTime (H : ℝ), ℝ))
    (hf0 : f ⟨0, le_rfl, H.coe_nonneg⟩ = 0) (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    f + loadedCompactPath G H w = loadedCompactPath G H (w + forcingSource H G f) := by
  ext t
  have h0 : horizonEmbed H ⟨0, le_rfl, bot_le⟩ = ⟨0, le_rfl, H.coe_nonneg⟩ := rfl
  have ht : horizonEmbed H ⟨⟨t, t.property.1⟩, bot_le, t.property.2⟩ = t := rfl
  simp only [ContinuousMap.add_apply, loadedCompactPath, forcingSource, ContinuousMap.coe_mk,
    h0, ht, hf0, zero_div]
  field_simp
  ring

theorem loadedCompactPath_zero_at (G : ℝ) (H : ℝ≥0) (w : C(Icc (0 : ℝ≥0) H, ℝ)) :
    loadedCompactPath G H w ⟨0, le_rfl, H.coe_nonneg⟩ = 0 :=
  mul_eq_zero_of_right _ (sub_eq_zero.mpr rfl)

/-- A reflected decaying scalar driven by a Brownian source plus a fixed
forcing starting at zero has no atom at a positive level at a positive time. -/
theorem shifted_endpoint_atom {B : Unit → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G) (H : ℝ≥0)
    (f : C(HorizonTime (H : ℝ), ℝ)) (hf0 : f ⟨0, le_rfl, H.coe_nonneg⟩ = 0)
    {start : ℝ} (hs : 0 ≤ start) {a : ℝ} (ha : 0 < a)
    (t : HorizonTime (H : ℝ)) (ht : 0 < (t : ℝ)) :
    μ {ω | decayScalar H ν start (f + loadedCompactPath G H (sourcePaths hB H ω ())) t = a} =
      0 := by
  have heq := loaded_add_forcing H hG.ne' f hf0
  simp_rw [heq]
  let fs := forcingSource H G f
  let Φ : C(Icc (0 : ℝ≥0) H, ℝ) → ℝ := fun w ↦
    decayScalar H ν start (loadedCompactPath G H (w + fs)) t
  have hm : Measurable Φ := (ContinuousMap.measurable_eval t).comp
    ((movingScalar_measurable H.coe_nonneg ν _ _ start).comp
      ((loadedCompactPath_measurable G H).comp (measurable_id.add_const fs)))
  apply source_functional_atom_null hB H Φ hm a
  intro w r s hrs hr
  have hcomm (c : ℝ) : w + compactLinearPath H c + fs = w + fs + compactLinearPath H c := by
    abel
  have hh := moving_endpoint_linear_strict hν hG H (fun _ ↦ 0) intervalIntegrable_const hs
    (w + fs) hrs t ht (by
      have : Φ (w + compactLinearPath H r) = a := hr
      simp only [Φ, decayScalar, hcomm] at this
      rw [this]
      exact ha)
  intro hs'
  simp only [Φ, decayScalar, hcomm] at hr hs'
  rw [hr, hs'] at hh
  exact lt_irrefl _ hh

/-- The second coordinate of a two-source ground, as its own ground. -/
theorem secondGround {W : Bool → ℝ≥0 → Ω → ℝ} (hW : BrownianFiltration μ ℱ W) :
    BrownianFiltration μ ℱ (fun _ : Unit ↦ W false) where
  brownian _ := hW.brownian false
  adapted _ := hW.adapted false
  joint_independent := iIndepFun.of_subsingleton
  future_independent s := by
    refine indep_of_indep_of_le_right (hW.future_independent s) ?_
    let h : (Bool × ℝ≥0 → ℝ) → (Unit × ℝ≥0 → ℝ) := fun F p ↦ F (false, p.2)
    have hh : Measurable h := measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (false, p.2)
    calc MeasurableSpace.comap (fun z (p : Unit × ℝ≥0) ↦ W false (s + p.2) z - W false s z)
          inferInstance
        = MeasurableSpace.comap (h ∘ fun z (p : Bool × ℝ≥0) ↦ W p.1 (s + p.2) z - W p.1 s z)
          inferInstance := rfl
      _ = MeasurableSpace.comap (fun z (p : Bool × ℝ≥0) ↦ W p.1 (s + p.2) z - W p.1 s z)
          (MeasurableSpace.comap h inferInstance) := MeasurableSpace.comap_comp.symm
      _ ≤ _ := MeasurableSpace.comap_mono hh.comap_le

/-- Two decaying reflected scalars, the first driven by one source and the
second by a multiple of it plus an independent source, both starting below a
level, first reach it at the same time by `H` with probability zero. -/
theorem polar_pair {W : Bool → ℝ≥0 → Ω → ℝ} (hW : BrownianFiltration μ ℱ W)
    {ν : ℝ≥0} (hν : 0 < ν) (H : ℝ≥0) {G₁ G₂ : ℝ} (hG₂ : 0 < G₂) (c : ℝ)
    {x₁ x₂ α : ℝ} (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₁α : x₁ < α) (h₂α : x₂ < α) :
    μ {ω | compactFirstHit H.coe_nonneg α
          (decayScalar H ν x₁ (loadedCompactPath G₁ H (sourcePaths hW H ω true))) =
        compactFirstHit H.coe_nonneg α (decayScalar H ν x₂
          (loadedCompactPath c H (sourcePaths hW H ω true) +
            loadedCompactPath G₂ H (sourcePaths hW H ω false))) ∧
        compactFirstHit H.coe_nonneg α
          (decayScalar H ν x₁ (loadedCompactPath G₁ H (sourcePaths hW H ω true))) ≤ H} = 0 := by
  let X := C(Icc (0 : ℝ≥0) H, ℝ)
  let Z : Ω → X × X := fun ω ↦ (sourcePaths hW H ω true, sourcePaths hW H ω false)
  let E : Set (X × X) := {p | compactFirstHit H.coe_nonneg α
      (decayScalar H ν x₁ (loadedCompactPath G₁ H p.1)) =
    compactFirstHit H.coe_nonneg α (decayScalar H ν x₂
      (loadedCompactPath c H p.1 + loadedCompactPath G₂ H p.2)) ∧
    compactFirstHit H.coe_nonneg α (decayScalar H ν x₁ (loadedCompactPath G₁ H p.1)) ≤ H}
  have hS1 : Measurable (fun w : X ↦ compactFirstHit H.coe_nonneg α
      (decayScalar H ν x₁ (loadedCompactPath G₁ H w))) :=
    (compactFirstHit_measurable _ α).comp ((movingScalar_measurable _ ν _ _ x₁).comp
      (loadedCompactPath_measurable G₁ H))
  have hS2 : Measurable (fun p : X × X ↦ compactFirstHit H.coe_nonneg α (decayScalar H ν x₂
      (loadedCompactPath c H p.1 + loadedCompactPath G₂ H p.2))) :=
    (compactFirstHit_measurable _ α).comp ((movingScalar_measurable _ ν _ _ x₂).comp
      (((loadedCompactPath_measurable c H).comp measurable_fst).add
        ((loadedCompactPath_measurable G₂ H).comp measurable_snd)))
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun (hS1.comp measurable_fst) hS2).inter
      (measurableSet_le (hS1.comp measurable_fst) measurable_const)
  have hm1 : Measurable (fun ω ↦ sourcePaths hW H ω true) :=
    (measurable_pi_apply true).comp (sourcePaths_measurable hW H)
  have hm2 : Measurable (fun ω ↦ sourcePaths hW H ω false) :=
    (measurable_pi_apply false).comp (sourcePaths_measurable hW H)
  have hind : IndepFun (fun ω ↦ sourcePaths hW H ω true) (fun ω ↦ sourcePaths hW H ω false) μ :=
    (A761WidthSharpness.sourcePaths_iIndep hW H).indepFun (by decide)
  have hlaw : μ.map Z = (μ.map (fun ω ↦ sourcePaths hW H ω true)).prod
      (μ.map (fun ω ↦ sourcePaths hW H ω false)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mp hind
  have hset : {ω | compactFirstHit H.coe_nonneg α
          (decayScalar H ν x₁ (loadedCompactPath G₁ H (sourcePaths hW H ω true))) =
        compactFirstHit H.coe_nonneg α (decayScalar H ν x₂
          (loadedCompactPath c H (sourcePaths hW H ω true) +
            loadedCompactPath G₂ H (sourcePaths hW H ω false))) ∧
        compactFirstHit H.coe_nonneg α
          (decayScalar H ν x₁ (loadedCompactPath G₁ H (sourcePaths hW H ω true))) ≤ H} =
      Z ⁻¹' E := rfl
  rw [hset, ← Measure.map_apply (hm1.prodMk hm2) hE, hlaw, Measure.prod_apply hE]
  refine (lintegral_congr fun w ↦ ?_).trans lintegral_zero
  · by_cases hw : compactFirstHit H.coe_nonneg α
        (decayScalar H ν x₁ (loadedCompactPath G₁ H w)) ≤ H
    · obtain ⟨t, ht, -, -⟩ := compactFirstHit_attained H α _ hw
      have htpos : 0 < (t : ℝ) := by
        by_contra hc
        push Not at hc
        have ht0 : (t : ℝ) = 0 := le_antisymm hc t.property.1
        have hz : compactFirstHit H.coe_nonneg α
            (decayScalar H ν x₁ (loadedCompactPath G₁ H w)) = 0 := by
          rw [ht, ht0]
          simp
        exact absurd ((movingFirstHit_zero_iff H.coe_nonneg ν _ _ h₁ α _).mp hz) (not_le.mpr h₁α)
      let f := loadedCompactPath c H w
      have hf0 : f ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := loadedCompactPath_zero_at c H w
      have hmeas : Measurable (fun v : X ↦
          decayScalar H ν x₂ (f + loadedCompactPath G₂ H v) t) :=
        (ContinuousMap.measurable_eval t).comp ((movingScalar_measurable _ ν _ _ x₂).comp
          (measurable_const.add (loadedCompactPath_measurable G₂ H)))
      apply measure_mono_null (t := {v | decayScalar H ν x₂ (f + loadedCompactPath G₂ H v) t = α})
      · intro v hv
        obtain ⟨heq, -⟩ := hv
        have hfirst : compactFirstHit H.coe_nonneg α
            (decayScalar H ν x₂ (f + loadedCompactPath G₂ H v)) = horizonClock t := by
          rw [← heq, ht]
          rfl
        refine compactFirstHit_eq_level H α _ ?_ t hfirst
        rw [decayScalar, movingScalar_initial H.coe_nonneg ν _ _ h₂]
        exact h₂α
      · rw [show {v | decayScalar H ν x₂ (f + loadedCompactPath G₂ H v) t = α} =
          (fun v ↦ decayScalar H ν x₂ (f + loadedCompactPath G₂ H v) t) ⁻¹' {α} from rfl,
          Measure.map_apply hm2 (hmeas (measurableSet_singleton α))]
        exact shifted_endpoint_atom (secondGround hW) hν hG₂ H f hf0 h₂
          (lt_of_le_of_lt h₂ h₂α) t htpos
    · apply measure_mono_null (t := ∅) _ measure_empty
      intro v hv
      exact absurd hv.2 hw
end
end MindFormal.A773ChangeOfMeasure
