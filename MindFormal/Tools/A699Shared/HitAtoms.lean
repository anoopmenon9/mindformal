import MindFormal.Tools.A699Shared.PassageTime
import MindFormal.Tools.A699Shared.ScalarPrefix
import MindFormal.Tools.ReflectedOU.Endpoint
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- A continuous path starting below its closed bar equals the bar at
every finite first-hit time. Overshoot is excluded by the intermediate
value theorem, including a possible hit at the terminal endpoint. -/
theorem compactFirstHit_eq_level (H : ℝ≥0) (α : ℝ)
    (x : C(HorizonTime (H : ℝ), ℝ))
    (h0 : x ⟨0, le_rfl, H.coe_nonneg⟩ < α) (t : HorizonTime (H : ℝ))
    (ht : compactFirstHit H.coe_nonneg α x = horizonClock t) : x t = α := by
  have hh := compactFirstHit_hit_at H α x t ht
  apply le_antisymm _ hh
  by_contra hn
  have hα : α < x t := lt_of_not_ge hn
  let g := x.IccExtend H.coe_nonneg
  have he (s : HorizonTime (H : ℝ)) : g s = x s := Set.IccExtend_val H.coe_nonneg x s
  obtain ⟨s, hs, hxs⟩ := intermediate_value_Icc t.property.1 g.continuous.continuousOn
    (show α ∈ Icc (g 0) (g t) from ⟨by rw [he ⟨0, le_rfl, H.coe_nonneg⟩]; exact h0.le,
      by rw [he]; exact hα.le⟩)
  let u : HorizonTime (H : ℝ) := ⟨s, hs.1, hs.2.trans t.property.2⟩
  have hu : x u = α := (he u).symm.trans hxs
  have hut : u < t := lt_of_le_of_ne hs.2 (by
    intro hut
    rw [hut] at hu
    exact hα.ne' hu)
  have hb := compactFirstHit_before H.coe_nonneg α x u
    (by rw [ht]; exact horizonClock_strictMono hut)
  exact hb.ne hu

/-- Deterministic-time atoms of a closed first hit are controlled by the
endpoint's atom. This remains valid for arbitrary dependence among paths. -/
theorem compactFirstHit_atom_null {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℝ≥0) (α : ℝ) (x : Ω → C(HorizonTime (H : ℝ), ℝ))
    (h0 : ∀ᵐ ω ∂μ, x ω ⟨0, le_rfl, H.coe_nonneg⟩ < α)
    (t : HorizonTime (H : ℝ)) (ha : μ {ω | x ω t = α} = 0) :
    μ {ω | compactFirstHit H.coe_nonneg α (x ω) = horizonClock t} = 0 := by
  apply le_antisymm _ (zero_le)
  rw [← ha]
  apply measure_mono_ae
  filter_upwards [h0] with ω hω
  exact fun hh ↦ compactFirstHit_eq_level H α (x ω) hω t hh

theorem halfNormal_singleton {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ReflectedOU.halfNormal a {b} = 0 := by
  let := nullSingletonClass_gaussianReal (μ := (0 : ℝ))
    (v := (a ^ 2).toNNReal) (ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos ha)))
  rw [ReflectedOU.halfNormal, Measure.map_apply measurable_abs (measurableSet_singleton b)]
  apply measure_mono_null (t := ({b} ∪ {-b} : Set ℝ)) _
    (measure_union_null (measure_singleton b) (measure_singleton (-b)))
  intro z hz
  change |z| = b at hz
  by_cases h : 0 ≤ z
  · exact Or.inl (by simpa only [mem_singleton_iff, abs_of_nonneg h] using hz)
  · right
    rw [abs_of_neg (lt_of_not_ge h)] at hz
    change z = -b
    linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}

omit mΩ in
theorem loaded_scalar_eval (ν : ℝ≥0) (G : ℝ)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (H : ℝ≥0)
    (t : HorizonTime (H : ℝ)) (ω : Ω) :
    scalarOU H.coe_nonneg ν 0 0 (ReflectedOU.loadedPath G hc H ω) t =
      ReflectedOU.endpoint ν G hc ⟨t, t.property.1⟩ ω := by
  have he := scalarOU_prefix t.property.1 t.property.2 ν 0 (le_refl 0)
    (ReflectedOU.loadedPath G hc H ω)
  have hw : prefixPath t.property.2 (ReflectedOU.loadedPath G hc H ω) =
      ReflectedOU.loadedPath G hc ⟨t, t.property.1⟩ ω := by ext s; rfl
  rw [hw] at he
  exact congrArg (fun x : C(HorizonTime (t : ℝ), ℝ) ↦
    x ⟨t, t.property.1, le_rfl⟩) he

/-- Every finite-time atom of the zero-start, zero-target reflected OU
first passage vanishes at a positive bar, rate and constant loading.
This follows from the derived half-normal endpoint law and continuity;
there is still a no-hit atom at infinity on a finite horizon. -/
theorem zeroTarget_firstHit_atom (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G α : ℝ} (hG : 0 < G) (hα : 0 < α)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hm : ∀ t, Measurable (W t))
    (he : ∀ᵐ ω ∂μ, ∀ t, W t ω = B () t ω)
    (H : ℝ≥0) (t : HorizonTime (H : ℝ)) :
    μ {ω | ouFirstHit H.coe_nonneg ν 0 0 α (ReflectedOU.loadedPath G hc H ω) =
      horizonClock t} = 0 := by
  apply compactFirstHit_atom_null μ H α _
    (Eventually.of_forall fun ω ↦ by rwa [scalarOU_initial _ ν 0 (le_refl 0)])
  by_cases ht : (t : ℝ) = 0
  · have ht0 : t = ⟨0, le_rfl, H.coe_nonneg⟩ := Subtype.ext ht
    simp only [ht0, scalarOU_initial _ ν 0 (le_refl 0), hα.ne, ofPred_false, measure_empty]
  · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    have hl := ReflectedOU.endpoint_hasLaw hB hν hG hc hm he
      (show (0 : ℝ≥0) < ⟨t, t.property.1⟩ from htp)
    have hs : ReflectedOU.halfNormal
        (ReflectedOU.chi ν G (⟨t, t.property.1⟩ : ℝ≥0)) {α} = 0 :=
      halfNormal_singleton
        (ReflectedOU.chi_pos (show (0 : ℝ) < ν from hν) hG htp) α
    have heq := hl.measure_eq (p := fun x ↦ x = α) (measurableSet_singleton α)
    simpa only [loaded_scalar_eval] using heq.trans hs

end
end MindFormal.A699Shared
