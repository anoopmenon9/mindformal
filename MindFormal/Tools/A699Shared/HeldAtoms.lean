import MindFormal.Tools.A699Shared.InitialLift
import MindFormal.Tools.A699Shared.HeldLaw
import MindFormal.Tools.A699Shared.HitAtoms
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ReflectedOU
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}

/-- Every positive-time endpoint of the constructed zero-target reflected
OU process has no atom, for every nonnegative initial activity. The
integrating-factor decomposition reduces it to the proved Gaussian and
zero-start reflected laws without replacing the original innovation. -/
theorem initial_endpoint_atom (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hm : ∀ t, Measurable (W t))
    (he : ∀ᵐ ω ∂μ, ∀ t, W t ω = B () t ω)
    {H : ℝ≥0} (hH : 0 < H) {start : ℝ} (hs : 0 ≤ start) (α : ℝ) :
    μ {ω | scalarOU H.coe_nonneg ν 0 start (loadedPath G hc H ω)
      ⟨H, H.coe_nonneg, le_rfl⟩ = α} = 0 := by
  let hn : (0 : ℝ) < ν := hν
  let C := clockNN hn G H
  let d := Real.exp (-(ν : ℝ) * H)
  have hd : 0 < d := Real.exp_pos _
  have hC : C ≠ 0 := ne_of_gt (clock_pos hn hG (show (0 : ℝ) < H from hH))
  let := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := C) hC
  have hg : μ {ω | clockBrownian hn hG W C ω = α / d - start} = 0 :=
    ((clockBrownian_version hB hn hG hc he).hasLaw_eval C).measure_eq
      (measurableSet_singleton (α / d - start)) |>.trans (measure_singleton _)
  have hz : μ {ω | endpoint ν G hc H ω = α} = 0 :=
    ((endpoint_hasLaw hB hν hG hc hm he hH).measure_eq (measurableSet_singleton α)).trans
      (halfNormal_singleton (chi_pos hn hG (show (0 : ℝ) < H from hH)) α)
  apply measure_mono_null (t := {ω | clockBrownian hn hG W C ω = α / d - start} ∪
      {ω | endpoint ν G hc H ω = α}) _ (measure_union_null hg hz)
  intro ω hω
  change scalarOU H.coe_nonneg ν 0 start (loadedPath G hc H ω)
    ⟨H, H.coe_nonneg, le_rfl⟩ = α at hω
  rcases scalarOU_initial_alternatives H.coe_nonneg ν hs (loadedPath G hc H ω)
      (loadedPath_zero G hc H ω) ⟨H, H.coe_nonneg, le_rfl⟩ with hf | hf
  · left
    rw [hf, lift_loadedPath, integralProcess_clock hn hG] at hω
    change d * (clockBrownian hn hG W C ω + start) = α at hω
    have hh : clockBrownian hn hG W C ω + start = α / d :=
      (eq_div_iff hd.ne').mpr (by simpa only [mul_comm] using hω)
    change clockBrownian hn hG W C ω = α / d - start
    linarith
  · right
    exact hf.symm.trans hω

omit mΩ in
theorem initial_scalar_eval (ν : ℝ≥0) (G : ℝ)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (H : ℝ≥0)
    {start : ℝ} (hs : 0 ≤ start) (t : HorizonTime (H : ℝ)) (ω : Ω) :
    scalarOU H.coe_nonneg ν 0 start (loadedPath G hc H ω) t =
      scalarOU t.property.1 ν 0 start (loadedPath G hc ⟨t, t.property.1⟩ ω)
        ⟨t, t.property.1, le_rfl⟩ := by
  have he := scalarOU_prefix t.property.1 t.property.2 ν 0 hs (loadedPath G hc H ω)
  have hw : prefixPath t.property.2 (loadedPath G hc H ω) =
      loadedPath G hc ⟨t, t.property.1⟩ ω := by ext s; rfl
  rw [hw] at he
  exact congrArg (fun x : C(HorizonTime (t : ℝ), ℝ) ↦ x ⟨t, t.property.1, le_rfl⟩) he

/-- Finite-time endpoint atom exclusion for any held target and a
nonnegative start. The equivalent target-change law transfers the proved
zero-target endpoint result on the same original ground. -/
theorem held_endpoint_atom (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (H : ℝ≥0) {start : ℝ} (hs : 0 ≤ start) (T α : ℝ)
    (t : HorizonTime (H : ℝ)) (ht : 0 < (t : ℝ)) :
    μ {ω | heldPath ν G H T start (sourcePaths hB H ω ()) t = α} = 0 := by
  obtain ⟨Q, _, heqv, _, hl⟩ := held_change_law hB ν hG.ne' H hs T 0
  have hz : μ {ω | heldPath ν G H 0 start (sourcePaths hB H ω ()) t = α} = 0 := by
    have h := initial_endpoint_atom hB hν hG (continuousSource_continuous hB ())
      (continuousSource_measurable hB ())
      ((common_source_version hB).mono fun ω hω ↦ hω ())
      (show (0 : ℝ≥0) < ⟨t, t.property.1⟩ from ht) hs α
    have he (ω : Ω) : heldPath ν G H 0 start (sourcePaths hB H ω ()) t =
        scalarOU t.property.1 ν 0 start
          (loadedPath G (continuousSource_continuous hB ()) ⟨t, t.property.1⟩ ω)
            ⟨t, t.property.1, le_rfl⟩ :=
      initial_scalar_eval ν G (continuousSource_continuous hB ()) H hs t ω
    simp_rw [he]
    convert h using 1
    congr 1
  have hA : MeasurableSet {x : C(HorizonTime (H : ℝ), ℝ) | x t = α} :=
    (ContinuousMap.measurable_eval t) (measurableSet_singleton α)
  exact heqv.2 ((hl.measure_mem_eq hA).trans hz)

/-- Closed first passage has no finite atom for arbitrary nonnegative
subthreshold starts and held real targets. Infinity is retained as the
possible no-arrival atom on the compact window. -/
theorem held_firstHit_atom (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (H : ℝ≥0) {start α : ℝ} (hs : 0 ≤ start) (ha : start < α) (T : ℝ)
    (t : HorizonTime (H : ℝ)) :
    μ {ω | compactFirstHit H.coe_nonneg α
      (heldPath ν G H T start (sourcePaths hB H ω ())) = horizonClock t} = 0 := by
  by_cases ht : (t : ℝ) = 0
  · have ht0 : t = ⟨0, le_rfl, H.coe_nonneg⟩ := Subtype.ext ht
    have he : {ω | compactFirstHit H.coe_nonneg α
        (heldPath ν G H T start (sourcePaths hB H ω ())) = horizonClock t} = ∅ := by
      ext ω
      simp only [ht0, horizonClock, Real.toNNReal_zero, ENNReal.coe_zero,
        compactFirstHit_zero_iff, heldPath, scalarOU_initial _ ν T hs, not_le.mpr ha,
        mem_ofPred_eq, mem_empty_iff_false]
    rw [he, measure_empty]
  · apply compactFirstHit_atom_null μ H α _
      (Eventually.of_forall fun ω ↦ by
        change scalarOU H.coe_nonneg ν T start _ _ < α
        rwa [scalarOU_initial _ ν T hs]) t
    exact held_endpoint_atom hB hν hG H hs T α t
      (lt_of_le_of_ne t.property.1 (Ne.symm ht))

end
end MindFormal.A699Shared
