import MindFormal.Example.A641Awareness.ScalarSupport
import MindFormal.Tools.A641Awareness.ScalarScale
import MindFormal.Tools.A641Awareness.DecayCurve
import MindFormal.Tools.ReflectedOU.Consequences

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ZeroTargets
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def withNoise (P : Parameters) (ε : ℝ) (hε : 0<ε) : Parameters :=
  {P with noise := ε,noise_pos := hε}

def version (G : EquationGround Ω Coord) : ℝ≥0 → Ω → ℝ :=
  (G.isBrownian (.inr (.inl 0))).toIsPreBrownianReal.mk (G.brownian (.inr (.inl 0)))

theorem version_continuous (G : EquationGround Ω Coord) (ω : Ω) :
    Continuous (fun t ↦ version G t ω) :=
  (G.isBrownian (.inr (.inl 0))).toIsPreBrownianReal.continuous_mk ω

theorem version_measurable (G : EquationGround Ω Coord) (t : ℝ≥0) :
    Measurable (version G t) :=
  (G.isBrownian (.inr (.inl 0))).toIsPreBrownianReal.measurable_mk t

def unitPath (G : EquationGround Ω Coord) (H : ℝ≥0) (ω : Ω) :=
  ReflectedOU.loadedPath 1 (version_continuous G) H ω

def zeroEndpoint (P : Parameters) (G : EquationGround Ω Coord) (H : ℝ≥0) : Ω → ℝ :=
  ReflectedOU.endpoint ⟨P.rate,P.rate_pos.le⟩ 1 (version_continuous G) H

theorem ae_scalar_original (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (a : ℝ≥0) (v : Fin 2 → ℝ) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ,∀ t : HorizonTime (H:ℝ),
      mindActivity ((global P G hG a v ω).state t) 0=
        scalarOU H.coe_nonneg ⟨P.rate,P.rate_pos.le⟩ 0 a
          (scalePath P.noise (unitPath G H ω)) t := by
  have he := (G.isBrownian (.inr (.inl 0))).mk_ae_forall_eq
  filter_upwards [ae_fields P G hG a v,he,
    (G.isBrownian (.inr (.inl 0))).eval_zero_ae_eq_zero] with ω hω hv hz t
  have hw : actualScalarDriver (data P G hG a v).toPhysicalNoiseData H 0 ω=
      scalePath P.noise (unitPath G H ω) := by
    ext s
    change (global P G hG a v ω).driver ⟨s,s.property.1⟩ (.inr (.inl 0))=
      P.noise*(1*(version G ⟨s,s.property.1⟩ ω-version G 0 ω))
    rw [hω.1,driver_activity]
    change P.noise*G.brownian (.inr (.inl 0)) ⟨s,s.property.1⟩ ω=
      P.noise*(1*((G.isBrownian (.inr (.inl 0))).toIsPreBrownianReal.mk _
        ⟨s,s.property.1⟩ ω-(G.isBrownian (.inr (.inl 0))).toIsPreBrownianReal.mk _ 0 ω))
    rw [hv,hv,hz]
    ring
  have hh := congrArg (fun f : C(HorizonTime (H:ℝ),ℝ) ↦ f t)
    (scalar_identity P G hG a v ω H 0)
  change mindActivity ((global P G hG a v ω).state t) 0=_ at hh
  change mindActivity ((global P G hG a v ω).state t) 0=
    scalarOU H.coe_nonneg ⟨P.rate,P.rate_pos.le⟩ 0 a
      (actualScalarDriver (data P G hG a v).toPhysicalNoiseData H 0 ω) t at hh
  rw [hw] at hh
  exact hh

theorem measurable_activity (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (a : ℝ≥0) (v : Fin 2 → ℝ) (H : ℝ≥0) :
    Measurable (fun ω ↦ mindActivity ((global P G hG a v ω).state H) 0) := by
  exact frozen_coordinate_measurable (data P G hG a v).toPhysicalNoiseData (.inr (.inl 0)) H

theorem zeroEndpoint_positive (P : Parameters) (G : EquationGround Ω Coord)
    {H : ℝ≥0} (hH : 0<H) : ∀ᵐ ω ∂G.μ,0<zeroEndpoint P G H ω := by
  let : IsProbabilityMeasure G.μ := G.probability
  have hV := (G.isBrownian (.inr (.inl 0))).toIsPreBrownianReal.isBrownianReal_mk
  have hB := BrownianFiltration.singleton_natural hV (version_measurable G)
  have hL := ReflectedOU.endpoint_hasLaw hB
    (show 0<(⟨P.rate,P.rate_pos.le⟩:ℝ≥0) from P.rate_pos)
    (by norm_num : (0:ℝ)<1) (version_continuous G) (version_measurable G)
    (ae_of_all _ fun _ _ ↦ rfl) hH
  have hc : 0<ReflectedOU.chi P.rate 1 H :=
    ReflectedOU.chi_pos P.rate_pos (by norm_num) hH
  have hzero : ReflectedOU.halfNormal (ReflectedOU.chi P.rate 1 H) {0}=0 := by
    rw [ReflectedOU.halfNormal,Measure.map_apply measurable_abs (measurableSet_singleton 0)]
    have he : abs ⁻¹' ({0}:Set ℝ)={0} := by ext x;simp
    rw [he]
    exact gaussianReal_absolutelyContinuous 0
      (show (ReflectedOU.chi P.rate 1 H^2).toNNReal≠0 from
        (Real.toNNReal_pos.mpr (sq_pos_of_pos hc)).ne') (by simp)
  have hn : ∀ᵐ ω ∂G.μ,zeroEndpoint P G H ω≠0 := by
    rw [ae_iff]
    simpa only [zeroEndpoint,not_not] using
      (hL.measure_eq (p:=fun x : ℝ ↦ x=0) (measurableSet_singleton 0)).trans hzero
  filter_upwards [hn] with ω hω
  exact lt_of_le_of_ne
    ((scalarOU_dynamics H.coe_nonneg ⟨P.rate,P.rate_pos.le⟩ 0 le_rfl
      (unitPath G H ω)).nonnegative ⟨H,H.coe_nonneg,le_rfl⟩) (Ne.symm hω)

theorem ae_large_lower (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (a : ℝ≥0) (v : Fin 2 → ℝ) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ,P.noise*zeroEndpoint P G H ω ≤
      mindActivity ((global P G hG a v ω).state H) 0 := by
  filter_upwards [ae_scalar_original P G hG a v H] with ω hω
  rw [hω ⟨H,H.coe_nonneg,le_rfl⟩]
  have hs := congrArg (fun f : C(HorizonTime (H:ℝ),ℝ) ↦ f ⟨H,H.coe_nonneg,le_rfl⟩)
    (scalarOU_zero_scale H.coe_nonneg ⟨P.rate,P.rate_pos.le⟩ P.noise_pos.le (unitPath G H ω))
  have hh := scalarOU_start_mono H.coe_nonneg ⟨P.rate,P.rate_pos.le⟩ le_rfl a.coe_nonneg
    (scalePath P.noise (unitPath G H ω)) ⟨H,H.coe_nonneg,le_rfl⟩
  rw [hs] at hh
  exact hh

end
end MindFormal.A641Awareness.ZeroTargets
