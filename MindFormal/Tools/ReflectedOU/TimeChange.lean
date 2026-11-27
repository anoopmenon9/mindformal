import MindFormal.Tools.ReflectedOU.IntegratingFactor
import MindFormal.Tools.ReflectedOU.ProcessLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- Minimal reflection commutes with an onto change of the compact time interval,
at its endpoint. This is an identity of running regulators, not an absolute-value
identity for a Brownian path. -/
theorem reflection_endpoint_comp {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (f : C(HorizonTime H, ℝ)) (g : C(HorizonTime K, ℝ))
    (c : HorizonTime H → HorizonTime K) (hc : Function.Surjective c)
    (he : c ⟨H, hH, le_rfl⟩ = ⟨K, hK, le_rfl⟩)
    (hf : ∀ s, f s = g (c s)) :
    floorReflection f ⟨H,hH,le_rfl⟩ = floorReflection g ⟨K,hK,le_rfl⟩ := by
  have hr : floorRegulator f ⟨H,hH,le_rfl⟩ =
      floorRegulator g ⟨K,hK,le_rfl⟩ := by
    apply le_antisymm
    · apply floorRegulator_le f _ (floorReflection_nonnegative g _).1
      intro s _
      rw [hf]
      exact (le_max_left _ _).trans (floorRegulator_ge g (c s) _ (c s).2.2)
    · apply floorRegulator_le g _ (floorReflection_nonnegative f _).1
      intro s _
      obtain ⟨r,rfl⟩ := hc s
      rw [← hf]
      exact (le_max_left _ _).trans (floorRegulator_ge f r _ r.2.2)
  change f _ + floorRegulator f _ = g _ + floorRegulator g _
  rw [hr,hf,he]

variable {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}

/-- The loaded, centered original driver used by the actual scalar solver. -/
def loadedPath (G : ℝ) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (t : ℝ≥0) (ω : Ω) : C(HorizonTime (t : ℝ),ℝ) :=
  ⟨fun s ↦ G*(W ⟨s,s.2.1⟩ ω-W 0 ω),
    continuous_const.mul (((hc ω).comp (by fun_prop)).sub continuous_const)⟩

/-- Endpoint of the existing zero-start, zero-target reflected OU solver. -/
def endpoint (ν : ℝ≥0) (G : ℝ) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  scalarOU t.coe_nonneg ν 0 0 (loadedPath G hc t ω) ⟨t,t.coe_nonneg,le_rfl⟩

theorem loadedPath_zero (G : ℝ) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (t : ℝ≥0) (ω : Ω) : loadedPath G hc t ω ⟨0,le_rfl,t.coe_nonneg⟩ = 0 := by
  change G*(W 0 ω-W 0 ω) = 0
  ring

theorem lift_loadedPath (ν G : ℝ) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (t : ℝ≥0) (ω : Ω) (s : HorizonTime (t : ℝ)) :
    lift t.coe_nonneg ν (loadedPath G hc t ω) s =
      integralProcess ν G W ⟨s,s.2.1⟩ ω := by
  change Real.exp (ν*s)*(G*(W ⟨s,s.2.1⟩ ω-W 0 ω)) - _ = _
  unfold integralProcess
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le s.2.1] at hr
  have hrt : r ∈ Icc (0 : ℝ) (t : ℝ) := ⟨hr.1,hr.2.trans s.2.2⟩
  change ν*Real.exp (ν*r)*(Set.IccExtend t.coe_nonneg
    (loadedPath G hc t ω) r) = _
  calc
    _ = ν*Real.exp (ν*r)*(loadedPath G hc t ω ⟨r,hrt⟩) :=
      congrArg (fun z : ℝ ↦ ν*Real.exp (ν*r)*z)
        (Set.IccExtend_val t.coe_nonneg (loadedPath G hc t ω) ⟨r,hrt⟩)
    _ = _ := by
      have he : (⟨r,hrt.1⟩ : ℝ≥0) = r.toNNReal := by
        exact (Real.toNNReal_of_nonneg hr.1).symm
      simp only [loadedPath,ContinuousMap.coe_mk,he]

/-- The pathwise integrating-factor and deterministic-clock identification for
the existing reflected scalar solver, including time zero. -/
theorem endpoint_time_change {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (t : ℝ≥0) (ω : Ω) :
    endpoint ν G hc t ω = Real.exp (-(ν : ℝ)*t) *
      BrownianReversal.floorEndpoint
        (fun ω ↦ clockBrownian_continuous (show (0 : ℝ) < ν from hν) hG (hc ω))
        (clockNN (show (0 : ℝ) < ν from hν) G t) ω := by
  let hn : (0 : ℝ) < ν := hν
  let T := clockNN hn G t
  let c : HorizonTime (t : ℝ) → HorizonTime (T : ℝ) := fun s ↦
    ⟨clockNN hn G ⟨s,s.2.1⟩,(clockNN hn G ⟨s,s.2.1⟩).coe_nonneg,
      (clockNN_strictMono hn hG).monotone s.2.2⟩
  have hc' : Function.Surjective c := by
    intro s
    let r := inverseClock hn hG ⟨s,s.2.1⟩
    have hr : r ≤ t := by
      apply (clockNN_strictMono hn hG).le_iff_le.mp
      rw [show clockNN hn G r = ⟨s,s.2.1⟩ from clock_inverse hn hG _]
      exact s.2.2
    refine ⟨⟨r,r.coe_nonneg,hr⟩,?_⟩
    apply Subtype.ext
    exact congrArg NNReal.toReal (clock_inverse hn hG ⟨s,s.2.1⟩)
  let g := BrownianReversal.samplePath
    (fun ω ↦ clockBrownian_continuous hn hG (hc ω)) T ω
  have he := reflection_endpoint_comp t.coe_nonneg T.coe_nonneg
    (lift t.coe_nonneg ν (loadedPath G hc t ω)) g c hc'
    (by apply Subtype.ext; rfl) (fun s ↦ by
      rw [lift_loadedPath]
      exact integralProcess_clock hn hG W ⟨s,s.2.1⟩ ω)
  unfold endpoint
  rw [scalarOU_eq_reflected_lift t.coe_nonneg ν _ (loadedPath_zero G hc t ω)]
  change Real.exp (-(ν : ℝ)*t) * _ = _
  rw [he]
  rfl

theorem endpoint_zero (ν : ℝ≥0) (G : ℝ)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (ω : Ω) : endpoint ν G hc 0 ω = 0 := by
  exact scalarOU_initial (H := (0 : ℝ)) le_rfl ν 0 le_rfl (loadedPath G hc 0 ω)

end
end MindFormal.ReflectedOU
