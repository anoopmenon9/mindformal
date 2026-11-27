import MindFormal.Example.SymmetricZeroTarget.Targets
import MindFormal.Run.ReflectedOU.OriginalSource
import MindFormal.Tools.ReflectedOU.Consequences
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.SymmetricZeroTarget
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The global builder's common continuous version of the original activity
source, including its F0-measurable null-set extension. -/
def brownian (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (global P G hG ω).driver t (.inr (.inl 0))/P.G

theorem brownian_continuous (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    Continuous (fun t ↦ brownian P G hG t ω) :=
  ((continuous_apply _).comp (global P G hG ω).driver.continuous).div_const _

theorem brownian_measurable (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (t : ℝ≥0) : Measurable (brownian P G hG t) := by
  have hm := (ContinuousMap.measurable_eval (Y := ℝ)
    (⟨t,t.coe_nonneg,le_rfl⟩ : HorizonTime (t:ℝ))).comp
      (actualScalarDriver_measurable (data P G hG).toPhysicalNoiseData t 0)
  exact hm.div_const P.G

theorem brownian_zero (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) : brownian P G hG 0 ω = 0 := by
  unfold brownian
  rw [(global P G hG ω).driver_zero]
  simp

theorem ae_brownian_original (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t, brownian P G hG t ω = G.brownian (.inr (.inl 0)) t ω := by
  filter_upwards [ae_fields P G hG] with ω hω t
  unfold brownian
  rw [hω.1,loading_formula]
  change P.G*G.brownian (.inr (.inl 0)) t ω/P.G = _
  exact mul_div_cancel_left₀ _ (ne_of_gt P.G_pos)

theorem ae_loaded_driver (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ H : ℝ≥0, ∀ i : Fin 2,
      actualScalarDriver (data P G hG).toPhysicalNoiseData H i ω =
        ReflectedOU.loadedPath P.G (brownian_continuous P G hG) H ω := by
  filter_upwards [ae_fields P G hG,ae_brownian_original P G hG] with ω hω hb H i
  ext t
  change (global P G hG ω).driver ⟨t,t.2.1⟩ (.inr (.inl i)) =
    P.G*(brownian P G hG ⟨t,t.2.1⟩ ω-brownian P G hG 0 ω)
  rw [hω.1,loading_formula,hb,brownian_zero]
  simp [mindFloor,loading,source]

def rate (P : Parameters) : ℝ≥0 := ⟨P.activity.ν,P.activity.ν_pos.le⟩

def activityAt (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) (t : ℝ≥0) (ω : Ω) : ℝ :=
  mindActivity ((global P G hG ω).state t) i

/-- Each actual activity is the constructed reflected OU driven by its same
original loaded Brownian coordinate, on one event before every horizon. -/
theorem ae_endpoint_identity (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ≥0, ∀ i : Fin 2,
      activityAt P G hG i t ω = ReflectedOU.endpoint (rate P) P.G
        (brownian_continuous P G hG) t ω := by
  filter_upwards [ae_scalar_identity P G hG,ae_loaded_driver P G hG]
    with ω hs hw t i
  have he := congrArg (fun x : C(HorizonTime (t:ℝ),ℝ) ↦ x ⟨t,t.coe_nonneg,le_rfl⟩)
    (hs t i)
  change activityAt P G hG i t ω = scalarOU t.coe_nonneg (rate P) 0 0
    (actualScalarDriver (data P G hG).toPhysicalNoiseData t i ω) _ at he
  rw [hw] at he
  exact he

theorem activity_measurable (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) (t : ℝ≥0) :
    Measurable (activityAt P G hG i t) :=
  (ContinuousMap.measurable_eval (Y := ℝ)
    (⟨t,t.coe_nonneg,le_rfl⟩ : HorizonTime (t:ℝ))).comp
      (actualScalarPath_measurable (data P G hG).toPhysicalNoiseData t i)

theorem activity_hasLaw (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (i : Fin 2) {t : ℝ≥0} (ht : 0 < t) :
    HasLaw (activityAt P G hG i t) (ReflectedOU.halfNormal
      (ReflectedOU.chi P.activity.ν P.G t)) G.μ := by
  let := G.probability
  apply (ReflectedOU.endpoint_hasLaw (ReflectedOU.original_source G (.inr (.inl 0)))
    (ν := rate P) P.activity.ν_pos P.G_pos (brownian_continuous P G hG)
    (brownian_measurable P G hG) (ae_brownian_original P G hG) ht).congr
  filter_upwards [ae_endpoint_identity P G hG] with ω hω
  exact hω t i

end
end MindFormal.SymmetricZeroTarget
