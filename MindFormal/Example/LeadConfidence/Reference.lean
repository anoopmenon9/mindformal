import MindFormal.Tools.ScalarExit.Process
import MindFormal.Tools.ScalarExit.Tube
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Either activity reconstructed from the conserved total and the scalar OU
contrast. `sign=1` is the favoured label; `sign=-1` is its rival. -/
def raceActivity {Ω : Type*} (ν d S υ sign : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) (ω : Ω) : C(HorizonTime (H:ℝ),ℝ) :=
  ⟨fun t ↦ (S+sign*ScalarExit.ouPath ν d 0 (2*υ) B (t:ℝ).toNNReal ω)/2,
    (continuous_const.add (((ScalarExit.ouPath_continuous ν d 0 (2*υ) B hc ω).comp
      (continuous_real_toNNReal.comp continuous_subtype_val)).const_mul sign)).div_const 2⟩

def raceDriver {Ω : Type*} (υ sign : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) (ω : Ω) : C(HorizonTime (H:ℝ),ℝ) :=
  ⟨fun t ↦ sign*υ*B (t:ℝ).toNNReal ω,
    ((hc ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)).const_mul _⟩

/-- The two reconstructed activities solve the held I equations on the
original source. This derives the shared-forcing equation used in the tube. -/
theorem race_equation {Ω : Type*} (ν d S υ sign : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (h0 : ∀ ω, B 0 ω=0)
    (H : ℝ≥0) (ω : Ω) :
    let y := raceActivity ν d S υ sign B hc H ω
    let v := raceDriver υ sign B hc H ω
    ∀ t, y t = y ⟨0,le_rfl,H.coe_nonneg⟩+
      (∫ s in (0:ℝ)..(t:ℝ), ν*((S+sign*d)/2-y.IccExtend H.coe_nonneg s))+
        (v t-v ⟨0,le_rfl,H.coe_nonneg⟩) := by
  dsimp only
  intro t
  let y := raceActivity ν d S υ sign B hc H ω
  have hi : (∫ s in (0:ℝ)..(t:ℝ), ν*((S+sign*d)/2-y.IccExtend H.coe_nonneg s)) =
      (sign/2)*(∫ s in (0:ℝ)..(t:ℝ), ν*(d-ScalarExit.ouPath ν d 0 (2*υ) B s.toNNReal ω)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    have hsH : s ∈ Icc (0:ℝ) H := ⟨hs.1,hs.2.trans t.property.2⟩
    have he : y.IccExtend H.coe_nonneg s = y ⟨s,hsH⟩ := Set.IccExtend_val H.coe_nonneg y ⟨s,hsH⟩
    change ν*((S+sign*d)/2-y.IccExtend H.coe_nonneg s) = _
    rw [he]
    change ν*((S+sign*d)/2-(S+sign*ScalarExit.ouPath ν d 0 (2*υ) B s.toNNReal ω)/2)=_
    ring
  have he := ScalarExit.ouPath_equation ν d 0 (2*υ) B hc (t:ℝ).toNNReal ω
  rw [MathFin.AdaptedDrift.driftPath,setIntegral_Ioc_timeMeasure,
    Real.coe_toNNReal _ t.property.1,zero_add] at he
  change y t=y ⟨0,le_rfl,H.coe_nonneg⟩+_+_
  rw [hi]
  dsimp only [y,raceActivity,raceDriver,ContinuousMap.coe_mk]
  rw [Real.toNNReal_zero,ScalarExit.ouPath_zero ν d 0 (2*υ) B h0,h0 ω]
  linear_combination (sign/2)*he

/-- No supplied integrability is needed for the held scalar reference. -/
theorem race_integrable {Ω : Type*} (ν d S υ sign : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun t ↦ ν*((S+sign*d)/2-
      (raceActivity ν d S υ sign B hc H ω).IccExtend H.coe_nonneg t)) volume 0 H :=
  (continuous_const.sub (ContinuousMap.continuous _)).const_mul ν |>.intervalIntegrable _ _

theorem race_total {Ω : Type*} (ν d S υ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) (ω : Ω) (t : HorizonTime (H:ℝ)) :
    raceActivity ν d S υ 1 B hc H ω t+raceActivity ν d S υ (-1) B hc H ω t=S := by
  dsimp [raceActivity]
  ring

theorem race_initial {Ω : Type*} (ν d S υ sign : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (h0 : ∀ ω, B 0 ω=0) (H : ℝ≥0) (ω : Ω) :
    raceActivity ν d S υ sign B hc H ω ⟨0,le_rfl,H.coe_nonneg⟩=S/2 := by
  simp [raceActivity,ScalarExit.ouPath_zero ν d 0 (2*υ) B h0]

end
end MindFormal.LeadConfidence
