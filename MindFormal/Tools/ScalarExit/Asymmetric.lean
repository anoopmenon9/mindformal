import MindFormal.Tools.ScalarExit.ExitLimit
import MindFormal.Tools.ScalarExit.Process
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Translating the interval multiplies both scale integrals by the same
strictly positive constant. -/
theorem scale_translate (K d a z c : ℝ) :
    scale K d (a+c) (z+c) = Real.exp (K*(c^2-2*d*c))*scale K (d-c) a z := by
  simp only [scale]
  rw [← intervalIntegral.integral_comp_add_right]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp [density]
  rw [← Real.exp_add]
  congr 1
  ring

theorem probability_translate (K d a b z c : ℝ) :
    probability K d (a+c) (b+c) (z+c) = probability K (d-c) a b z := by
  unfold probability
  rw [scale_translate,scale_translate]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

/-- The shifted OU path has the translated target and start on the original
Brownian ground. -/
theorem shifted_equation {Ω J : Type*} (B : J → ℝ≥0 → Ω → ℝ) (j : J)
    (X : ℝ≥0 → Ω → ℝ) (ν d x₀ σ c : ℝ)
    (eqn : ∀ t ω, X t ω = x₀+MathFin.AdaptedDrift.driftPath (fun t ω ↦ ν*(d-X t ω)) t ω+σ*B j t ω) :
    ∀ t ω, X t ω-c = (x₀-c)+
      MathFin.AdaptedDrift.driftPath (fun t ω ↦ ν*((d-c)-(X t ω-c))) t ω+σ*B j t ω := by
  intro t ω
  have he : (fun t ω ↦ ν*((d-c)-(X t ω-c))) = (fun t ω ↦ ν*(d-X t ω)) := by
    funext t ω; ring
  rw [he,eqn]
  ring

/-- OC1.7 on every absorbing interval, including both asymmetric intervals
in OC1.15. The stopping time is a centered absolute-level hit. -/
theorem asymmetric_exit_probability {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (j : J)
    (hBc : ∀ ω, Continuous fun t ↦ B j t ω) (hB0 : ∀ ω, B j 0 ω = 0)
    (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    {ν υ d a b x₀ : ℝ} (hν : 0 ≤ ν) (hυ : υ ≠ 0) (hab : a < b) (hx₀ : x₀ ∈ Icc a b)
    (h0 : ∀ ω, X 0 ω = x₀)
    (eqn : ∀ t ω, X t ω = x₀+MathFin.AdaptedDrift.driftPath (fun t ω ↦ ν*(d-X t ω)) t ω+(2*υ)*B j t ω) :
    μ.real {ω | stoppedValue X
      (levelHit (fun t ω ↦ |X t ω-(a+b)/2|) ((b-a)/2)) ω = b} =
      probability (ν/(4*υ^2)) d a b x₀ := by
  let c := (a+b)/2
  let L := (b-a)/2
  have hL : 0 < L := by dsimp [L]; linarith
  have hi : |x₀-c| ≤ L := abs_le.mpr ⟨by dsimp [c,L]; linarith [hx₀.1],by dsimp [c,L]; linarith [hx₀.2]⟩
  have h := ou_exit_probability hB j hBc hB0 (fun t ω ↦ X t ω-c)
    (fun t ↦ (hXa t).sub stronglyMeasurable_const) (fun ω ↦ (hXc ω).sub continuous_const)
    hν hυ hL hi (fun ω ↦ by rw [h0 ω]) (shifted_equation B j X ν d x₀ (2*υ) c eqn)
  have hs : {ω | stoppedValue (fun t ω ↦ X t ω-c)
      (levelHit (fun t ω ↦ |X t ω-c|) L) ω = L} =
      {ω | stoppedValue X (levelHit (fun t ω ↦ |X t ω-(a+b)/2|) ((b-a)/2)) ω = b} := by
    ext ω
    change X _ ω-c=L ↔ X _ ω=b
    dsimp [c,L]
    constructor <;> intro he <;> linarith
  rw [hs] at h
  have hp := probability_translate (ν/(4*υ^2)) d (-L) L (x₀-c) c
  have hleft : -L+c=a := by dsimp [L,c]; ring
  have hright : L+c=b := by dsimp [L,c]; ring
  rw [hleft,hright,sub_add_cancel] at hp
  exact h.trans hp.symm

/-- The explicit OU path functional realizes the scale law without a supplied
solution or a supplied hitting probability. -/
theorem constructed_exit_probability {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (j : J)
    (hBc : ∀ ω, Continuous fun t ↦ B j t ω) (hB0 : ∀ ω, B j 0 ω = 0)
    {ν υ d a b x₀ : ℝ} (hν : 0 ≤ ν) (hυ : υ ≠ 0) (hab : a < b) (hx₀ : x₀ ∈ Icc a b) :
    let Z := ouPath ν d x₀ (2*υ) (B j)
    μ.real {ω | stoppedValue Z (levelHit (fun t ω ↦ |Z t ω-(a+b)/2|) ((b-a)/2)) ω = b} =
      probability (ν/(4*υ^2)) d a b x₀ := by
  apply asymmetric_exit_probability hB j hBc hB0 _
    (ouPath_adapted ν d x₀ (2*υ) (B j) (hB.adapted j) hBc)
    (ouPath_continuous ν d x₀ (2*υ) (B j) hBc) hν hυ hab hx₀
    (ouPath_zero ν d x₀ (2*υ) (B j) hB0)
    (ouPath_equation ν d x₀ (2*υ) (B j) hBc)

end
end MindFormal.ScalarExit
