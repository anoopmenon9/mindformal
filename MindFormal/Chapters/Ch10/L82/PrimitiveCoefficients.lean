import MindFormal.Example.PageFamily
import MindFormal.Chapters.Ch10.L82.PrimitiveActivity

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The particular CR0.2 primitive formulas. The extra sensory gain and
small saturated presence are derived explicitly instead of identifying
them with the different saved page family. These coefficient statements
are ingredients of admission, not an assumed native operation certificate. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set
open scoped NNReal

def sensoryGain (N : ℕ) : ℝ := 4*N+1

def computationalDrive (N : ℕ) (χ u q : ℝ) (v : PageFamily.Values) : ℝ :=
  4*N*u+PageFamily.drive χ u q v

def computationalPresence (c : ℝ) (r : Unit → ℝ) : ℝ :=
  c*PageFamily.presence true r

theorem computational_drive_formula (N : ℕ) (χ u q : ℝ) (v : PageFamily.Values) :
    computationalDrive N χ u q v=sensoryGain N*u+χ*q+
      χ*Saturation.ratio u*(Saturation.magnitude (v 0 ())+Saturation.magnitude (v 1 ())) := by
  unfold computationalDrive sensoryGain PageFamily.drive
  ring

theorem sensory_gain_positive (N : ℕ) : 0<sensoryGain N := by
  unfold sensoryGain
  positivity

theorem computational_drive_bounds (N : ℕ) {χ u q : ℝ} (hχ : 0 ≤ χ)
    (hu : 0 ≤ u) (hq : q ∈ ({0,1}:Set ℝ)) (v : PageFamily.Values) :
    sensoryGain N*u ≤ computationalDrive N χ u q v ∧
      computationalDrive N χ u q v ≤ sensoryGain N*u+3*χ := by
  have h := PageFamily.drive_bounds hχ hu hq v
  unfold computationalDrive sensoryGain
  constructor <;> nlinarith

theorem computational_drive_nonnegative (N : ℕ) {χ u q : ℝ} (hχ : 0 ≤ χ)
    (hu : 0 ≤ u) (hq : q ∈ ({0,1}:Set ℝ)) (v : PageFamily.Values) :
    0 ≤ computationalDrive N χ u q v :=
  (mul_nonneg (sensory_gain_positive N).le hu).trans
    (computational_drive_bounds N hχ hu hq v).1

theorem computational_drive_input_monotone (N : ℕ) {χ : ℝ} (hχ : 0 ≤ χ)
    (q : ℝ) (v : PageFamily.Values) :
    MonotoneOn (fun u ↦ computationalDrive N χ u q v) (Ici 0) := by
  intro u hu w hw huw
  have h := PageFamily.drive_input_mono hχ q v hu hw huw
  have hn : (0:ℝ) ≤ 4*N := by positivity
  unfold computationalDrive
  exact add_le_add (mul_le_mul_of_nonneg_left huw hn) h

theorem computational_drive_focus (N : ℕ) (χ u q q' : ℝ) (v : PageFamily.Values) :
    computationalDrive N χ u q' v-computationalDrive N χ u q v=χ*(q'-q) := by
  unfold computationalDrive
  linear_combination PageFamily.drive_focus χ u q q' v

theorem computational_drive_attended (N : ℕ) {χ : ℝ} (hχ : 0<χ)
    (u : ℝ) (v : PageFamily.Values) :
    computationalDrive N χ u 0 v<computationalDrive N χ u 1 v := by
  have h := computational_drive_focus N χ u 0 1 v
  linarith

theorem computational_drive_magnitude (N : ℕ) {χ u : ℝ}
    (hχ : 0 ≤ χ) (hu : 0 ≤ u) (q : ℝ) (v w : PageFamily.Values)
    (h : ∀ b t,|v b t| ≤ |w b t|) :
    computationalDrive N χ u q v ≤ computationalDrive N χ u q w := by
  exact add_le_add_right (PageFamily.drive_magnitude_mono hχ hu q v w h) _

theorem computational_drive_zero (N : ℕ) (χ : ℝ) (v : PageFamily.Values) :
    computationalDrive N χ 0 0 v=0 := by
  simp [computationalDrive,PageFamily.drive_zero_input]

/-- Each bounded-domain drive proof composes the saved nonlinear drive
with the fixed linear sensory correction. No smoothness is asserted across
an unqualified negative-input pole. -/
theorem computational_drive_regular (N : ℕ) (χ : ℝ) : LipschitzOnBalls
    (fun z : ℝ × ℝ × PageFamily.Values ↦ computationalDrive N χ z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1}:Set ℝ)} := by
  intro R hR
  obtain ⟨K,hK⟩ := PageFamily.drive_regular χ R hR
  let L : ℝ →L[ℝ] ℝ := (4*(N:ℝ)) • ContinuousLinearMap.id ℝ ℝ
  have hL := L.lipschitzWith.comp_lipschitzOnWith
    (LipschitzWith.prod_fst.lipschitzOnWith (s:=
      {z : ℝ × ℝ × PageFamily.Values | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1}:Set ℝ)} ∩
        Metric.closedBall 0 R))
  exact ⟨_,by simpa [computationalDrive,L,add_comm] using hL.add hK⟩

theorem computational_drive_branch_regular (N : ℕ) (χ q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × PageFamily.Values ↦ computationalDrive N χ z.1 q z.2)
    {z | 0 ≤ z.1} := by
  intro R hR
  obtain ⟨K,hK⟩ := PageFamily.drive_branch_regular χ q R hR
  let L : ℝ →L[ℝ] ℝ := (4*(N:ℝ)) • ContinuousLinearMap.id ℝ ℝ
  have hL := L.lipschitzWith.comp_lipschitzOnWith
    (LipschitzWith.prod_fst.lipschitzOnWith (s:=
      {z : ℝ × PageFamily.Values | 0 ≤ z.1} ∩ Metric.closedBall 0 R))
  exact ⟨_,by simpa [computationalDrive,L,add_comm] using hL.add hK⟩

theorem computational_drive_growth (N : ℕ) {χ : ℝ} (hχ : 0 ≤ χ) :
    ∃ G : ℝ,0 ≤ G ∧ ∀ u,0 ≤ u → ∀ q ∈ ({0,1}:Set ℝ),∀ v,
      |computationalDrive N χ u q v| ≤ G*(1+u+‖v‖) := by
  refine ⟨sensoryGain N+3*χ,by positivity [sensory_gain_positive N],?_⟩
  intro u hu q hq v
  have h := computational_drive_bounds N hχ hu hq v
  rw [abs_of_nonneg (computational_drive_nonnegative N hχ hu hq v)]
  have hg := sensory_gain_positive N
  nlinarith [norm_nonneg v,mul_nonneg (show 0 ≤ 3*χ by positivity) hu,
    mul_nonneg (show 0 ≤ sensoryGain N+3*χ by positivity) (norm_nonneg v)]

theorem computational_presence_bounds {c : ℝ} (hc : 0<c)
    (r : Unit → ℝ) (hr : 0 ≤ r) :
    0 ≤ computationalPresence c r ∧ computationalPresence c r<c := by
  have h := Saturation.ratio_bounds (hr ())
  change 0 ≤ c*Saturation.ratio (r ()) ∧ c*Saturation.ratio (r ())<c
  constructor
  · exact mul_nonneg hc.le h.1
  · nlinarith

theorem computational_presence_zero (c : ℝ) : computationalPresence c 0=0 := by
  simp [computationalPresence,PageFamily.presence,Saturation.ratio]

theorem computational_presence_monotone {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (computationalPresence c) {r | 0 ≤ r} := by
  intro r hr s hs hrs
  exact mul_le_mul_of_nonneg_left ((PageFamily.presence_order true).2.1 hr hs hrs) hc

theorem computational_presence_regular (c : ℝ) :
    LipschitzOnBalls (computationalPresence c) {r | 0 ≤ r} := by
  let L : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have h := L.lipschitzWith.comp_lipschitzOnWith (PageFamily.presence_lipschitz true)
  intro R _
  refine ⟨‖L‖₊*1,LipschitzOnWith.of_dist_le_mul fun r hr s hs ↦ ?_⟩
  simpa [computationalPresence,L] using h.dist_le_mul r hr.1 s hs.1

theorem computational_presence_differentiable (c : ℝ) :
    DifferentiableOn ℝ (computationalPresence c) {r | 0 ≤ r} := by
  intro r hr
  exact ((PageFamily.presence_deriv true r hr).const_mul c).differentiableAt.differentiableWithinAt

theorem computational_presence_derivative (c : ℝ) (r : Unit → ℝ) (hr : 0 ≤ r) :
    fderivWithin ℝ (computationalPresence c) {r | 0 ≤ r} r=
      c • fderivWithin ℝ (PageFamily.presence true) {r | 0 ≤ r} r :=
  fderivWithin_const_mul (orthant_uniqueDiffOn Unit r hr)
    (PageFamily.presence_deriv true r hr).differentiableAt.differentiableWithinAt c

theorem computational_presence_derivative_regular (c : ℝ) :
    LipschitzOnBalls (fderivWithin ℝ (computationalPresence c) {r | 0 ≤ r}) {r | 0 ≤ r} := by
  intro R hR
  obtain ⟨K,hK⟩ := PageFamily.presence_derivative_regular true R hR
  let L : ((Unit → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) :=
    c • ContinuousLinearMap.id ℝ _
  have h := L.lipschitzWith.comp_lipschitzOnWith hK
  refine ⟨‖L‖₊*K,LipschitzOnWith.of_dist_le_mul fun r hr s hs ↦ ?_⟩
  rw [computational_presence_derivative c r hr.1,
    computational_presence_derivative c s hs.1]
  exact h.dist_le_mul r hr s hs

theorem computational_presence_growth (c : ℝ) :
    PrimitiveGrowth (computationalPresence c) {r | 0 ≤ r} := by
  refine ⟨|c|,abs_nonneg _,fun r hr ↦ ?_⟩
  have hl := (PageFamily.presence_lipschitz true).dist_le_mul r hr 0 (by simp)
  rw [(PageFamily.presence_order true).2.2,dist_zero_right,dist_zero_right] at hl
  simp only [NNReal.coe_one,one_mul] at hl
  change |c*PageFamily.presence true r| ≤ |c| * (1+‖r‖)
  rw [abs_mul]
  have hb : |PageFamily.presence true r| ≤ 1+‖r‖ := by
    simpa only [Real.norm_eq_abs] using (hl.trans (by linarith : ‖r‖ ≤ 1+‖r‖))
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg c)

end
end MindFormal.Logic.L82.Paper
