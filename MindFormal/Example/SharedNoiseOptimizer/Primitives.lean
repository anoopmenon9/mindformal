import MindFormal.Example.PageReductions.FlatFamily
import MindFormal.Example.SharedNoiseOptimizer.Reads
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Primitive data of the OC18 shared-noise family. These data do not include
a solved run, symmetry, a finite action time, or an optimizer-agreement field. -/

namespace MindFormal.SharedNoiseOptimizer
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- 03.19 OC18: the original source basis includes all scalar coordinates;
three distinct basis coordinates will drive activity, relation and value rows. -/
abbrev Coord := CoordinateIndex (Fin 2) 1 Unit Unit

/-- 03.19 OC18: the state retains all four relation coordinates, two
activities, both scalar values and both deterministic trace coordinates. -/
abbrev State := MindState (Fin 2) 1 Unit Unit

/-- 03.19 OC18: all free primitive coefficients and initial signed levels.
Only source inequalities are fields; there is no admission or event certificate.
The single horizon and trace rate are one, as prescribed by OC9. -/
structure Parameters where
  β : ℝ
  drive : ℝ
  residue : ℝ
  gain : ℝ
  learning : ℝ
  Gx : ℝ
  GW : ℝ
  Gv : ℝ
  input : ℝ
  W₀ : ℝ
  vL : ℝ
  Δ : ℝ
  c₀ : ℝ
  ω : ℝ
  iota : ℝ
  pause : Bool → ℝ
  β_pos : 0 < β
  β_lt_one : β < 1
  drive_pos : 0 < drive
  residue_pos : 0 < residue
  gain_pos : 0 < gain
  learning_pos : 0 < learning
  Gx_pos : 0 < Gx
  GW_pos : 0 < GW
  Gv_pos : 0 < Gv
  input_pos : 0 < input
  Δ_pos : 0 < Δ
  c₀_pos : 0 < c₀
  c₀_lt_ω : c₀ < ω
  iota_gt : ω + c₀ < iota
  pause_pos : ∀ c, 0 < pause c

/-- 03.19 OC18: the source primitive inequalities have a concrete compatible
choice, with positive learning/noise and a strict value and threshold gap. -/
theorem parameters_nonempty : Nonempty Parameters := by
  exact ⟨{
    β := 1/2, drive := 1, residue := 1, gain := 1, learning := 1
    Gx := 1, GW := 1, Gv := 1, input := 1, W₀ := 0, vL := 0, Δ := 1
    c₀ := 1/4, ω := 1, iota := 2, pause := fun _ ↦ 1
    β_pos := by norm_num, β_lt_one := by norm_num
    drive_pos := by norm_num, residue_pos := by norm_num
    gain_pos := by norm_num, learning_pos := by norm_num
    Gx_pos := by norm_num, GW_pos := by norm_num, Gv_pos := by norm_num
    input_pos := by norm_num, Δ_pos := by norm_num, c₀_pos := by norm_num
    c₀_lt_ω := by norm_num, iota_gt := by norm_num, pause_pos := by intro c; norm_num }⟩

/-- 03.19 OC18: the inherited OC9 activity constants are exactly ν=σ=1
and g=1/10. Both activities still use I's full shared normalization pool. -/
def activity : ActivityParameters where
  ν := 1
  σ := 1
  g := 1/10
  ν_pos := by norm_num
  σ_pos := by norm_num
  g_pos := by norm_num
  g_lt_one := by norm_num

/-- 03.19 OC18: both primary inputs enter the one scalar delivery with
weight one half. No input is replaced by a selected action or a sum delivery. -/
def delivery : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  (1/2 : ℝ) • LinearMap.pi (fun _ : Fin 1 ↦
    (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj (1 : Fin 2))

/-- 03.19 OC18: all activities share one original source, all relations
another and all values a third. Trace rows remain zero in the actual matrix. -/
def source : Coord → Coord
  | .inr (.inl _) => .inr (.inl 0)
  | .inl _ => .inl (0,0)
  | .inr (.inr (.inl _)) => .inr (.inr (.inl (0,0,())))
  | .inr (.inr (.inr _)) => .inr (.inr (.inr (0,())))

/-- 03.19 OC18: every C2-required scalar row has its positive primitive
amplitude. The flat matrix construction below makes deterministic trace rows zero. -/
def loading (P : Parameters) : Coord → ℝ
  | .inr (.inl _) => P.Gx
  | .inl _ => P.GW
  | .inr (.inr (.inl _)) => P.Gv
  | .inr (.inr (.inr _)) => P.Gx

/-- 03.19 OC18: identical OC9 primitives reuse the verified flat interface.
The only read changed below is the specified bounded value-dependent output. -/
def flat (P : Parameters) : PageReductions.Flat.Parameters 2 where
  activity := activity
  β := P.β
  focus := P.drive
  residue := P.residue
  gain := P.gain
  rate := 1
  saturated := false
  κ := delivery
  awareness := 0
  attention := P.iota
  action := P.ω
  outputs := fun _ ↦ true
  pause := P.pause
  noise := loading P
  source := source
  β_pos := P.β_pos
  β_lt_one := P.β_lt_one
  focus_pos := P.drive_pos
  gain_pos := P.gain_pos
  rate_pos := by norm_num
  awareness_nonneg := le_rfl
  pause_pos := P.pause_pos
  noise_pos := by
    intro c
    rcases c with c | (c | (c | c))
    · exact P.GW_pos
    · exact P.Gx_pos
    · exact P.Gv_pos
    · exact P.Gx_pos
  κ_nonnegative := by
    intro u hu b
    change 0 ≤ (1/2 : ℝ) * (u 0 + u 1)
    exact mul_nonneg (by norm_num) (add_nonneg (hu 0) (hu 1))

/-- 03.19 OC18: the complete I--V instance has Y=x, O=x+c₀*tanh(v),
both sensed/primary outputs, full II/III writers and the specified shared rows.
Optimizer utility is the scalar value; it is not the native attention read. -/
def mind (P : Parameters) : EquationInstance 2 1 Unit Unit Coord :=
  { PageReductions.Flat.mind (flat P) with
    η := fun _ ↦ P.learning
    reads := { (PageReductions.Flat.mind (flat P)).reads with
      output := ⟨score P.c₀, (score_lipschitz P.c₀).continuous⟩ } }

/-- 03.19 OC18: primitive admission is derived from these explicit data.
C2 allows shared rows and singular joint covariance; no solution, symmetry,
finite hit or behavioral conclusion is an input to this admission proof. -/
theorem admission (P : Parameters) : InstanceAdmission (mind P) := by
  let h := PageReductions.Flat.admission (flat P)
  refine { h with
    learning_positive := fun _ ↦ P.learning_pos
    regular := {
      transform := h.regular.transform
      drive := h.regular.drive
      residue := h.regular.residue
      presence := h.regular.presence
      reward := h.regular.reward
      response := h.regular.response
      gain := h.regular.gain
      beta_nonnegative := h.regular.beta_nonnegative
      beta_le_one := h.regular.beta_le_one
      drive_growth := h.regular.drive_growth
      reward_growth := h.regular.reward_growth
      response_growth := h.regular.response_growth
      gain_bound := h.regular.gain_bound }
    output_bounded_lipschitz := fun _ _ ↦ ⟨_, (score_lipschitz P.c₀).lipschitzOnWith⟩
    output_lipschitz := (score_lipschitz P.c₀).locallyLipschitz
    output_growth := ?_
    output_activity_monotone := ?_
    output_value_monotone := ?_ }
  · refine ⟨1 + P.c₀, by linarith [P.c₀_pos], fun z ↦ ?_⟩
    have hx : |z.val.1| ≤ ‖z.val‖ := norm_fst_le z.val
    have ht := (Real.abs_tanh_lt_one (scalarValue z)).le
    change |score P.c₀ z| ≤ _
    calc
      _ ≤ |z.val.1| + |P.c₀ * Real.tanh (scalarValue z)| := abs_add_le _ _
      _ ≤ ‖z.val‖ + P.c₀ := by
        rw [abs_mul, abs_of_pos P.c₀_pos]
        nlinarith [P.c₀_pos]
      _ ≤ (1 + P.c₀) * (1 + ‖z.val‖) := by nlinarith [norm_nonneg z.val, P.c₀_pos]
  · intro v x y hxy
    change (x : ℝ) + P.c₀ * Real.tanh (v 0 ()) ≤
      (y : ℝ) + P.c₀ * Real.tanh (v 0 ())
    have hxy' : (x : ℝ) ≤ (y : ℝ) := hxy
    linarith
  · intro b t
    have hb : b = 0 := Subsingleton.elim _ _
    have ht : t = () := Subsingleton.elim _ _
    subst b t
    refine Or.inl ?_
    intro x v a b hab
    dsimp [mind, score, scalarValue]
    simp only [Function.update_self]
    linarith [mul_le_mul_of_nonneg_left (tanh_strictMono.monotone hab) P.c₀_pos.le]

/-- 03.19 OC18: the instance's constant noise matrix is constructed from
the same shared original basis and does not replace the primitive C2 check. -/
def constantNoise (P : Parameters) : ConstantInstanceNoise (mind P) :=
  ⟨PageReductions.Flat.matrix (flat P), fun _ ↦ rfl⟩

/-- 03.19 OC18: values have their deliberate strict preparation gap while
all four relations agree, and activities and deterministic traces start at zero. -/
def startValue (P : Parameters) : State
  | .inl _ => P.W₀
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (i,_,_))) => if i = 0 then P.vL + P.Δ else P.vL
  | .inr (.inr (.inr _)) => 0

/-- 03.19 OC18: the explicit initial state satisfies physical nonnegative
activity and trace requirements; signed relations and values are unrestricted. -/
def start (P : Parameters) : PhysicalState 2 1 Unit Unit :=
  ⟨startValue P, ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩⟩

/-- 03.19 OC18: the initial scalar utility gap is exactly the positive
primitive Δ, independently of the common relation preparation and input. -/
theorem start_gap (P : Parameters) :
    startValue P (.inr (.inr (.inl (0,0,())))) -
      startValue P (.inr (.inr (.inl (1,0,())))) = P.Δ := by
  simp [startValue]

/-- 03.19 OC18: every output score of the explicit preparation is strictly
unqualified, including both distinct signed values; the mandatory positive-time
argument therefore cannot be replaced by an immediate initial action. -/
theorem start_scores (P : Parameters) (i : Fin 2) :
    score P.c₀ ⟨(mindActivity (startValue P) i, mindValue (startValue P) i), le_rfl⟩ < P.ω :=
  score_initial_unqualified P.c₀_pos P.c₀_lt_ω _

end
end MindFormal.SharedNoiseOptimizer
