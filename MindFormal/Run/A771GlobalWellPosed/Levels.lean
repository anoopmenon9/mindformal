import MindFormal.Run.A771GlobalWellPosed.Transfer
import MindFormal.Run.OwnRun
set_option linter.style.header false

/-!
02.12, G01: **the bridges of an admitted mind at every start bound, horizon, radius and clamp.**
From the instance, its admission, the completed ground, the causal world and the start, a start
kept where its size is at most `m` and set to the physical zero elsewhere (`truncStart`) is
bounded, so square integrable; with a horizon, a radius, a clamp and each row's loading bound over
the truncation (from C1's linear growth, `ampBound_spec`) it gives the installed experiment and its
bridge (`exper`). All bridges here are one bridge with another start, horizon, radius and clamp
(`withLevel`): the levels `runLevel H r` (horizon `H`, radius `r + 1`, clamp `r`) at which a run's
equation is read, and the bridges `bridgeAt m K` (start bound `m`, horizon `K`) whose truncation
levels the installed construction solves. A process continuous almost surely has a version
continuous on every path (`contVersion`), adapted on the completed ground.
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open MindFormal.StateMindData MindFormal.ItoFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J]

/-- 02.12: the physical zero state. -/
def zeroPhysical : PhysicalState N n T Λ :=
  ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

variable {G : EquationGround Ω J} (S : EquationStart G N n T Λ)

open Classical in
/-- 02.12: **the start kept where its size is at most `m`**, the physical zero elsewhere. -/
def truncStart (m : ℕ) : EquationStart G N n T Λ where
  state ω := if ‖(S.state ω).val‖ ≤ m then S.state ω else zeroPhysical
  measurable := by
    have hA : MeasurableSet[G.filtration 0] {ω | ‖(S.state ω).val‖ ≤ m} :=
      (continuous_norm.measurable.comp S.measurable) measurableSet_Iic
    have he : (fun ω ↦ ((if ‖(S.state ω).val‖ ≤ m then S.state ω else zeroPhysical :
        PhysicalState N n T Λ)).val) = fun ω ↦ if ω ∈ {ω | ‖(S.state ω).val‖ ≤ m} then
          (S.state ω).val else (0 : MindState (Fin N) n T Λ) := by
      funext ω
      by_cases h : ‖(S.state ω).val‖ ≤ m
      · simp only [h, ite_true, Set.mem_ofPred_eq]
      · simp only [h, ite_false, Set.mem_ofPred_eq]
        rfl
    rw [he]
    exact Measurable.ite hA S.measurable measurable_const

omit [Fintype J] in
theorem norm_truncStart_le (m : ℕ) (ω : Ω) : ‖((truncStart S m).state ω).val‖ ≤ m := by
  classical
  change ‖((if ‖(S.state ω).val‖ ≤ m then S.state ω else zeroPhysical :
    PhysicalState N n T Λ)).val‖ ≤ m
  split_ifs with h
  · exact h
  · change ‖(0 : MindState (Fin N) n T Λ)‖ ≤ m
    simp

omit [Fintype J] in
theorem truncStart_eq {m : ℕ} {ω : Ω} (h : ‖(S.state ω).val‖ ≤ m) :
    (truncStart S m).state ω = S.state ω := by
  classical
  change (if ‖(S.state ω).val‖ ≤ m then S.state ω else zeroPhysical) = S.state ω
  rw [ite_eq_left h]

omit [Fintype J] in
theorem truncStart_sq (m : ℕ) : MemLp (fun ω ↦ ((truncStart S m).state ω).val) 2 G.μ := by
  have := G.probability
  exact MemLp.of_bound ((truncStart S m).measurable.mono (G.filtration.le 0)
    le_rfl).aestronglyMeasurable m (Eventually.of_forall fun ω ↦ norm_truncStart_le S m ω)

variable {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)

/-- 02.12: each row's loading bound over a truncation of radius `R` and clamp `U`, from the
admission's linear growth (C1). -/
def ampBound (R U : ℝ≥0) (_c : CoordinateIndex (Fin N) n T Λ) : ℝ :=
  ((Fintype.card J : ℝ) + 1) * (A.amplitude_growth.choose * (2 + R + U) + 1)

theorem ampBound_pos (R U : ℝ≥0) (c : CoordinateIndex (Fin N) n T Λ) : 0 < ampBound A R U c := by
  have hK := A.amplitude_growth.choose_spec.1
  have h1 : 0 ≤ A.amplitude_growth.choose * (2 + (R : ℝ) + U) := mul_nonneg hK (by positivity)
  unfold ampBound
  exact mul_pos (by positivity) (by linarith)

theorem ampBound_spec (R U : ℝ≥0) (c : CoordinateIndex (Fin N) n T Λ) :
    ∀ z ∈ instanceArgumentDomain, ‖z.1‖ ≤ R → ‖z.2.1‖ ≤ U →
      ∑ k, (I.amplitude z c k) ^ 2 ≤ ampBound A R U c ^ 2 := by
  intro z hz hR hU
  obtain ⟨hK0, hK⟩ := A.amplitude_growth.choose_spec
  set K := A.amplitude_growth.choose
  have hq : ‖z.2.2‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    rcases hz.2.2 i with h | h
    · rw [h]; simp
    · rw [Set.mem_singleton_iff.mp h]; simp
  have hzn : ‖z‖ ≤ 1 + R + U := by
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_) <;> linarith [U.coe_nonneg, R.coe_nonneg]
  set M0 := K * (2 + (R : ℝ) + U)
  have hM0 : 0 ≤ M0 := mul_nonneg hK0 (by positivity)
  have hamp : ‖I.amplitude z‖ ≤ M0 :=
    (hK z hz).trans (mul_le_mul_of_nonneg_left (by linarith) hK0)
  have hk : ∀ k, (I.amplitude z c k) ^ 2 ≤ M0 ^ 2 := fun k ↦ by
    have h1 : |I.amplitude z c k| ≤ M0 := by
      rw [← Real.norm_eq_abs]
      exact ((norm_le_pi_norm (I.amplitude z c) k).trans
        (norm_le_pi_norm (I.amplitude z) c)).trans hamp
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hJ : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  calc ∑ k, (I.amplitude z c k) ^ 2 ≤ ∑ _k : J, M0 ^ 2 := Finset.sum_le_sum fun k _ ↦ hk k
    _ = (Fintype.card J : ℝ) * M0 ^ 2 := by simp
    _ ≤ ((Fintype.card J : ℝ) + 1) ^ 2 * (M0 + 1) ^ 2 :=
        mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (sq_nonneg _)
    _ = ampBound A R U c ^ 2 := by unfold ampBound; ring

variable (hG : CompletedEquationGround G) (W : ConstructedWorld I G)

/-- 02.12: **the experiment at a start bound, a horizon, a radius and a clamp.** -/
def exper (m : ℕ) (H R U : ℝ≥0) (hR : 0 < R) : StateExperiment Ω N n T Λ J where
  mind := I
  admission := A
  ground := G
  completed := hG
  world := W
  start := truncStart S m
  start_sq := truncStart_sq S m
  horizon := H
  radius := R
  radius_pos := hR
  inputBound := U
  allow _ _ := 1
  allow_pos _ _ _ := one_pos
  bound := ampBound A R U
  bound_pos := ampBound_pos A R U
  amp_bound := ampBound_spec A R U

/-- 02.12: the base bridge. -/
def baseBridge : StateMindData Ω N n T Λ J :=
  (exper S A hG W 0 1 1 0 one_pos).bridge

/-- 02.12: **the level at which a run's equation is read**: horizon `H`, radius `r + 1`, clamp
`r`. -/
def runLevel (H r : ℕ) : StateMindData Ω N n T Λ J :=
  withLevel (baseBridge S A hG W) (truncStart S 0).state (truncStart S 0).measurable
    (truncStart_sq S 0) H ((r : ℝ≥0) + 1) r (by positivity)

/-- 02.12: **the bridge at start bound `m` and horizon `K`**, radius one, clamp zero; its
truncation levels are solved by the installed construction. -/
def bridgeAt (m K : ℕ) : StateMindData Ω N n T Λ J :=
  withLevel (baseBridge S A hG W) (truncStart S m).state (truncStart S m).measurable
    (truncStart_sq S m) K 1 0 one_pos

theorem bridgeAt_ranges (m K : ℕ) : (bridgeAt S A hG W m K).ranges = floorRanges := rfl

theorem runLevel_ranges (H r : ℕ) : (runLevel S A hG W H r).ranges = floorRanges := rfl

end
end MindFormal.A771GlobalWellPosed
