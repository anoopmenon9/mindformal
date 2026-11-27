/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.PageRun
import MindFormal.Run.A1052FamilyWitness.Ground
import MindFormal.Run.ConstantAdapter

set_option linter.style.header false

namespace MindFormal.A1608PoolSharpness
noncomputable section

open Set MeasureTheory

/-- The PageFamily coefficients with the prescribed floor and threshold. Both
value elements receive primary delivery, and both native clocks are enabled. -/
def page (N : ℕ) (σ g : ℝ) (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1) :
    PageFamily.Parameters N where
  activity := ⟨1, σ, g, by norm_num, hσ, hg, hg1⟩
  a := 1
  m := 1
  s := 1
  rate := 1
  β := 1 / 2
  awareness := 1
  attention := 1
  action := 1
  pause := fun _ ↦ 1
  outputs := fun _ ↦ true
  saturated := true
  κ := PageDelivery.roleDelivery
  a_pos := by norm_num
  m_pos := by norm_num
  s_pos := by norm_num
  rate_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := by norm_num
  attention_nonneg := by norm_num
  action_nonneg := by norm_num
  pause_pos := fun _ ↦ by norm_num
  κ_nonnegative := PageDelivery.roleDelivery_nonnegative

/-- The sharpness construction uses the exact linear sensory and focus drive.
ReLU, the residue, the native reads and all original loadings come from the page. -/
def mind {N : ℕ} (P : PageFamily.Parameters N) :
    EquationInstance N 2 Unit Unit (PageFamily.Coord N) :=
  { PageFamily.mind P with drive := fun u q _ ↦ u + P.a * q }

private theorem focus_bounds {q : ℝ} (hq : q ∈ ({0, 1} : Set ℝ)) :
    0 ≤ q ∧ q ≤ 1 := by
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · norm_num
  · rw [Set.mem_singleton_iff.mp hq]
    norm_num

private theorem regular {N : ℕ} (P : PageFamily.Parameters N) :
    PresenceIndependentRegularity (mind P).drift := by
  let base := PageFamily.regular P
  refine { base with drive := ?_, drive_growth := ?_ }
  · intro q _
    exact lipschitzOnBalls_of_locallyLipschitz
      (LipschitzWith.prod_fst.locallyLipschitz.add (LocallyLipschitz.const (P.a * q))) _
  · refine ⟨1 + P.a, by linarith [P.a_pos], fun u hu q hq v ↦ ?_⟩
    obtain ⟨hq0, hq1⟩ := focus_bounds hq
    change |u + P.a * q| ≤ (1 + P.a) * (1 + u + ‖v‖)
    rw [abs_of_nonneg (add_nonneg hu (mul_nonneg P.a_pos.le hq0))]
    have hfocus := mul_le_of_le_one_right P.a_pos.le hq1
    nlinarith [norm_nonneg v, mul_nonneg P.a_pos.le hu, mul_nonneg P.a_pos.le (norm_nonneg v)]

/-- The inherited admission fields still hold. The exact linear drive meets the
bounded-set regularity and growth conditions on nonnegative input and binary focus,
and its value-coordinate bounds and weak monotonicity follow from constancy in value. -/
theorem admission {N : ℕ} (P : PageFamily.Parameters N) : InstanceAdmission (mind P) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × PageFamily.Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × PageFamily.Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  let base := PageFamily.admission P
  refine { base with
    regular := regular P
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz
      (hu.add (localLipschitz_real_mul (LocallyLipschitz.const P.a) hq)) _
    drive_nonnegative := fun _ hu _ hq _ ↦
      add_nonneg hu (mul_nonneg P.a_pos.le (focus_bounds hq).1)
    drive_input_monotone := fun _ _ _ _ _ _ _ h ↦ add_le_add h le_rfl
    drive_attended := fun u _ _ ↦ by
      change u + P.a * 0 < u + P.a * 1
      simpa using add_lt_add_left P.a_pos u
    drive_magnitude_monotone := fun _ _ _ _ _ _ _ ↦ le_rfl
    drive_magnitude_bounded := fun u _ q _ _ _ _ ↦ ⟨|u + P.a * q|, fun _ ↦ le_rfl⟩
    drive_zero := fun _ ↦ by simp [mind] }

def constantNoise {N : ℕ} (P : PageFamily.Parameters N) : ConstantInstanceNoise (mind P) :=
  ⟨PageFamily.matrix P.s, fun _ ↦ rfl⟩

abbrev Sample (N : ℕ) :=
  A1052FamilyWitness.Prepared.Samples (I := PageFamily.Coord N) (Measure.dirac ())

/-- Deterministic preparation with one independent Brownian source per
PageFamily coordinate, on the completed finite product ground. -/
def ground (N : ℕ) : EquationGround (Sample N) (PageFamily.Coord N) :=
  A1052FamilyWitness.Prepared.equationGround (Measure.dirac ())

theorem ground_complete (N : ℕ) : CompletedEquationGround (ground N) :=
  A1052FamilyWitness.Prepared.completed (Measure.dirac ())

/-- A single nonnegative menu item is read by the same strict-past causal
world for the new drive. The sensed set and source ground are unchanged. -/
def constantWorld {N : ℕ} (P : PageFamily.Parameters N) (u : Fin N → ℝ) (hu : 0 ≤ u) :
    ConstructedWorld (mind P) (ground N) :=
  let W := PageFamily.world (K := 1) P (ground N) (fun _ ↦ u) (fun _ ↦ hu)
    (fun _ _ ↦ 0) measurable_const
  ⟨W.world, W.causal, W.nonnegative, W.off_sensed⟩

def zeroStart (N : ℕ) : EquationStart (ground N) N 2 Unit Unit :=
  ⟨fun _ ↦ PageFamily.zeroState, measurable_const⟩

end
end MindFormal.A1608PoolSharpness
