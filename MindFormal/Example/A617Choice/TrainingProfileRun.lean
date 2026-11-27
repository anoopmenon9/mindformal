import MindFormal.Example.A617Choice.TrainingProfilePlan
import MindFormal.Example.A617Choice.TrainingAcquisitionEvent

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily.ProfilePlan
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {J : Type*} {d : ℕ} [NeZero d] {z b : J → Fin d → ℝ} {δ p : ℝ}
    (A : ProfilePlan z b δ p)

def generator : Generator (Fin d) := Training.resetGenerator A.recipe.q A.recipe.q_pos.le
def clockRate : ℝ≥0 := A.recipe.q.toNNReal

theorem clockRate_pos : 0 < (A.clockRate : ℝ) := by
  simpa only [clockRate, Real.coe_toNNReal _ A.recipe.q_pos.le] using A.recipe.q_pos

theorem clock_cap (i : Fin d) : -(A.clockRate : ℝ) ≤ A.generator.Q i i := by
  simp only [clockRate, Real.coe_toNNReal _ A.recipe.q_pos.le, generator,
    Training.resetGenerator, ite_true, Fintype.card_fin]
  have hh : 0 ≤ A.recipe.q * (1 / (d : ℝ)) := by
    have hq := A.recipe.q_pos
    positivity
  nlinarith

def clockLaw : Measure (Fin d → Fin d) :=
  A.generator.markLaw A.clockRate A.clockRate_pos A.clock_cap

instance clockLaw_probability : IsProbabilityMeasure A.clockLaw :=
  Generator.markLaw_probability _ _ _ _

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (PageFamily.Coord (d + 3))) (hB : CompletedEquationGround B)
    (H : ℝ≥0)
    (clock : ClockSource B A.clockRate A.clockLaw)

/-- Every support/requirement pair is acquired on the actual continuing
zero-start experiment. The only random-source input is the original
Brownian ground and its primitive reset clock. No acquired history, bank
enclosure, winning event or noise mean is assumed. -/
theorem acquisition (hTH : A.horizon ≤ H) (j : J)
    (K : ℕ) (hTK : (A.horizon : ℝ) < K) (Lb : ℝ) (initial : Fin d)
    (blank query : Fin (d + 3) → ℝ) (hb : 0 ≤ blank) (hq : 0 ≤ query)
    (Umax : ℝ) (hUmax : 0 ≤ Umax)
    (hbt : ∀ a, ‖trainInput A.parameters (A.certificate j).U (A.recipe.reward j) a‖ ≤ Umax)
    (hbb : ‖blank‖ ≤ Umax) (hbq : ‖query‖ ≤ Umax) :
    let P := A.parameters
    let C := A.certificate j
    let W := world B A.clockRate A.clockLaw clock P K A.horizon Lb
      (show 0 < (A.horizon : ℝ) from A.horizon_pos) hTK initial
      (trainInput P C.U (A.recipe.reward j)) blank query
      (train_nonnegative P C.U_pos.le _ (fun k i ↦ (C.reward_bounds k i).1))
      hb hq Umax hUmax hbt hbb hbq C.εA_pos
    let E := experiment B P hB H W
    (∀ ω, (E.supportHistory ω).state 0 = 0) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - p ≤ B.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧ ∀ i : Fin d,
        |drive P.ε₀ P.L P.εF 1 0
          (mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3)) - z j i| < δ ∧
        |1 - P.γ * mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 0 () +
          P.γ * mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 1 () - b j i| <
            δ := by
  intro P C W E
  obtain ⟨good, hm, hμ, hgood⟩ := acquisition_event P B hB H
    A.generator (Training.reset_irreducible A.recipe.q_pos) (fun _ ↦ 1 / (d : ℝ))
    (by simpa only [generator, Fintype.card_fin] using
      Training.reset_stationary A.recipe.q A.recipe.q_pos.le (I := Fin d))
    (by simpa only [Fintype.card_fin] using Training.reset_occupancy_sum (I := Fin d))
    A.clockRate A.clockRate_pos A.clock_cap clock A.horizon A.horizon_pos hTH K hTK
    (A.recipe.reward j) C Lb initial blank query hb hq Umax hUmax hbt hbb hbq
  refine ⟨fun ω ↦ own_start B P hB H W ω, good, hm, ?_, ?_⟩
  · exact (show 1 - p ≤ 1 - C.price A.clockRate by
      have hh := A.failure j
      change C.price A.clockRate < p at hh
      linarith).trans hμ
  · intro ω hω
    obtain ⟨hg, _, _, _, _, he⟩ := hgood ω hω
    refine ⟨hg, fun i ↦ ?_⟩
    have ht : (A.horizon : ℝ) ∈ Icc (0 : ℝ) (A.horizon : ℝ) := ⟨A.horizon.coe_nonneg, le_rfl⟩
    have href (k : Fin 2) : (block P C.U).reference (A.recipe.reward j) A.generator
        (fun _ ↦ 1 / (d : ℝ)) P.base.activity.ν (1 - P.base.activity.g) A.horizon
        (.inr (i.castAdd 3, k)) = A.recipe.target j k i := A.terminal_value j i k
    have hpv := he A.horizon ht (.inr (i.castAdd 3, 0))
    have hmv := he A.horizon ht (.inr (i.castAdd 3, 1))
    rw [href 0] at hpv
    rw [href 1] at hmv
    change |mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 0 () -
      A.recipe.target j 0 i| ≤ C.error at hpv
    change |mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 1 () -
      A.recipe.target j 1 i| ≤ C.error at hmv
    have hr : 0 ≤ (block P C.U).reference (A.recipe.reward j) A.generator
        (fun _ ↦ 1 / (d : ℝ)) P.base.activity.ν (1 - P.base.activity.g) A.horizon
        (.inr (i.castAdd 3, 0)) ∧
        (block P C.U).reference (A.recipe.reward j) A.generator
        (fun _ ↦ 1 / (d : ℝ)) P.base.activity.ν (1 - P.base.activity.g) A.horizon
        (.inr (i.castAdd 3, 0)) ≤ P.L := C.affine_branch A.horizon ht (i.castAdd 3)
    rw [href 0] at hr
    have hc := (clip_distance_to_affine hr.1 hr.2).trans hpv
    have he0 : 0 ≤ C.error := (abs_nonneg _).trans hpv
    have hγ := A.recipe.γ_pos
    have hacc := (lt_div_iff₀ (by positivity : 0 < 1 + 2 * A.recipe.γ)).mp (A.accuracy j)
    have heδ : C.error < δ := by change C.error * (1 + 2 * A.recipe.γ) < δ at hacc; nlinarith
    constructor
    · calc
        _ = |min |mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 0 ()| P.L -
            A.recipe.target j 0 i| := by
          rw [ ← A.recipe.support j i]
          congr 1
          change drive A.recipe.ε P.L P.εF 1 0 _ - _ = _
          unfold drive
          ring
        _ ≤ C.error := hc
        _ < δ := heδ
    · have hid : 1 - P.γ * mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 0 () +
          P.γ * mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 1 () - b j i =
          -A.recipe.γ * (mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 0 () -
            A.recipe.target j 0 i) +
          A.recipe.γ * (mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 1 () -
            A.recipe.target j 1 i) := by
        rw [ ← A.recipe.requirement j i]
        change 1 - A.recipe.γ * _ + A.recipe.γ * _ - _ = _
        ring
      rw [hid]
      apply (abs_add_le _ _).trans_lt
      simp only [abs_mul, abs_neg, abs_of_pos hγ]
      have hp' := mul_le_mul_of_nonneg_left hpv hγ.le
      have hm' := mul_le_mul_of_nonneg_left hmv hγ.le
      change C.error * (1 + 2 * A.recipe.γ) < δ at hacc
      nlinarith

end
end MindFormal.A617Choice.TrainingFamily.ProfilePlan
