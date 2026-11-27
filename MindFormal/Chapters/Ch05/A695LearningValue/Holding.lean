import MindFormal.Example.A695LearningValue.HelpfulOutcome
import MindFormal.Example.A695LearningValue.HarmfulNoiseOutcome
import MindTag

set_option linter.style.header false

namespace MindFormal.A695LearningValue.HoldingCertificates
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Both originally available items survive acquisition from zero, and the
closed reference region survives every subsequent writer with attention off.
The count being exceeded is the source's held-target comparison K₀. -/
def HelpfulReference : Prop :=
    (Helpful.initialCount = 1 ∧ Helpful.initialCount < 2 ∧
      (∀ i t, 0 ≤ t → 1/5 < Helpful.x 1 i t) ∧
      (∀ i j, Helpful.w 1 i j 0 = 0) ∧
      (∀ i j t, 0 < t → 0 < Helpful.w 1 i j t) ∧
      (∀ t i, 1/10 ≤ t → (Helpful.R 1).pulse t i = 0)) ∧
    (∀ t, 1/10 ≤ t → Helpful.Safe 1 t) ∧
    (∀ i j t, 1/10 ≤ t → 61/10 ≤ Helpful.w 1 i j t ∧ Helpful.w 1 i j t ≤ 10) ∧
    (∀ i t, 1/10 ≤ t → 1151/4900 ≤ Helpful.target 1 i t) ∧
    (∀ (H : ℝ≥0) m, (((Helpful.R 1).native H false).search m).event = none) ∧
    ∀ (H : ℝ≥0) m, (((Helpful.R 1).native H true).search m).event =
      if m < 10 ∧ (m : ℝ)/100 ≤ H then some ((m : ℝ)/100,Helpful.turn m) else none

theorem helpful_reference : HelpfulReference :=
  ⟨Helpful.reference_count_exceeds_initial 1,
    fun _ ht ↦ Helpful.safe_global 1 ht,
    fun i j _ ht ↦ Helpful.w_acquired 1 i j ht,
    fun i _ ht ↦ Helpful.target_after_stop 1 ht i,
    Helpful.native_action_record 1,Helpful.native_focus_record 1⟩

/-- A uniform small-pause family of complete learners, including both
original items and the shared associate in all nine writers and the pool.
Its evaluated cubic error verifies the harmful count direction. -/
def HarmfulReference : Prop :=
    (∀ ρ : Harmful.SmallPause, (ρ : ℝ) ≤ 1/100000 →
      Harmful.initialCount ρ = 2 ∧ 0 < Harmful.need ρ ∧
      (∀ t ∈ Icc 0 (3*(ρ : ℝ)), Harmful.need ρ < Harmful.x 1 ρ 0 t) ∧
      Harmful.x 1 ρ 1 (3*(ρ : ℝ)) < Harmful.need ρ ∧
      (∀ i j, Harmful.w 1 ρ i j 0 = 0) ∧
      (∀ i j t, 0 < t → t ≤ 3*(ρ : ℝ) → 0 < Harmful.w 1 ρ i j t) ∧
      |Harmful.x 1 ρ 1 (3*(ρ : ℝ))-
        (Harmful.trough ρ-Harmful.chi*(ρ : ℝ)^2)| ≤ 20*(ρ : ℝ)^3 ∧
      2*(ρ : ℝ) < Harmful.lossTime 1 ρ ∧ Harmful.lossTime 1 ρ < 3*(ρ : ℝ) ∧
      Harmful.x 1 ρ 1 (Harmful.lossTime 1 ρ) = Harmful.need ρ ∧
      (∀ t, 2*(ρ : ℝ) ≤ t → t ≤ 3*(ρ : ℝ) →
        (Harmful.x 1 ρ 1 t < Harmful.need ρ ↔ Harmful.lossTime 1 ρ < t)) ∧
      ∀ (H : ℝ≥0), (H : ℝ) ≤ 3*(ρ : ℝ) → ∀ m,
        (((Harmful.R 1 ρ).native H true).search m).event =
          if m < 3 ∧ (m : ℝ)*(ρ : ℝ) ≤ H then
            some ((m : ℝ)*(ρ : ℝ),Harmful.turn m) else none) ∧
    (13/20 : ℝ)*(5*Harmful.force 0 0-
      (Harmful.force 0 0+Harmful.force 0 1+Harmful.force 0 2))/25 = -13637/2000000 ∧
    (13/20 : ℝ)*(5*Harmful.force 0 1-
      (Harmful.force 0 0+Harmful.force 0 1+Harmful.force 0 2))/25 = -16237/2000000 ∧
    (13/20 : ℝ)*(5*Harmful.force 0 0-
      (Harmful.force 0 0+Harmful.force 0 1))/25 = 68315/10000000 ∧
    (13/20 : ℝ)*(5*Harmful.force 0 1-
      (Harmful.force 0 0+Harmful.force 0 1))/25 = 55315/10000000 ∧
    (13/20 : ℝ)*(5*Harmful.force 0 2-
      3*(Harmful.force 0 0+Harmful.force 0 1+Harmful.force 0 2))/25 = 14937/1000000

theorem harmful_reference : HarmfulReference := by
  refine ⟨?_,Harmful.load_coefficients⟩
  intro ρ hρ
  refine ⟨Harmful.initialCount_eq_two ρ,Harmful.need_positive ρ,?_,
    Harmful.second_endpoint_lost 1 ρ hρ,Harmful.initial_w 1 ρ,?_,
    Harmful.second_endpoint_error 1 ρ,(Harmful.lossTime_bounds 1 ρ hρ).1,
    (Harmful.lossTime_bounds 1 ρ hρ).2,Harmful.lossTime_equal 1 ρ hρ,?_,?_⟩
  · intro t ht
    exact (Harmful.need_lt_trough ρ).trans (Harmful.first_retained 1 ρ ht.1 ht.2)
  · intro i j t ht ht3
    exact (Harmful.all_acquired 1 ρ i j ht ht3).2
  · intro t ht ht3
    exact Harmful.last_interval_loss_iff 1 ρ hρ ht ht3
  · intro H hH m
    exact Harmful.native_focus_record 1 ρ H hH m

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every specified finite horizon and positive failure allowance has an
explicit positive constant-noise range. The reference invariant is not
identified with an infinite-horizon noisy event. -/
def HelpfulFinite (G : EquationGround Ω Helpful.Sources)
    (hG : CompletedEquationGround G) : Prop :=
  ∀ (H : ℝ≥0) (ζ : ℝ), 0 < ζ → ∃ a : ℝ, 0 < a ∧
    ∀ (eps : ℝ) (heps : 0 < eps), eps ≤ a →
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc 0 (H:ℝ), ∀ i,
          1/5 < mindActivity ((Helpful.actual eps heps G hG ω).state t) i) ∧
        (∀ t ∈ Icc (1/10) (H:ℝ), ∀ i j,
          6 < mindRelation ((Helpful.actual eps heps G hG ω).state t) i j) ∧
        (∀ t ∈ Icc (1/10) (H:ℝ), ∀ i, (Helpful.actual eps heps G hG ω).pulse t i=0) ∧
        (∀ m, (((Helpful.actual eps heps G hG ω).native H false).search m).event=none) ∧
        ∀ m, (((Helpful.actual eps heps G hG ω).native H true).search m).event =
          if m<10 ∧ (m:ℝ)/100 ≤ H then some ((m:ℝ)/100,Helpful.turn m) else none

theorem helpful_finite (G : EquationGround Ω Helpful.Sources)
    (hG : CompletedEquationGround G) : HelpfulFinite G hG := by
  intro H ζ hζ
  refine ⟨Helpful.smallAmplitude H ζ,Helpful.smallAmplitude_pos H ζ,?_⟩
  intro eps heps hsmall
  exact Helpful.finite_retention eps heps H hζ G hG hsmall

/-- The fixed small pause is chosen before noise. All three contents stay
aware, all nine relations start at zero and become positive, and the native
three-visit record has exactly one original memory item retained. -/
def HarmfulFinite (G : EquationGround Ω Harmful.Sources)
    (hG : CompletedEquationGround G) : Prop :=
  ∀ (ζ : ℝ), 0 < ζ → ∃ a : ℝ, 0 < a ∧
    ∀ (eps : ℝ) (heps : 0 < eps), eps ≤ a →
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        Harmful.retainedCount (Harmful.actual eps heps G hG ω) = 1 ∧
        (∀ t ∈ Icc 0 (Harmful.horizon : ℝ),
          Harmful.need Harmful.fixedPause < mindActivity ((Harmful.actual eps heps G hG ω).state
            t) 0) ∧
        mindActivity ((Harmful.actual eps heps G hG ω).state Harmful.horizon) 1 < Harmful.need
          Harmful.fixedPause ∧
        (∀ t ∈ Icc 0 (Harmful.horizon : ℝ),∀ i,
          1/40 < mindActivity ((Harmful.actual eps heps G hG ω).state t) i) ∧
        (∀ i j,mindRelation ((Harmful.actual eps heps G hG ω).state 0) i j = 0) ∧
        (∀ i j,0 < mindRelation
          ((Harmful.actual eps heps G hG ω).state (Harmful.fixedPause : ℝ)) i j) ∧
        (∀ m,(((Harmful.actual eps heps G hG ω).native Harmful.horizon false).search m).event =
          none) ∧
        ∀ m,(((Harmful.actual eps heps G hG ω).native Harmful.horizon true).search m).event =
          if m < 3 then some ((m : ℝ)*(Harmful.fixedPause : ℝ),Harmful.turn m) else none

theorem harmful_finite (G : EquationGround Ω Harmful.Sources)
    (hG : CompletedEquationGround G) : HarmfulFinite G hG := by
  intro ζ hζ
  refine ⟨Harmful.smallAmplitude Harmful.horizon ζ,
    Harmful.smallAmplitude_pos Harmful.horizon ζ,?_⟩
  intro eps heps hsmall
  exact Harmful.finite_loss eps heps hζ G hG hsmall

/-- Source-specific zero-link constructions with full continued I--III/D4,
original positive independent loadings, complete pools and native clocks.
The only supplied data are the two completed original Brownian grounds. -/
@[clause "05.26" 1]
theorem result_05_26_1_L698
    (G₂ : EquationGround Ω Helpful.Sources) (hG₂ : CompletedEquationGround G₂)
    (G₃ : EquationGround Ω Harmful.Sources) (hG₃ : CompletedEquationGround G₃) :
    HelpfulReference ∧ HarmfulReference ∧ HelpfulFinite G₂ hG₂ ∧ HarmfulFinite G₃ hG₃ :=
  ⟨helpful_reference,harmful_reference,helpful_finite G₂ hG₂,harmful_finite G₃ hG₃⟩

/-- The helpful pair exceeds K₀=1 without losing either available item;
the harmful pair starts with K₀=2 but retains one. The reference invariant,
acquisition from zero, finite noisy events and all native visits are proved. -/
@[clause "05.26" 6]
theorem result_05_26_6_L698
    (G₂ : EquationGround Ω Helpful.Sources) (hG₂ : CompletedEquationGround G₂)
    (G₃ : EquationGround Ω Harmful.Sources) (hG₃ : CompletedEquationGround G₃) :
    HelpfulReference ∧ HarmfulReference ∧ HelpfulFinite G₂ hG₂ ∧ HarmfulFinite G₃ hG₃ :=
  result_05_26_1_L698 G₂ hG₂ G₃ hG₃

end
end MindFormal.A695LearningValue.HoldingCertificates
