import MindFormal.Run.A617Choice.Carrier
import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Comparisons
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld DescriptionWeights
open scoped NNReal BigOperators

def completeField {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ]
    (I : EquationInstance N n V Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n V Λ) : Field (Fin N) I.activity.σ where
  z := assembledInputs I.drift u q s
  nonneg _ := I.transform.nonneg _

def ResidualConclusion {C : Type*} [Fintype C] {σ : ℝ}
    (F₀ F : Field C σ) (i : C) (χ g p : ℝ) : Prop :=
  F.total - F₀.total = ∑ j, (F.z j - F₀.z j) ∧
  F.weight χ g i =
    max (χ * p + ((F.z i - F₀.z i) - (g + χ * p) * (F.total - F₀.total)) / F.total) 0 / χ ∧
  (0 < p →
    (p < F.weight χ g i ↔ (g + χ * p) * (F.total - F₀.total) < F.z i - F₀.z i) ∧
    (F.weight χ g i < p ↔ F.z i - F₀.z i < (g + χ * p) * (F.total - F₀.total))) ∧
  (p = 0 →
    (0 < F.weight χ g i ↔ g * (F.total - F₀.total) < F.z i - F₀.z i) ∧
    (F.weight χ g i = 0 ↔ F.z i - F₀.z i ≤ g * (F.total - F₀.total)))

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- 16.22.1, full DW2.1 for two complete calibrated fields of the actual
instance, including every transformed support and the same positive floor.
The exact rectified residual includes the p=0 cutoff branch. RetainedRead
pays the complete finite activity bill, actual entering traces, canonical
D4 memory, containing-box presence bound, diagonal calibration and local
carrier error. Its event is derived from F1 and the original equations.
Only a target gap exceeding their sum is transferred to the actual read.
No target/likelihood identity, presence calibration, successful sample or
choice is inferred from a printed probability. -/
@[clause "16.22" 1]
theorem result_16_22_1_L621 (T : A595Finite.Template E a H)
    (D : RetainedRead T.comparison)
    (u₀ q₀ u q : Fin (N a) → ℝ)
    (s₀ s : MindState (Fin (N a)) (n a) (V a) (Λ a)) (p : ℝ)
    (benchmark :
      (completeField (E.observed.member a) u₀ q₀ s₀).z D.content =
        (completeField (E.observed.member a) u₀ q₀ s₀).total *
          ((E.observed.member a).activity.g + D.χ * p))
    (level : D.level = normalizedTarget (E.observed.member a).activity.σ
      (E.observed.member a).activity.g
        (assembledInputs (E.observed.member a).drift u q s) D.content) :
    let F₀ := completeField (E.observed.member a) u₀ q₀ s₀
    let F := completeField (E.observed.member a) u q s
    ResidualConclusion F₀ F D.content D.χ (E.observed.member a).activity.g p ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧
        |D.carrier (E.observed.path a D.time ω) - F.weight D.χ
          (E.observed.member a).activity.g D.content| ≤ D.allowance ∧
        (D.allowance < F.weight D.χ (E.observed.member a).activity.g D.content - p →
          p < D.carrier (E.observed.path a D.time ω)) ∧
        (D.allowance < p - F.weight D.χ (E.observed.member a).activity.g D.content →
          D.carrier (E.observed.path a D.time ω) < p) := by
  intro F₀ F
  refine ⟨complete_residual F₀ F D.content (E.observed.member a).activity.σ_pos
    D.χ_pos benchmark, ?_⟩
  obtain ⟨good, hm, hp, hc⟩ := RetainedRead.event T D
  refine ⟨good, hm, hp, ?_⟩
  intro ω hω
  have he : D.level / D.χ = F.weight D.χ (E.observed.member a).activity.g D.content := by
    rw [level]
    rfl
  have hh := (hc ω hω).2
  rw [he] at hh
  exact ⟨(hc ω hω).1, hh, (DescriptionWeightsAlgebra.read_margin hh).1,
    (DescriptionWeightsAlgebra.read_margin hh).2⟩

def CertaintyConclusion {C : Type*} [Fintype C] {σ : ℝ}
    (U S : Field C σ) (i : C) (χ g : ℝ) : Prop :=
  (0 ≤ U.z i / U.total - g → 0 ≤ S.z i / S.total - g →
    S.weight χ g i - U.weight χ g i =
      (U.total * (S.z i - U.z i) - U.z i * (S.total - U.total)) / (χ * U.total * S.total) ∧
    (S.weight χ g i < U.weight χ g i ↔
      U.total * (S.z i - U.z i) < U.z i * (S.total - U.total))) ∧
  (∀ K : ℝ, 0 < K → U.total = S.total + K → S.z i = U.z i →
    U.weight χ g i ≤ S.weight χ g i ∧
    (U.weight χ g i < S.weight χ g i ↔ g < S.z i / S.total) ∧
    (S.z i / S.total ≤ g → U.weight χ g i = 0 ∧ S.weight χ g i = 0) ∧
    (0 < S.z i → 0 ≤ S.z i / S.total - g → 0 ≤ U.z i / U.total - g →
      S.weight χ g i - U.weight χ g i = S.z i * K / (χ * S.total * (S.total + K)) ∧
      0 < S.weight χ g i - U.weight χ g i))

/-- 16.23.1, DW3.1--2 with actual retained/read transport. The two
complete fields are separate descriptions or episodes, with their full
own support and competing load retained. Removing load at fixed own
support is nondecreasing even with clipping; strictness requires the
cutoff condition. Both retained reads share one complete native F1 event;
their initial memory, learning, activity, calibration and local-read
errors are paid independently. A strict target gap survives only above
the summed allowances. No sure-word bonus or automatic later joint act
is asserted, and no simultaneous pair is assigned two denominators. -/
@[clause "16.23" 1]
theorem result_16_23_1_L621 (T : A595Finite.Template E a H)
    (D₀ D₁ : RetainedRead T.comparison) (χ : ℝ)
    (hχ₀ : D₀.χ = χ) (hχ₁ : D₁.χ = χ)
    (u₀ q₀ u₁ q₁ : Fin (N a) → ℝ)
    (s₀ s₁ : MindState (Fin (N a)) (n a) (V a) (Λ a))
    (same : D₁.content = D₀.content)
    (level₀ : D₀.level = normalizedTarget (E.observed.member a).activity.σ
      (E.observed.member a).activity.g
        (assembledInputs (E.observed.member a).drift u₀ q₀ s₀) D₀.content)
    (level₁ : D₁.level = normalizedTarget (E.observed.member a).activity.σ
      (E.observed.member a).activity.g
        (assembledInputs (E.observed.member a).drift u₁ q₁ s₁) D₁.content) :
    let U := completeField (E.observed.member a) u₀ q₀ s₀
    let S := completeField (E.observed.member a) u₁ q₁ s₁
    CertaintyConclusion U S D₀.content χ (E.observed.member a).activity.g ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧
        (D₀.allowance + D₁.allowance <
          S.weight χ (E.observed.member a).activity.g D₀.content -
            U.weight χ (E.observed.member a).activity.g D₀.content →
          D₀.carrier (E.observed.path a D₀.time ω) < D₁.carrier (E.observed.path a D₁.time ω)) ∧
        (D₀.allowance + D₁.allowance <
          U.weight χ (E.observed.member a).activity.g D₀.content -
            S.weight χ (E.observed.member a).activity.g D₀.content →
          D₁.carrier (E.observed.path a D₁.time ω) < D₀.carrier (E.observed.path a D₀.time ω)) := by
  intro U S
  have hχ : 0 < χ := hχ₀ ▸ D₀.χ_pos
  refine ⟨full_comparison U S D₀.content (E.observed.member a).activity.σ_pos hχ
    (E.observed.member a).activity.g_pos.le, ?_⟩
  obtain ⟨good, hm, hp, hc⟩ := T.event
  obtain ⟨refined, hr, hsub, hmass, hh⟩ := event_with_ae hm
    (D₀.retained.and D₁.retained)
  refine ⟨refined, hr, ?_, ?_⟩
  · simpa only [measureReal_def, hmass] using hp
  · intro ω hω
    have hh₀ := (hh ω hω).1 (hc ω (hsub hω))
    have hh₁ := (hh ω hω).2 (hc ω (hsub hω))
    have he₀ : D₀.level / D₀.χ = U.weight χ (E.observed.member a).activity.g D₀.content := by
      rw [level₀, hχ₀]
      rfl
    have he₁ : D₁.level / D₁.χ = S.weight χ (E.observed.member a).activity.g D₀.content := by
      rw [level₁, hχ₁, same]
      rfl
    rw [he₀] at hh₀
    rw [he₁] at hh₁
    have ha₀ := abs_le.mp hh₀
    have ha₁ := abs_le.mp hh₁
    exact ⟨hc ω (hsub hω), fun h ↦ by linarith, fun h ↦ by linarith⟩

end
end MindFormal.A617Choice
