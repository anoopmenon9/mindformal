import MindFormal.Chapters.Ch12.NativeExpectationRepair.Stationary
import MindFormal.Chapters.Ch12.ConditionalNewsChain.Balances
import MindFormal.Tools.StationaryWriterRows.Regression
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.NativeExpectationRepair
noncomputable section
open MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal BigOperators
open GroupsWorld

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Evaluated on the given physical history, with no existence assertion. -/
def ReferenceAt (a : A) (ω : Ω) (t : ℝ≥0) : Prop :=
  let M := member E a
  let s := state E a ω t
  let u := input E a ω t
  let q := mode E a ω t
  ConditionalNewsChain.balanceConditions M u q s ∧
  (∀ i, 0 < mindActivity s i → ∀ j,
    mindRelation s i j = M.presence (mindTrace s j) *
      ((1-M.β)*M.drive (u i) (q i) (mindValue s i)+M.β*mindActivity s i) /
      (M.β*mindActivity s i+(1-M.β)*(∑ k, M.presence (mindTrace s k)*mindActivity s k))) ∧
  (∀ i, mindActivity s i=0 → ∀ j,
    M.presence (mindTrace s j)*(M.drive (u i) (q i) (mindValue s i)-
      ∑ k, mindActivity s k*mindRelation s i k)=0) ∧
  (∀ i b a, M.presence (mindTrace s i)*M.η b*
    M.response (fun b' ↦ M.drift.reward u b'-
      ∑ j, M.presence (mindTrace s j)/M.τ a*mindValue s j b' a) b=0)

theorem actual_reference : ∀ᵐ ω ∂μ, ∀ a t,
    assembledDrift (member E a).drift (input E a ω t) (mode E a ω t)
      (state E a ω t)=0 → ReferenceAt E a ω t := by
  filter_upwards [E.observed.physical] with ω hphys
  intro a t hz
  let M := member E a
  let s := state E a ω t
  let u := input E a ω t
  let q := mode E a ω t
  have hb := (ConditionalNewsChain.complete_balance_iff M u q s
    ((E.admitted a).gain_positive _ (fun _ _ ↦ abs_nonneg _))
    (E.admitted a).rate_positive (E.admitted a).learning_positive).mp hz
  have hC : ∀ j, 0 ≤ M.presence (mindTrace s j) := fun j ↦
    (E.admitted a).presence_nonnegative _ ((hphys a t).2 j)
  refine ⟨hb, ?_, ?_, ?_⟩
  · exact (ConditionalNewsChain.learning_conditions M).positive_row u q s
      (E.admitted a).binding_positive (E.admitted a).binding_lt_one hC
      (hphys a t).1 hb.2.2.1
  · exact (ConditionalNewsChain.learning_conditions M).inactive_row u q s
      (E.admitted a).binding_lt_one hb.2.2.1
  · intro i b a'
    have hrate (j) : assembledPresenceRate M.drift s j=0 := by
      simp [assembledPresenceRate,hb.2.1]
    have hres : assembledResidual M.drift u s a' = fun b' ↦ M.drift.reward u b'-
        ∑ j, M.presence (mindTrace s j)/M.τ a'*mindValue s j b' a' := by
      funext b'
      simp [assembledResidual,hrate,sub_eq_add_neg]
      rfl
    rw [← hres]
    calc
      _ = M.η b*(M.presence (mindTrace s i)*
          M.response (assembledResidual M.drift u s a') b) := by ring
      _ = 0 := mul_eq_zero_of_right _ (hb.2.2.2 i b a')

structure ReferenceClaims : Prop where
  reference : ∀ᵐ ω ∂μ, ∀ a t,
    assembledDrift (member E a).drift (input E a ω t) (mode E a ω t)
      (state E a ω t)=0 → ReferenceAt E a ω t
  activity : ∀ a t i, DriftRegime E a t (.inr (.inl i)) →
    Integrable (fun ω ↦ target E a ω 0 i) μ →
    (member E a).activity.ν*((∫ ω, target E a ω 0 i ∂μ)-
      (∫ ω, mindActivity (state E a ω 0) i ∂μ))+
      (∫ ω, E.observed.push a t ω (.inr (.inl i)) ∂μ)/t=0
  flux : ∀ cue₀ cue₁ x₀ x₁ : ℝ,
    cue₁*x₁-cue₀*x₀=cue₀*(x₁-x₀)+(cue₁-cue₀)*x₁
  regression : ∀ a (R : StationaryWriterRows.RowData Ω (Fin (N a))) i
    (outcome : Ω → Bool) (U X : ℝ), 0 < X →
    (∀ ω, 0 < R.M ω) → (∀ ω j, R.C ω j=R.x ω j) →
    (∀ ω, R.x ω i=X*(if outcome ω then 1 else 0)) →
    (∀ ω, R.e ω=U*(if outcome ω then 1 else 0)) → (R.G μ).PosDef →
    let w : Fin (N a) → ℝ := Pi.single i (U/X)
    (∀ ω, R.e ω-∑ j, R.x ω j*w j=0) ∧ (R.G μ).mulVecLin w=R.f μ ∧
      (∀ v, (R.G μ).mulVecLin v=R.f μ ↔ v=w)
  fourCombinations : ∀ (cue outcome : Ω → Bool),
    (∀ z : Bool × Bool, 0 < μ {ω | (cue ω,outcome ω)=z}) →
    ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → ∀ v : Fin 3 → ℝ,
      (∀ᵐ ω ∂μ, a*v 0+(if cue ω then b else 0)*v 1+
        (if outcome ω then c else 0)*v 2=0) ↔ v=0
  weightedGram : ∀ p gain : Bool × Bool → ℝ,
    (∀ z, 0 < p z) → (∀ z, 0 < gain z) → ∀ a b c : ℝ,
    a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ((StationaryWriterRows.cueDesign a b c)ᴴ*
      Matrix.diagonal (fun z ↦ p z*gain z)*StationaryWriterRows.cueDesign a b c).PosDef

theorem complete_reference : ReferenceClaims E where
  reference := actual_reference E
  activity := activity_balance E
  flux := by intros; ring
  regression := fun _ ↦ StationaryWriterRows.indicator_regression μ
  fourCombinations := StationaryWriterRows.four_combinations_full_rank μ
  weightedGram := StationaryWriterRows.four_atom_gram

end
end MindFormal.NativeExpectationRepair
