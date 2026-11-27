import MindFormal.Run.A617Choice.Rows
import MindFormal.Chapters.Ch13.A617Choice.Finite
import MindFormal.Chapters.Ch13.ChoiceCurvature.Response
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal BigOperators

/-- Exact calibrated raw rows and their target order for every admitted
increasing transform, including the nonlinear branch. -/
def RelationOrdering : Prop :=
  ∀ {C V Λ : Type} {n : ℕ} [Fintype C] [Fintype Λ]
    (d : MindDriftData C n V Λ) (u q : C → ℝ) (s : MindState C n V Λ)
    (i j : C) (ci cj : Finset C) (χ γ I₀ : ℝ) (wi vi wj vj : C → ℝ),
    RowCalibration d u q s i ci χ γ I₀ wi vi →
    RowCalibration d u q s j cj χ γ I₀ wj vj →
    (rawInput (fun k ↦ d.drive (u k) (q k) (mindValue s k))
      (fun k ↦ d.residue (mindTrace s k)) (mindRelation s) (mindActivity s) i =
        I₀ + γ * ∑ k ∈ ci, wi k * vi k) ∧
    (0 < γ →
      0 ≤ assembledInputs d u q s i / pool d.activity.σ (assembledInputs d u q s) -
        d.activity.g →
      0 ≤ assembledInputs d u q s j / pool d.activity.σ (assembledInputs d u q s) -
        d.activity.g →
      (∑ k ∈ cj, wj k * vj k) < ∑ k ∈ ci, wi k * vi k →
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) j <
        normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i)

theorem relation_ordering : RelationOrdering := by
  intro C V Λ n _ _ d u q s i j ci cj χ γ I₀ wi vi wj vj Di Dj
  exact ⟨Di.raw, Di.target_order Dj⟩

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

def LocalValueRoute (T : A595Finite.Template E a H) : Prop :=
  ∀ (D : HeldRead T.comparison) (slot : ℕ) (w : Fin (N a))
    (S : Fin (N a) → ℝ) (bar ell₀ γ : ℝ),
    0 < γ →
    (∀ i, D.offered i = true → D.need i = bar - ell₀ - γ * S i) →
    (∀ i, D.offered i = true → D.target i = D.target w) →
    (∀ ω ∈ T.parameters.stream,
      E.observed.nativeRelease H ω a D.clock slot = 0) →
    D.offered w = true → D.need w + D.error < held D.ν (D.target w) H →
    (∀ j, j ≠ w → D.offered j = true → 2 * D.error < γ * (S w - S j)) →
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧ ∃ t ∈ Icc 0 (H : ℝ),
        (E.observed.records H ω a D.clock).val.val slot = (t, Sum.inl w)

theorem local_value_route (T : A595Finite.Template E a H) : LocalValueRoute T := by
  intro D slot w S bar ell₀ γ hγ hc ht hr ho hd hm
  exact (result_16_12_15_L621 T D slot w S bar ell₀ γ hγ hc ht hr ho hd hm).1

/-- DW5.2 on the actual complete pool. Row calibration and a local read
are primitive conditions; the native event and winner are conclusions. -/
def RelationRoute (T : A595Finite.Template E a H) : Prop :=
  ∀ (D : HeldRead T.comparison) (slot : ℕ) (w : Fin (N a))
    (u q : Fin (N a) → ℝ) (s : MindState (Fin (N a)) (n a) (V a) (Λ a))
    (codes : Fin (N a) → Finset (Fin (N a))) (χ γ I₀ b : ℝ)
    (weight value : Fin (N a) → Fin (N a) → ℝ),
    let d := (E.observed.member a).drift
    let z := assembledInputs d u q s
    let P := pool d.activity.σ z
    let S := fun i ↦ ∑ j ∈ codes i, weight i j * value i j
    (∀ i, D.offered i = true →
      RowCalibration d u q s i (codes i) χ γ I₀ (weight i) (value i)) →
    (∀ x, d.transform.ψ x = max x 0) →
    (∀ i, D.offered i = true → 0 ≤ I₀ + γ * S i) →
    (∀ i, D.offered i = true → 0 ≤ z i / P - d.activity.g) →
    (∀ i, D.offered i = true → D.target i = normalizedTarget d.activity.σ d.activity.g z i) →
    (∀ i, D.offered i = true → D.need i = b) →
    (∀ ω ∈ T.parameters.stream,
      E.observed.nativeRelease H ω a D.clock slot = 0) →
    D.offered w = true → D.need w + D.error < held D.ν (D.target w) H →
    (∀ j, j ≠ w → D.offered j = true → 0 < D.target j →
      D.error * (D.target w + D.target j) < b * (γ * (S w - S j) / P)) →
    (∀ i, D.offered i = true → z i = I₀ + γ * S i) ∧
    (∀ i j, D.offered i = true → D.offered j = true →
      D.target i - D.target j = γ * (S i - S j) / P) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - T.noise.failure ≤ μ.real good ∧
      ∀ ω ∈ good, T.comparison.Certified ω ∧ ∃ t ∈ Icc 0 (H : ℝ),
        (E.observed.records H ω a D.clock).val.val slot = (t, Sum.inl w)

theorem relation_route (T : A595Finite.Template E a H) : RelationRoute T := by
  intro D slot w u q s codes χ γ I₀ b weight value d z P S hc hψ hn ha ht hb hr ho hd hm
  have hz (i) (hi : D.offered i = true) : z i = I₀ + γ * S i := by
    change d.transform.ψ _ = _
    rw [(hc i hi).raw, hψ, max_eq_left (hn i hi)]
  have hP : 0 < P := pool_pos _ _ d.activity.σ_pos (fun i ↦ d.transform.nonneg _)
  have hdiff (i j) (hi : D.offered i = true) (hj : D.offered j = true) :
      D.target i - D.target j = γ * (S i - S j) / P := by
    rw [ht i hi, ht j hj]
    apply ChoiceCurvature.common_pool_target z i j hP (ha i hi) (ha j hj)
    rw [hz i hi, hz j hj]
    ring
  refine ⟨hz, hdiff, result_16_12_9_L621 T D slot w hr ho hd ?_⟩
  intro j hj hoj hp
  have hh := hm j hj hoj hp
  rw [ ← hdiff w j ho hoj] at hh
  rw [hb w ho, hb j hoj]
  nlinarith

/-- 16.21.9: the existing I row carries current outcome activity. The
identity includes every complementary raw contribution and uses no
presence calibration. The independently calibrated row, local guard and
read route are required, and the F1 event yields an actual native record
only after qualification, every rival and the finite errors are paid. -/
@[clause "16.21" 9]
theorem result_16_21_9_L621 (T : A595Finite.Template E a H) :
    RelationOrdering ∧ RelationRoute T := ⟨relation_ordering, relation_route T⟩

/-- 16.25.3: both independently calibrated local routes. The value route
changes requirements; the learned I row changes targets through the same
complete pool, with its precise DW5.2 numerical difference. The existing
row/read calibration is a condition, not a semantic acquisition theorem.
Primitive F1 bounds include routing errors, both clocks, all rivals and
carried releases. Strict full margins and a deadline give the actual act;
no global forecast is passed as an extra argument to O. -/
@[clause "16.25" 3]
theorem result_16_25_3_L621 (T : A595Finite.Template E a H) :
    LocalValueRoute T ∧ RelationOrdering ∧ RelationRoute T :=
  ⟨local_value_route T, relation_ordering, relation_route T⟩

end
end MindFormal.A617Choice
