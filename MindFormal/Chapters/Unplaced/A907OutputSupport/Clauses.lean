import MindFormal.Run.A907OutputSupport.Consequences
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A897NativeProbability
open scoped NNReal BigOperators Matrix

/-- 06.13.1, ORDER L907. P: every complete admitted native experiment on
finitely many original Brownian sources (right-continuous filtration), with
full II/III/D4, both native IV/V clocks and the causal world live; every
acting member a. H (the corrected Scope): activity has only its zero floor,
links and values no boundary (floor); the world is u = Φ(t, ζ, h) with ζ the
world's primitive randomness, Φ jointly measurable in time, finite action
history and ζ (hΦ, hemit), and its fixed-history continuations locally
bounded on one common probability-one set (hbound); constant activity
loadings σx; constant value loading σv supported on the finite driver set
Jv with σv σvᵀ positive definite; hjoint: at every time s the increments of
the value drivers after s are independent of the information at s jointly
with ζ and the whole activity-driver paths; output score c·x + ℓ·v with
c ≥ 0 and ℓ ≠ 0; a strictly subthreshold start almost surely. The word: any
output labels with centers s_k inside open windows (L_k, U_k), before the
horizon, consecutive centers more than one action pause apart, the first
after the start release with positive probability. C: with positive
probability the member's actual action record at H is exactly that word,
one action in each window, then silence; m = 0 is silence to H. Relation
noise and its independence are not used. -/
@[clause "06.13" 1]
theorem result_06_13_1_L907
    {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
    {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B} [ℱ.IsRightContinuous]
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E) (a : A)
    {Z : Type*} [MeasurableSpace Z] (ζ : Ω → Z) (hζ : Measurable ζ)
    (Φ : ℝ≥0 → ((b : A) → FiniteActionHistory (Fin (N b))) → Z → GroupInput A N)
    (hΦ : Measurable fun p : ℝ≥0 × (ActionHistories A N × Z) ↦
      Φ p.1 (fun b ↦ actionPast p.1 (p.2.1 b).val) p.2.2)
    (hemit : ∀ t h ω, E.receipts.emit t h ω = Φ t h (ζ ω))
    (hbound : ∀ᵐ ω ∂μ, ∀ h : ActionHistories A N, ∀ T : ℝ≥0, ∃ U : ℝ, ∀ t ≤ T,
      ‖Φ t (fun b ↦ actionPast t (h b).val) (ζ ω)‖ ≤ U)
    (σx : Fin (N a) → J → ℝ)
    (hσx : ∀ z i j, (E.observed.member a).amplitude z (.inr (.inl i)) j = σx i j)
    (Jv : Finset J) (σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ)
    (hσv : ∀ z i j, (E.observed.member a).amplitude z (.inr (.inr (.inl i))) j = σv i j)
    (hσvJ : ∀ i j, j ∉ Jv → σv i j = 0) (hpos : (σv * σv.transpose).PosDef)
    (hjoint : ∀ s, Indep (ℱ s ⊔ worldEnv ζ B σx) (incrementsAfter (fun j : Jv ↦ B j) s) μ)
    (c : ℝ) (ℓ : Fin (n a) → V a → ℝ) (hc : 0 ≤ c) (hℓ : ℓ ≠ 0)
    (hout : ∀ z, (E.observed.member a).reads.output z = c * z.1.1 + ∑ b, ∑ τ, ℓ b τ * z.1.2 b τ)
    (hsub : ∀ᵐ ω ∂μ, ∀ i, (E.observed.member a).reads.outputs i = true →
      c * mindActivity (E.observed.path a 0 ω) i +
        ∑ b, ∑ τ, ℓ b τ * mindValue (E.observed.path a 0 ω) i b τ <
          (E.observed.member a).reads.actionBar)
    (H : ℝ≥0) (m : ℕ) (word : Fin m → Fin (N a))
    (hword : ∀ k, (E.observed.member a).reads.outputs (word k) = true)
    (L U s : Fin m → ℝ) (hLs : ∀ k, L k < s k) (hsU : ∀ k, s k < U k) (hsH : ∀ k, s k < H)
    (hsep : ∀ k k', k < k' → s k + (E.observed.member a).pause false < s k')
    (hrel : ∀ k : Fin m, (k : ℕ) = 0 →
      0 < μ {ω | ((E.observed.release a ω false : ℝ≥0) : ℝ) < s k}) :
    0 < μ {ω | (∀ k : Fin m, ∃ t ∈ Ioo (L k) (U k),
        (E.observed.records H ω a false).val.val k = (t, Sum.inl (word k))) ∧
      ∀ k, m ≤ k → (E.observed.records H ω a false).val.val k = emptyActionSlot (Fin (N a))} :=
  native_output_support E floor a ζ hζ Φ hΦ hemit hbound σx hσx Jv σv hσv hσvJ hpos hjoint c ℓ
    hc hℓ hout hsub H m word hword L U s hLs hsU hsH hsep hrel

/-- 06.13.2, ORDER L907. P: two answer worlds E₀, E₁ (any probability
spaces) of one mind (hmind: the same acting member a), each at the
corrected Scope of 06.13.1 (S₀, S₁ bundle exactly its hypotheses). The
record is the member's action stream read sequentially: StreamPrefix says a
finite letter word is its first actions by some horizon. A decoder reads
finite words and halts at the first word it decodes (Halts). Instrument 1,
finite label words: a letter is a label. Instrument 2, robust quantized
time cells: a letter is a label with the index of the open time cell Q_i
holding its time, the countably many cells pairwise disjoint. C: for each
instrument, no decoder halts almost surely with answer b in world 0 and
almost surely with a different answer b' in world 1. The proof derives
cross-world positivity of every halting cylinder from 06.13.1. -/
@[clause "06.13" 2]
theorem result_06_13_2_L907
    {A J : Type*} [Fintype A] [Fintype J]
    {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀)}
    {ℱ₁ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₁)}
    {B₀ : J → ℝ≥0 → Ω₀ → ℝ} {B₁ : J → ℝ≥0 → Ω₁ → ℝ}
    {hB₀ : BrownianFiltration μ₀ ℱ₀ B₀} {hB₁ : BrownianFiltration μ₁ ℱ₁ B₁}
    (E₀ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₀)
    (E₁ : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB₁) (a : A)
    (S₀ : OutputScope E₀ a) (S₁ : OutputScope E₁ a)
    (hmind : E₀.observed.member a = E₁.observed.member a)
    {ι : Type*} [Countable ι] (Q : ι → Set ℝ) (hQ : ∀ i, IsOpen (Q i))
    (hdisj : Pairwise (Function.onFun Disjoint Q)) {b b' : Bool} (hb : b ≠ b') :
    (∀ decode : List (Fin (N a)) → Option Bool,
      ¬((∀ᵐ ω ∂μ₀, ∃ l, StreamPrefix E₀.observed a id (fun _ ↦ univ) ω l ∧ Halts decode l b) ∧
        ∀ᵐ ω ∂μ₁, ∃ l, StreamPrefix E₁.observed a id (fun _ ↦ univ) ω l ∧
          Halts decode l b')) ∧
    ∀ decode : List (Fin (N a) × ι) → Option Bool,
      ¬((∀ᵐ ω ∂μ₀, ∃ l, StreamPrefix E₀.observed a Prod.fst (fun x ↦ Q x.2) ω l ∧
          Halts decode l b) ∧
        ∀ᵐ ω ∂μ₁, ∃ l, StreamPrefix E₁.observed a Prod.fst (fun x ↦ Q x.2) ω l ∧
          Halts decode l b') :=
  ⟨fun decode ↦ no_exact_label_decoder E₀ E₁ a S₀ S₁ hmind decode hb,
    fun decode ↦ no_exact_cell_decoder E₀ E₁ a S₀ S₁ hmind Q hQ hdisj decode hb⟩

/-- 06.13.3, ORDER L907. P: eight corner worlds W j of three binary
sources (j = x₁ + 2x₂ + 4x₃), any probability spaces; the base corner 0 and
the top corner 7 at the corrected Scope of 06.13.1 (S₀, S₇); the other six
corners are any complete native experiments. The event: any set D of
member a's action records at horizon H, so any finite label event and any
quantized-cell event; p j is its probability in corner j. H: every proper
effect is zero, the three main effects and the three pair effects. C: the
third-order effect is neither 1 nor -1. No positive base is assumed: native
silence has positive probability in both corners, so the event's
probability is positive in both or below one in both, and a unit effect
would need p₇ = p₀ + 1 or p₇ = p₀ - 1. -/
@[clause "06.13" 3]
theorem result_06_13_3_L907
    {A J : Type*} [Fintype A] [Fintype J]
    {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    (W : Fin 8 → NativeWorld A J N n V Λ) (a : A)
    (S₀ : OutputScope (W 0).E a) (S₇ : OutputScope (W 7).E a) (H : ℝ≥0)
    (D : Set (FiniteActionHistory (Fin (N a)))) :
    let p : Fin 8 → ℝ := fun j ↦
      ((W j).μ {ω | ((W j).E.observed.records H ω a false).val ∈ D}).toReal
    p 1 - p 0 = 0 → p 2 - p 0 = 0 → p 4 - p 0 = 0 →
      p 3 - p 1 - p 2 + p 0 = 0 → p 5 - p 1 - p 4 + p 0 = 0 → p 6 - p 2 - p 4 + p 0 = 0 →
        p 7 - p 3 - p 5 - p 6 + p 1 + p 2 + p 4 - p 0 ≠ 1 ∧
          p 7 - p 3 - p 5 - p 6 + p 1 + p 2 + p 4 - p 0 ≠ -1 :=
  unit_cube_excluded W a S₀ S₇ H D

end
end MindFormal.A907OutputSupport
