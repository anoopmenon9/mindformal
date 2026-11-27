import MindFormal.Chapters.Ch17.A654StandardsWhole.Family
import MindFormal.Chapters.Ch17.A654StandardsWhole.Fold

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards A640Standards.NativeRows FiniteDecision MenuGames
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J Q X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  {D : A → Type*} [∀ a, Fintype (D a)] [∀ a, Nonempty (D a)]
  [∀ a, MeasurableSpace (D a)] [∀ a, MeasurableSingletonClass (D a)]

/-- Primitive load family, fixed meanings/unit/menu/game, original-noise
enclosures and full clock/rival margins. The separately printed game holds
are on the actual completed behavioral law: no limiting law is inferred
from the finite tube. No field supplies an event, test verdict or exit. -/
structure TransferData where
  E : ℝ≥0 → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  H : ℝ≥0
  C : ∀ l a, OrdinaryCertificateData (E := E l) a H
  P : ∀ l a, OrdinaryProfileData (C l a)
  player : Q → A
  time : Q → HorizonTime (H : ℝ)
  port : ∀ q, Fin (N (player q))
  chi : ℝ
  chi_pos : 0 < chi
  bar : ℝ
  semantic : Q → Prop
  target : Q → ℝ
  tolerance : ℝ
  failure : ℝ
  index : A → ℕ
  intended : ∀ a, Fin (N a)
  winner : ∀ (_l : ℝ≥0) a, Fin (N a)
  entry : A → ℝ
  deadline : A → ℝ
  R : ∀ l a, RaceMarginData (C l a) (index a) (winner l a) (entry a) (deadline a)
  protocol : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X)
  decode : (a : A) → Fin (N a) → Option (D a)
  fallback : (a : A) → D a
  positive : ∀ l, 0 < (protocol.kernel (E l) ∘ₘ μ.map protocol.enter).real
    (protocol.completeRecords decode)
  payoff : A → ((a : A) → D a) → ℝ
  lower : Fin 4 → ℝ≥0
  upper : Fin 4 → ℝ≥0
  upper_pos : ∀ k, 0 < upper k
  bill_small : ∀ l, familyBill (E l) (C l) < 1/2
  d_inside : ∀ l, 0 < l → l < lower 0 → ∀ q,
    if semantic q then bar ≤ (P l (player q)).comparison (port q) (time q) -
      (P l (player q)).error (port q) (time q)
    else (P l (player q)).comparison (port q) (time q) +
      (P l (player q)).error (port q) (time q) < bar
  d_outside : ∃ q, if semantic q then
      (P (upper 0) (player q)).comparison (port q) (time q) +
        (P (upper 0) (player q)).error (port q) (time q) < bar
    else bar ≤ (P (upper 0) (player q)).comparison (port q) (time q) -
      (P (upper 0) (player q)).error (port q) (time q)
  p_inside : ∀ l, 0 < l → l < lower 1 → ∀ q,
    |(P l (player q)).comparison (port q) (time q)/chi-target q| +
      (P l (player q)).error (port q) (time q)/chi ≤ tolerance
  p_inside_failure : ∀ l, 0 < l → l < lower 1 → familyBill (E l) (C l) ≤ failure
  p_outside : ∃ q, tolerance <
    |(P (upper 1) (player q)).comparison (port q) (time q)/chi-target q| -
      (P (upper 1) (player q)).error (port q) (time q)/chi
  p_outside_failure : familyBill (E (upper 1)) (C (upper 1)) < 1-failure
  u_inside : ∀ l, 0 < l → l < lower 2 → ∀ a, winner l a = intended a
  u_outside : ∃ a, winner (upper 2) a ≠ intended a
  payoffLo : ℝ≥0 → (a : A) → D a → ℝ
  payoffHi : ℝ≥0 → (a : A) → D a → ℝ
  payoff_hold : ∀ l a d,
    payoffLo l a d ≤
      (protocol.completedLaw (E l) (μ.map protocol.enter) decode fallback (positive l)).payoff
        payoff a d ∧
    (protocol.completedLaw (E l) (μ.map protocol.enter) decode fallback (positive l)).payoff
      payoff a d ≤ payoffHi l a d
  complete_inside : ∀ l, 0 < l → l < lower 3 →
    (protocol.kernel (E l) ∘ₘ μ.map protocol.enter).real (protocol.completeRecords decode)=1
  product_hold : ∀ l, 0 < l → l < lower 3 →
    (protocol.completedLaw (E l) (μ.map protocol.enter) decode fallback (positive l)).Product
  n_inside : ∀ l, 0 < l → l < lower 3 → ∀ a d,
    payoffHi l a d ≤ mean
      ((protocol.completedLaw (E l) (μ.map protocol.enter) decode fallback (positive l)).marginal a)
      (payoffLo l a)
  n_outside : ∃ a d, mean
    ((protocol.completedLaw (E (upper 3)) (μ.map protocol.enter) decode fallback
      (positive (upper 3))).marginal a) (payoffHi (upper 3) a) < payoffLo (upper 3) a d

variable {hB} (T : TransferData (N := N) (n := n) (V := V) (Λ := Λ)
  (Q := Q) (X := X) (D := D) hB)

def transferLaw (l : ℝ≥0) : Law A D :=
  T.protocol.completedLaw (T.E l) (μ.map T.protocol.enter) T.decode T.fallback (T.positive l)

def transferTests (l : ℝ≥0) : Fin 4 → Prop := ![
  (∀ q, (1/2 < μ.real {ω | T.bar ≤ activity (T.E l).observed (T.player q)
    (T.time q).val.toNNReal ω (T.port q)}) ↔ T.semantic q),
  (1-T.failure ≤ μ.real {ω | ∀ q, |likelihood (T.E l).observed (T.player q) T.chi
    (T.time q).val.toNNReal ω (T.port q)-T.target q| ≤ T.tolerance}),
  (∀ a, 1/2 < μ.real {ω | FirstEligible (E := T.E l) (a := a) (H := T.H) ω
    (T.index a) (T.intended a) (T.entry a) (T.deadline a)}),
  ((T.protocol.kernel (T.E l) ∘ₘ μ.map T.protocol.enter).real
    (T.protocol.completeRecords T.decode)=1 ∧ (transferLaw T l).Nash T.payoff)]

def TransferEvent (l : ℝ≥0) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ 1-familyBill (T.E l) (T.C l) ≤ μ.real good ∧
    (∀ ω ∈ good, ∀ a, ω ∈ (T.C l a).stream ∧
      Nonempty (NativeGeometry (T.E l) a T.H ω) ∧
      (T.H : WithTop ℝ≥0) < (T.C l a).toCertificate.stop ω ∧
      ∀ t ≤ T.H, InCertificateBox (T.C l a).X (T.C l a).W (T.C l a).v (T.C l a).R
        ((T.E l).observed.path a t ω) ∧
        ∀ c, |CountableScopeRepair.CompleteProjection.coordinateInnovation
          (T.E l) a c t ω| < (T.C l a).allowance c) ∧
    (∀ ω ∈ good, ∀ q, |activity (T.E l).observed (T.player q)
      (T.time q).val.toNNReal ω (T.port q)-
        (T.P l (T.player q)).comparison (T.port q) (T.time q)| ≤
          (T.P l (T.player q)).error (T.port q) (T.time q)) ∧
    ∀ ω ∈ good, ∀ a, FirstEligible (E := T.E l) (a := a) (H := T.H) ω
      (T.index a) (T.winner l a) (T.entry a) (T.deadline a)

omit [∀ a, Nonempty (D a)] in
theorem transfer_event (l : ℝ≥0) : TransferEvent T l := by
  obtain ⟨good,hm,hp,hg⟩ := result_full_sweep_event_L641
    (fun _ : A ↦ T.E l) id (fun _ ↦ T.H) (T.C l)
  refine ⟨good,hm,hp,hg,?_,?_⟩
  · intro ω hω q
    exact profile_on_geometry (T.C l (T.player q)) (T.P l (T.player q))
      (hg ω hω (T.player q)).2.1.some (hg ω hω (T.player q)).1
      (fun t ht ↦ ((hg ω hω (T.player q)).2.2.2 t ht).1)
      (fun t ht ↦ ((hg ω hω (T.player q)).2.2.2 t ht).2) (T.port q) (T.time q)
  · intro ω hω a
    let R := T.R l a
    have hs := (hg ω hω a).1
    have hr := R.enclosure ω hs (fun t ht ↦ ((hg ω hω a).2.2.2 t ht).1)
    have hc := R.clocks ω hs
    exact enclosed_first_margin (T.E l).observed T.H ω a (T.index a) (T.winner l a)
      (T.entry a) (T.deadline a) R.L R.U R.eg R.es R.guard R.score
      R.entry_le R.window R.deadline_le hc.1 R.horizon_le hr.1 hr.2 (R.before ω hs)
      R.qualifies R.dominates hc.2

end
end MindFormal.A654StandardsWhole
