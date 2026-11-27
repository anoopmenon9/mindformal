import MindFormal.Chapters.Ch17.A640Standards.RaceExits
import MindFormal.Run.A654StandardsWhole.Read
import MindFormal.Run.A654StandardsWhole.Record

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards A640Standards.NativeRows FiniteDecision
open scoped NNReal ENNReal BigOperators

variable {Ω A J Q : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite Q] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def familyBill {H : ℝ≥0} (C : ∀ a, OrdinaryCertificateData (E := E) a H) : ℝ :=
  min 1 (∑ a, (C a).toCertificate.errorProbability)

def recordReads (player : Q → A) (time : Q → ℝ≥0) (port : ∀ q, Fin (N (player q)))
    (χ ε : ℝ) (target : Q → ℝ) : Set (OfferRecord A N n V Λ Unit) :=
  {r | ∀ q, |recordActivity (player q) (time q) (port q) r / χ - target q| ≤ ε}

omit [Finite J] [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem recordReads_measurable (player : Q → A) (time : Q → ℝ≥0)
    (port : ∀ q, Fin (N (player q))) (χ ε : ℝ) (target : Q → ℝ)
    [∀ a, Finite (V a)] [∀ a, Finite (Λ a)] :
    MeasurableSet (recordReads (n := n) (V := V) (Λ := Λ) player time port χ ε target) := by
  have hs : recordReads (n := n) (V := V) (Λ := Λ) player time port χ ε target =
      ⋂ q : Q, {r : OfferRecord A N n V Λ Unit |
        |recordActivity (player q) (time q) (port q) r / χ - target q| ≤ ε} := by
    ext r; simp only [recordReads, mem_ofPred_eq, mem_iInter]
  rw [hs]
  exact MeasurableSet.iInter fun q ↦ measurableSet_le
    ((((recordActivity_measurable (player q) (time q) (port q)).div_const χ).sub_const
      (target q)).abs) measurable_const

omit [Finite Q] in
/-- One event supplies all query reads and all complete first winners.
The input consists of full coefficient/stream/clock margins, not outputs. -/
theorem shared_family {H : ℝ≥0}
    (C : ∀ a, OrdinaryCertificateData (E := E) a H)
    (P : ∀ a, OrdinaryProfileData (C a))
    (player : Q → A) (time : Q → HorizonTime (H : ℝ))
    (port : ∀ q, Fin (N (player q))) {χ ε : ℝ} (hχ : 0 < χ)
    (target : Q → ℝ)
    (allowance : ∀ q, |(P (player q)).comparison (port q) (time q) / χ - target q| +
      (P (player q)).error (port q) (time q) / χ ≤ ε)
    (index : A → ℕ) (winner : ∀ a, Fin (N a)) (entry deadline : A → ℝ)
    (R : ∀ a, RaceMarginData (C a) (index a) (winner a) (entry a) (deadline a)) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-familyBill E C ≤ μ.real good ∧
      (∀ ω ∈ good, ∀ a, ω ∈ (C a).stream ∧
        Nonempty (NativeGeometry E a H ω) ∧ (H : WithTop ℝ≥0) < (C a).toCertificate.stop ω ∧
        ∀ t ≤ H, InCertificateBox (C a).X (C a).W (C a).v (C a).R (E.observed.path a t ω) ∧
          ∀ c, |CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω| <
            (C a).allowance c) ∧
      (∀ ω ∈ good, ∀ q,
        |likelihood E.observed (player q) χ (time q).val.toNNReal ω (port q)-target q| ≤ ε) ∧
      ∀ ω ∈ good, ∀ a, FirstEligible (E := E) (a := a) (H := H) ω
        (index a) (winner a) (entry a) (deadline a) := by
  obtain ⟨good, hm, hp, hg⟩ := result_full_sweep_event_L641
    (fun _ : A ↦ E) id (fun _ ↦ H) C
  refine ⟨good, hm, hp, hg, ?_, ?_⟩
  · intro ω hω q
    obtain ⟨G⟩ := (hg ω hω (player q)).2.1
    have he := profile_on_geometry (C (player q)) (P (player q)) G
      (hg ω hω (player q)).1
      (fun t ht ↦ ((hg ω hω (player q)).2.2.2 t ht).1)
      (fun t ht ↦ ((hg ω hω (player q)).2.2.2 t ht).2) (port q) (time q)
    have hd : |activity E.observed (player q) (time q).val.toNNReal ω (port q)/χ-
        (P (player q)).comparison (port q) (time q)/χ| ≤
        (P (player q)).error (port q) (time q)/χ := by
      rw [← sub_div, abs_div, abs_of_pos hχ]
      exact div_le_div_of_nonneg_right he hχ.le
    have hh := abs_sub_le
      (activity E.observed (player q) (time q).val.toNNReal ω (port q)/χ)
      ((P (player q)).comparison (port q) (time q)/χ) (target q)
    change |activity E.observed (player q) (time q).val.toNNReal ω (port q)/χ-target q| ≤ ε
    linarith [allowance q]
  · intro ω hω a
    have hr := (R a).enclosure ω (hg ω hω a).1
      (fun t ht ↦ ((hg ω hω a).2.2.2 t ht).1)
    have hc := (R a).clocks ω (hg ω hω a).1
    exact enclosed_first_margin E.observed H ω a (index a) (winner a) (entry a)
      (deadline a) (R a).L (R a).U (R a).eg (R a).es (R a).guard (R a).score
      (R a).entry_le (R a).window (R a).deadline_le hc.1 (R a).horizon_le hr.1 hr.2
      ((R a).before ω (hg ω hω a).1) (R a).qualifies (R a).dominates hc.2

end
end MindFormal.A654StandardsWhole
