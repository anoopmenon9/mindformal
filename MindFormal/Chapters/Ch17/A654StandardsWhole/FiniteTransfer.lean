import MindFormal.Chapters.Ch17.A654StandardsWhole.ObserverTransfer

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards A640Standards.NativeRows FiniteDecision MenuGames
open scoped NNReal ENNReal BigOperators

variable {Ω A J Q X K : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Fintype K] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {D : A → Type*} [∀ a, Fintype (D a)]
  [∀ a, MeasurableSpace (D a)] [∀ a, MeasurableSingletonClass (D a)]
  (T : TransferData (N := N) (n := n) (V := V) (Λ := Λ)
    (Q := Q) (X := X) (D := D) hB) (load : K → ℝ≥0)

def finiteLoadBill : ℝ := min 1 (∑ k, ∑ a, (T.C (load k) a).toCertificate.errorProbability)

def FiniteLoadTransfer : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ 1-finiteLoadBill T load ≤ μ.real good ∧
    (∀ ω ∈ good, ∀ k a, ω ∈ (T.C (load k) a).stream ∧
      Nonempty (NativeGeometry (T.E (load k)) a T.H ω) ∧
      (T.H : WithTop ℝ≥0) < (T.C (load k) a).toCertificate.stop ω ∧
      ∀ t ≤ T.H, InCertificateBox (T.C (load k) a).X (T.C (load k) a).W
        (T.C (load k) a).v (T.C (load k) a).R ((T.E (load k)).observed.path a t ω) ∧
        ∀ c, |CountableScopeRepair.CompleteProjection.coordinateInnovation
          (T.E (load k)) a c t ω| < (T.C (load k) a).allowance c) ∧
    (∀ ω ∈ good, ∀ k q, |activity (T.E (load k)).observed (T.player q)
      (T.time q).val.toNNReal ω (T.port q)-
        (T.P (load k) (T.player q)).comparison (T.port q) (T.time q)| ≤
          (T.P (load k) (T.player q)).error (T.port q) (T.time q)) ∧
    ∀ ω ∈ good, ∀ k a, FirstEligible (E := T.E (load k)) (a := a) (H := T.H) ω
      (T.index a) (T.winner (load k) a) (T.entry a) (T.deadline a)

theorem finite_load_transfer : FiniteLoadTransfer T load := by
  obtain ⟨good,hm,hp,hg⟩ := result_full_sweep_event_L641
    (fun ka : K × A ↦ T.E (load ka.1)) Prod.snd (fun _ ↦ T.H)
    (fun ka ↦ T.C (load ka.1) ka.2)
  refine ⟨good,hm,by simpa only [finiteLoadBill,Fintype.sum_prod_type] using hp,
    fun ω hω k a ↦ hg ω hω (k,a),?_,?_⟩
  · intro ω hω k q
    have h := hg ω hω (k,T.player q)
    exact profile_on_geometry (T.C (load k) (T.player q)) (T.P (load k) (T.player q))
      h.2.1.some h.1 (fun t ht ↦ (h.2.2.2 t ht).1)
      (fun t ht ↦ (h.2.2.2 t ht).2) (T.port q) (T.time q)
  · intro ω hω k a
    let R := T.R (load k) a
    have h := hg ω hω (k,a)
    have hr := R.enclosure ω h.1 (fun t ht ↦ (h.2.2.2 t ht).1)
    have hc := R.clocks ω h.1
    exact enclosed_first_margin (T.E (load k)).observed T.H ω a (T.index a)
      (T.winner (load k) a) (T.entry a) (T.deadline a) R.L R.U R.eg R.es R.guard R.score
      R.entry_le R.window R.deadline_le hc.1 R.horizon_le hr.1 hr.2 (R.before ω h.1)
      R.qualifies R.dominates hc.2

end
end MindFormal.A654StandardsWhole
