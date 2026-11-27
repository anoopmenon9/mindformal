import MindFormal.Chapters.Ch17.A640Standards.NativeRegret
import MindFormal.Tools.A640Standards.Approximation

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped BigOperators NNReal ENNReal
attribute [local instance] Classical.decEq

variable {Ω A J Q : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite Q] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- SM2's coefficient-derived events supply both the shared semantic
majority and the probability tolerance. Named unions and duplicates may
be separate members of Q; none is inferred from an absent physical port. -/
@[clause "19.62" 4]
theorem result_finite_reads_19_62_4_L641
    (E : Q → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (player : Q → A) (H : Q → ℝ≥0)
    (C : ∀ q, OrdinaryCertificateData (E := E q) (player q) (H q))
    (P : ∀ q, OrdinaryProfileData (C q))
    (time : ∀ q, HorizonTime (H q : ℝ)) (port : ∀ q, Fin (N (player q)))
    {χ ε δ α : ℝ} (hχ : 0 < χ) (hε : 0 ≤ ε) (hδ : δ < 1 / 2)
    (p : Q → ℝ) (entails : Q → Prop)
    (bounded : ∀ q, p q ≤ 1) (certain : ∀ q, p q = 1 ↔ entails q)
    (qYes : Q) (yes : entails qYes) (nonempty : ∃ q,¬ entails q)
    (failure : ∀ q, (C q).toCertificate.errorProbability ≤ δ)
    (allowance : ∀ q, |(P q).comparison (port q) (time q) / χ - p q| +
      (P q).error (port q) (time q) / χ ≤ ε) :
    ∃ qNo,¬ entails qNo ∧ 0 < 1-p qNo ∧
      ((p qNo+ε < α/χ ∧ α/χ ≤ 1-ε) →
        (∀ q,(1/2 < μ.real {ω | α ≤ activity (E q).observed (player q)
          (time q).val.toNNReal ω (port q)}) ↔ entails q)) ∧
      ∀ q,1-δ ≤ μ.real {ω |
        |likelihood (E q).observed (player q) χ (time q).val.toNNReal ω (port q)-p q| ≤ ε} := by
  choose good hm hs hp hg using (fun q ↦ (P q).native_read hχ (fun _ ↦ 0))
  have herr : ∀ q ω,ω ∈ good q →
      |likelihood (E q).observed (player q) χ (time q).val.toNNReal ω (port q)-p q| ≤ ε := by
    intro q ω hω
    have he := ((hg q ω hω).2.2.1 (time q) (port q)).2.1
    have ht := abs_sub_le
      (likelihood (E q).observed (player q) χ (time q).val.toNNReal ω (port q))
      ((P q).comparison (port q) (time q)/χ) (p q)
    linarith [allowance q]
  have hprob : ∀ q,1-δ ≤ μ.real (good q) := by
    intro q; linarith [hp q,failure q]
  obtain ⟨qNo,hno,hgap,_,_,hmj,_,_⟩ := result_19_61_4_L641 E player
    (fun q ↦ (time q).val.toNNReal) port hχ p entails bounded certain qYes yes nonempty
      hε hδ good hm hprob herr
  exact ⟨qNo,hno,hgap,hmj,fun q ↦
    (hprob q).trans (measureReal_mono (fun ω hω ↦ herr q ω hω))⟩

/-- SM2.5's strict-gap consequence: the selected act has comparator
regret at most epsilon, every comparator payoff contrast is within gamma
of the actual payoff contrast, and every rival loses to best by more than
epsilon+gamma. These printed comparison holds force selected = best. -/
@[clause "19.62" 4]
theorem result_strict_game_gap_19_62_4_L641 {D : Type*}
    (chosen best : D) (truePayoff comparator : D → ℝ) {ε γ : ℝ}
    (loss : ∀ d, comparator d - comparator chosen ≤ ε)
    (contrasts : ∀ a b, |(comparator a - comparator b) -
      (truePayoff a - truePayoff b)| ≤ γ)
    (gap : ∀ d, d ≠ best → ε + γ < truePayoff best - truePayoff d) : chosen=best :=
  strict_gap_choice chosen best truePayoff comparator loss contrasts gap

/-- SM2.5: on finite outcomes and a finite nonempty menu, suppose each
learned payoff equals its actual-probability mean plus its routing residual,
and each actual probability differs from target by its supplied error bound.
Every payoff-contrast error is then bounded by the maximum weighted atom
error plus the separate maximum routing contrast, over all ordered act pairs. -/
@[clause "19.62" 4]
theorem result_maximum_routing_19_62_4_L641 {D S : Type*}
    [Fintype D] [Nonempty D] [Fintype S]
    (actual target error : S → ℝ) (U : D → S → ℝ) (route learned : D → ℝ)
    (bridge : ∀ d, learned d = (∑ s, actual s * U d s) + route d)
    (bound : ∀ s, |actual s - target s| ≤ error s) (a b : D) :
    |(learned a-learned b)-((∑ s,target s*U a s)-(∑ s,target s*U b s))| ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun d : D×D ↦ ∑ s,error s*|U d.1 s-U d.2 s|)+
      Finset.univ.sup' Finset.univ_nonempty (fun d : D×D ↦ |route d.1-route d.2|) :=
  maximum_contrast_bill target error U route learned
    (result_routing_19_62_4_L641 actual target error U route learned bridge bound) a b

/-- The modulus belongs to this fixed payoff table. Dependence and
missing mass are charged separately, with no universal distance rate. -/
@[clause "19.62" 4]
theorem result_game_distance_19_62_4_L641 {I : Type*} [Fintype I] [Nonempty I]
    {D : I → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (S : MenuGames.Law I D) (U : I → ((i : I) → D i) → ℝ)
    (raw : ((i : I) → D i) → ℝ) {missing dependence h : ℝ}
    (hm : MarkError.tv raw S.joint ≤ missing)
    (hd : MarkError.tv S.joint S.productJoint ≤ dependence)
    (small : ENNReal.ofReal (S.maxRegret U) < MenuGames.Law.regretModulus U h) :
    ∃ Q : MenuGames.Law I D,Q.Nash U ∧
      MarkError.tv raw Q.joint < missing+dependence+h :=
  S.distance_bill U raw hm hd small

end
end MindFormal.A640Standards
