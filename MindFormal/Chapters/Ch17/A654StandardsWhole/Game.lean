import MindFormal.Chapters.Ch17.A654StandardsWhole.Family
import MindFormal.Chapters.Ch17.A640Standards.CompletionBounds
import MindFormal.Run.A654StandardsWhole.FiniteRecords

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards A640Standards.NativeRows FiniteDecision MenuGames
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def contrastPrice {D O : Type*} [Fintype D] [Nonempty D] [Fintype O]
    (U : D → O → ℝ) (ε κ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun d : D × D ↦ ∑ o, ε * |U d.1 o - U d.2 o|) + κ

theorem contrastPrice_nonneg {D O : Type*} [Fintype D] [Nonempty D] [Fintype O]
    (U : D → O → ℝ) {ε κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ contrastPrice U ε κ := by
  have h := Finset.le_sup'
    (fun d : D × D ↦ ∑ o, ε * |U d.1 o - U d.2 o|)
    (Finset.mem_univ ((Classical.arbitrary D), (Classical.arbitrary D)))
  simp only [sub_self, abs_zero, mul_zero, Finset.sum_const_zero] at h
  exact add_nonneg h hκ

variable {Ω A J Q X O : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Nonempty A] [Finite Q] [Fintype O]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X)) (π : Measure X) [IsProbabilityMeasure π]
  {D : A → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)]
  (decode : (i : A) → Fin (N i) → Option (D i)) (fallback : (i : A) → D i)
  (positive : 0 < (p.kernel E ∘ₘ π).real (p.completeRecords decode))

def rawProfile : ((i : A) → D i) → ℝ :=
  MarkError.push (choiceMass (p.kernel E ∘ₘ π) p.actRead)
    (fun m i ↦ (EncounterProtocol.menuRead decode m i).getD (fallback i))

omit [Nonempty A] [∀ i, Nonempty (D i)] in
theorem rawProfile_charge :
    MarkError.tv (rawProfile E p π decode fallback)
      (p.completedLaw E π decode fallback positive).joint ≤
        1 - (p.kernel E ∘ₘ π).real (p.completeRecords decode) := by
  have := p.completed_probability E π decode positive
  have hh := result_missing_charge_19_62_4_L641 E p π decode positive
    (fun m i ↦ (EncounterProtocol.menuRead decode m i).getD (fallback i))
  rw [choice_push (p.completedMeasure E π decode) p.actRead p.actRead_measurable] at hh
  exact hh

/-- Routing is priced from the actual calibrated probability ports.
The comparator and its physical routing bridge are printed holds; its
contrast error, regret, missing/dependence and fixed - game distance are
derived, all for this one completed encounter law. -/
theorem game_on_records
    (player : Q → A) (time : Q → ℝ≥0) (port : ∀ q, Fin (N (player q)))
    {χ ε δ : ℝ} (target : Q → ℝ)
    (failure : (p.kernel E ∘ₘ π).real (recordReads player time port χ ε target)ᶜ ≤ δ)
    (outcome : A → O → Q) (U : (i : A) → D i → O → ℝ)
    (u : A → ((i : A) → D i) → ℝ)
    (comparator route : (i : A) → OfferRecord A N n V Λ Unit → D i → ℝ)
    (εopt κ range : A → ℝ) (hεopt : ∀ i, 0 ≤ εopt i) (hκ : ∀ i, 0 ≤ κ i)
    (hrange : ∀ i, 0 ≤ range i)
    (calibration : ∀ i d, (p.completedLaw E π decode fallback positive).payoff u i d =
      ∑ o, target (outcome i o) * U i d o)
    (bridge : ∀ i, ∀ r ∈ recordReads player time port χ ε target, ∀ d,
      comparator i r d = (∑ o, recordActivity (player (outcome i o))
        (time (outcome i o)) (port (outcome i o)) r / χ * U i d o) + route i r d)
    (route_bound : ∀ i, ∀ r ∈ recordReads player time port χ ε target, ∀ a b,
      |route i r a - route i r b| ≤ κ i)
    (optimal : ∀ i, ∀ r ∈ recordReads player time port χ ε target, ∀ d,
      comparator i r d - comparator i r (p.completeProfile decode fallback r i) ≤ εopt i)
    (payoff_range : ∀ i a b, (p.completedLaw E π decode fallback positive).payoff u i a -
      (p.completedLaw E π decode fallback positive).payoff u i b ≤ range i) :
    let good := recordReads player time port χ ε target
    let S := p.completedLaw E π decode fallback positive
    let mass := (p.kernel E ∘ₘ π).real (p.completeRecords decode)
    let γ := fun i ↦ contrastPrice (U i) ε (κ i)
    let bill := fun i ↦ εopt i + γ i + range i * (δ/mass)
    (∀ i, ∀ r ∈ good, ∀ a b,
      |(comparator i r a - comparator i r b) - (S.payoff u i a - S.payoff u i b)| ≤ γ i) ∧
    (p.completedMeasure E π decode).real goodᶜ ≤ δ/mass ∧
    (∀ i, Finset.univ.sup' Finset.univ_nonempty (S.payoff u i)-
      mean (S.marginal i) (S.payoff u i) ≤ bill i) ∧
    MarkError.tv (rawProfile E p π decode fallback) S.joint ≤ 1 - mass ∧
    (∀ h, 0 < h → 0 < Law.regretModulus u h) ∧
    (∀ h, ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty bill) <
      Law.regretModulus u h → ∃ Q : Law A D, Q.Nash u ∧
        MarkError.tv (rawProfile E p π decode fallback) Q.joint <
          (1 - mass) + MarkError.tv S.joint S.productJoint + h) ∧
    (∀ i, ∀ r ∈ good, ∀ best, (∀ d, d ≠ best → εopt i + γ i <
      S.payoff u i best - S.payoff u i d) → p.completeProfile decode fallback r i = best) ∧
    (mass = 1 → S.Product → (∀ i, bill i ≤ 0) → S.Nash u) := by
  dsimp only
  let S := p.completedLaw E π decode fallback positive
  let good := recordReads (n := n) (V := V) (Λ := Λ) player time port χ ε target
  let γ := fun i ↦ contrastPrice (U i) ε (κ i)
  have hg : MeasurableSet good := recordReads_measurable player time port χ ε target
  have hc : ∀ i, ∀ r ∈ good, ∀ a b,
      |(comparator i r a - comparator i r b) - (S.payoff u i a - S.payoff u i b)| ≤ γ i := by
    intro i r hr a b
    rw [calibration i a, calibration i b]
    have hh := result_maximum_routing_19_62_4_L641
      (fun o ↦ recordActivity (player (outcome i o)) (time (outcome i o))
        (port (outcome i o)) r/χ)
      (fun o ↦ target (outcome i o)) (fun _ ↦ ε) (U i)
      (route i r) (comparator i r) (bridge i r hr)
      (fun o ↦ hr (outcome i o)) a b
    have hb : Finset.univ.sup' Finset.univ_nonempty
        (fun d : D i × D i ↦ |route i r d.1 - route i r d.2|) ≤ κ i :=
      (Finset.sup'_le_iff _ _).mpr (fun d _ ↦ route_bound i r hr d.1 d.2)
    exact hh.trans (add_le_add le_rfl hb)
  have hreg (i : A) := result_regret_19_62_4_L641 E p π decode fallback positive u i
    (comparator i) good hg (hεopt i) (contrastPrice_nonneg (U i) (hκ i))
    (hrange i) failure (payoff_range i) (optimal i) (hc i)
  have hm := rawProfile_charge E p π decode fallback positive
  refine ⟨hc, conditional_failure _ _ _ (p.completeRecords_measurable decode)
    positive failure, hreg, hm, fun _ hh ↦ Law.regretModulus_positive u hh, ?_, ?_, ?_⟩
  · intro h hh
    apply result_game_distance_19_62_4_L641 S u _ hm le_rfl
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hh
    apply (Finset.sup'_le_iff _ _).mpr
    intro i _
    exact (hreg i).trans (Finset.le_sup' (fun j : A ↦
      εopt j + contrastPrice (U j) ε (κ j) + range j*
        (δ/(p.kernel E ∘ₘ π).real (p.completeRecords decode))) (Finset.mem_univ i))
  · intro i r hr best gap
    exact result_strict_game_gap_19_62_4_L641 _ best (S.payoff u i)
      (comparator i r) (optimal i r hr) (hc i r hr) gap
  · intro _ hp hz
    rw [S.nash_iff]
    refine ⟨hp, fun i ↦ le_antisymm ((hreg i).trans (hz i)) (S.regret_nonneg u i)⟩

end
end MindFormal.A654StandardsWhole
