import MindFormal.Run.A640Standards.CompletedLaw
import MindFormal.Chapters.Ch17.A640Standards.MovingWorld
import MindFormal.Chapters.Ch17.A640Standards.SharedSemantics
import MindFormal.Chapters.Ch17.A640Standards.NativeRace

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld NativeRows FiniteDecision MenuGames
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))
  (π : Measure X) [IsProbabilityMeasure π]
  {C : A → Type*} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
  [∀ i, MeasurableSpace (C i)] [∀ i, MeasurableSingletonClass (C i)]
  (decode : (i : A) → Fin (N i) → Option (C i)) (fallback : (i : A) → C i)
  (positive : 0 < (p.kernel E ∘ₘ π).real (p.completeRecords decode))

/-- SM2.5 on the actual free, complete native records. The comparator
may depend on the full record. The true vector is computed from the same
fixed completed law's product marginals on every successful history.
Preconditioning failure is divided by the actual complete mass. -/
@[clause "19.62" 4]
theorem result_regret_19_62_4_L641
    (u : A → ((i : A) → C i) → ℝ) (i : A)
    (comparator : OfferRecord A N n V Λ Unit → C i → ℝ)
    (good : Set (OfferRecord A N n V Λ Unit)) (hg : MeasurableSet good)
    {ε γ R δ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hR : 0 ≤ R)
    (failure : (p.kernel E ∘ₘ π).real goodᶜ ≤ δ)
    (range : ∀ a b, (p.completedLaw E π decode fallback positive).payoff u i a -
      (p.completedLaw E π decode fallback positive).payoff u i b ≤ R)
    (optimal : ∀ r ∈ good, ∀ d, comparator r d -
      comparator r (p.completeProfile decode fallback r i) ≤ ε)
    (contrasts : ∀ r ∈ good, ∀ a b,
      |(comparator r a - comparator r b) -
        ((p.completedLaw E π decode fallback positive).payoff u i a -
          (p.completedLaw E π decode fallback positive).payoff u i b)| ≤ γ) :
    let S := p.completedLaw E π decode fallback positive
    Finset.univ.sup' Finset.univ_nonempty (S.payoff u i)-
      mean (S.marginal i) (S.payoff u i) ≤
        ε+γ+R*(δ/(p.kernel E ∘ₘ π).real (p.completeRecords decode)) := by
  have := p.completed_probability E π decode positive
  let S := p.completedLaw E π decode fallback positive
  have hm := p.completeProfile_measurable decode fallback
  have hmi : Measurable (fun r ↦ p.completeProfile decode fallback r i) :=
    (measurable_pi_apply i).comp hm
  have hb := conditional_failure (p.kernel E ∘ₘ π) (p.completeRecords decode) goodᶜ
    (p.completeRecords_measurable decode) positive failure
  have hr := history_regret (p.completedMeasure E π decode)
    (fun r ↦ p.completeProfile decode fallback r i) hmi (S.payoff u i)
    comparator good hg hε hγ hR hb range optimal contrasts
  have he := MarkError.push_mean S.joint (fun s ↦ s i) (S.payoff u i)
  change mean (S.marginal i) (S.payoff u i)=
    mean (choiceMass (p.completedMeasure E π decode) (p.completeProfile decode fallback))
      (fun s ↦ S.payoff u i (s i)) at he
  rw [← choice_integral _ _ hm] at he
  rw [choice_integral (p.completedMeasure E π decode)
    (fun r ↦ p.completeProfile decode fallback r i) hmi (S.payoff u i)] at he
  simpa only [← he] using hr

/-- SM2.6 prices pairwise payoff contrasts, so arbitrary common offsets
cancel. The routing identity is a verified physical calibration premise;
it is not supplied by naming an expected-value calculator. -/
@[clause "19.62" 4]
theorem result_routing_19_62_4_L641 {S D : Type*} [Fintype S]
    (actual target error : S → ℝ) (U : D → S → ℝ) (route learned : D → ℝ)
    (bridge : ∀ d, learned d = (∑ s, actual s * U d s) + route d)
    (bound : ∀ s, |actual s - target s| ≤ error s) (a b : D) :
    |(learned a-learned b)-
      ((∑ s, target s*U a s)-(∑ s, target s*U b s))| ≤
      (∑ s, error s*|U a s-U b s|)+|route a-route b| := by
  have he := finite_contrast_error (fun s ↦ U a s-U b s) actual target error bound
  rw [bridge a,bridge b]
  have hid : (((∑ s, actual s*U a s)+route a)-((∑ s, actual s*U b s)+route b))-
      ((∑ s, target s*U a s)-(∑ s, target s*U b s)) =
      ((∑ s, (U a s-U b s)*actual s)-(∑ s, (U a s-U b s)*target s))+
        (route a-route b) := by
    simp only [sub_mul,Finset.sum_sub_distrib]
    simp_rw [mul_comm (actual _) _,mul_comm (target _) _]
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add (by simpa only [mul_comm] using he) le_rfl)

end
end MindFormal.A640Standards
