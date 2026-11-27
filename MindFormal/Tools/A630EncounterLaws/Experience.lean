import MindFormal.Tools.A630EncounterLaws.Offset
import MindFormal.Tools.A630EncounterLaws.GaussianRegret

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open FiniteDecision A640Standards A640Standards.MenuGames
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type*} [Fintype A] {C : A → Type*} [∀ i, Fintype (C i)]

/-- The mean delivered payoff conditional on the player's actual own
training act. Correlated training profiles remain inside this average. -/
def conditionalMean (S : Law A C) (i : A) (a : C i) (f : ((j : A) → C j) → ℝ) : ℝ :=
  (∑ s, if s i=a then S.joint s*f s else 0)/S.marginal i a

def experienced (S : Law A C) (u : A → ((j : A) → C j) → ℝ) (i : A) (a : C i) : ℝ :=
  conditionalMean S i a (u i)

theorem conditionalMean_congr (S : Law A C) (i : A) (a : C i)
    (f g : ((j : A) → C j) → ℝ) (h : ∀ s, s i=a → f s=g s) :
    conditionalMean S i a f=conditionalMean S i a g := by
  unfold conditionalMean
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with hs
  · rw [h s hs]
  · rfl

theorem conditionalMean_const_add (S : Law A C) (i : A) (a : C i)
    (positive : 0 < S.marginal i a) (c : ℝ) (f : ((j : A) → C j) → ℝ) :
    conditionalMean S i a (fun s ↦ c+f s)=c+conditionalMean S i a f := by
  have he : (∑ s, if s i=a then S.joint s*(c+f s) else 0)=
      S.marginal i a*c+∑ s, if s i=a then S.joint s*f s else 0 := by
    change _=(∑ s, if s i=a then S.joint s else 0)*c+_
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> ring
  unfold conditionalMean
  rw [he]
  field_simp

/-- Actual experienced contrasts determine calibration, rather than the
calendar's name or unconditional opponent marginals. -/
theorem experience_fit [∀ i, Nonempty (C i)] (training free : Law A C)
    (u : A → ((j : A) → C j) → ℝ) (learned : (i : A) → C i → ℝ)
    (acquired : ∀ i a b, learned i a-learned i b=
      experienced training u i a-experienced training u i b) :
    (∀ i, fit (learned i) (free.payoff u i)=0) ↔
      ∀ i a b, experienced training u i a-experienced training u i b=
        free.payoff u i a-free.payoff u i b := by
  constructor
  · intro h i a b
    rw [← acquired i a b]
    exact (fit_zero_iff _ _).mp (h i) a b
  · intro h i
    apply (fit_zero_iff _ _).mpr
    intro a b
    rw [acquired i a b,h i a b]

/-- Gaussian identification tests these experienced contrasts at the
same fixed positive response scales. Product play remains a separate
part of the QRE label. -/
theorem experience_gaussian_fit [∀ i, Nonempty (C i)] [∀ i, LinearOrder (C i)]
    (training free : Law A C) (u : A → ((j : A) → C j) → ℝ)
    (learned : (i : A) → C i → ℝ) (σ : A → ℝ≥0) (positive : ∀ i, 0 < σ i)
    (acquired : ∀ i a b, learned i a-learned i b=
      experienced training u i a-experienced training u i b) :
    ((∀ i, fit (learned i) (free.payoff u i)=0) ↔
      ∀ i a b, experienced training u i a-experienced training u i b=
        free.payoff u i a-free.payoff u i b) ∧
    ((∀ i, Quantal.response (gaussianErrors (σ i)) (learned i)=
      Quantal.response (gaussianErrors (σ i)) (free.payoff u i)) ↔
        ∀ i, fit (learned i) (free.payoff u i)=0) := by
  refine ⟨experience_fit training free u learned acquired,?_⟩
  apply forall_congr'
  intro i
  exact (Quantal.gaussian_response_identifies (fun _ ↦ (σ i)^2)
    (fun _ ↦ pow_pos (positive i) 2) (learned i) (free.payoff u i)).trans
      (fit_zero_iff _ _).symm

theorem learned_quantal_iff [∀ i, Nonempty (C i)] [∀ i, LinearOrder (C i)]
    (training free : Law A C) (u : A → ((j : A) → C j) → ℝ)
    (learned : (i : A) → C i → ℝ) (σ : A → ℝ≥0) (positive : ∀ i, 0 < σ i)
    (acquired : ∀ i a b, learned i a-learned i b=
      experienced training u i a-experienced training u i b)
    (product : free.Product)
    (played : ∀ i, free.marginal i=Quantal.response (gaussianErrors (σ i)) (learned i)) :
    Quantal free u (fun i ↦ Quantal.response (gaussianErrors (σ i))) ↔
      ∀ i a b, experienced training u i a-experienced training u i b=
        free.payoff u i a-free.payoff u i b := by
  have h := experience_gaussian_fit training free u learned σ positive acquired
  rw [← h.1,← h.2]
  simp only [Quantal,product,true_and,played]

theorem opponents_probability (S : Law A C) (i : A) :
    (∑ s : Law.Opponents (C:=C) i,
      ∏ j : {j : A // j ≠ i}, S.marginal j.val (s j))=1 := by
  rw [← Fintype.prod_sum]
  simp only [(S.marginal_probability _).2,Finset.prod_const_one]

/-- A constant dominant gap is preserved against every free opponent
mixture. Conditional training can nevertheless alter it through the
baseline payoff means. -/
theorem dominant_experience (training free : Law A C)
    (u : A → ((j : A) → C j) → ℝ) (i : A) (best other : C i)
    (positive : 0 < training.marginal i best)
    (Δ : ℝ)
    (gap : ∀ s, u i (Function.update s i best)=Δ+u i (Function.update s i other)) :
    experienced training u i best-experienced training u i other=
      Δ+conditionalMean training i best (fun s ↦ u i (Function.update s i other))-
        conditionalMean training i other (fun s ↦ u i (Function.update s i other)) ∧
    free.payoff u i best-free.payoff u i other=Δ := by
  have hb := conditionalMean_congr training i best (u i)
    (fun s ↦ Δ+u i (Function.update s i other)) (by
      intro s hs
      have he : Function.update s i best=s := by
        rw [← hs]
        exact Function.update_eq_self i s
      simpa only [he] using gap s)
  have ho := conditionalMean_congr training i other (u i)
    (fun s ↦ u i (Function.update s i other)) (by
      intro s hs
      rw [← hs,Function.update_eq_self])
  refine ⟨?_,?_⟩
  · unfold experienced
    rw [hb,ho,conditionalMean_const_add training i best positive]
  · have hi (s : Law.Opponents (C:=C) i) : Law.insert i best s=
        Function.update (Law.insert i other s) i best := by
      ext j
      by_cases h : j=i
      · subst j; simp [Law.insert]
      · simp [Law.insert,h]
    have ho' (s : Law.Opponents (C:=C) i) :
        Function.update (Law.insert i other s) i other=Law.insert i other s := by
      ext j
      by_cases h : j=i
      · subst j; simp [Law.insert]
      · simp [Law.insert,h]
    unfold Law.payoff
    simp_rw [hi,gap,ho',mul_add]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,opponents_probability,one_mul]
    ring

end
end MindFormal.A630EncounterLaws
