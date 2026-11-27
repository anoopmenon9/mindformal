import MindFormal.Tools.A617Judgment.EpisodeRevealingTable
import Mathlib.Probability.ProbabilityMassFunction.Constructions
set_option linter.style.header false

/-! A finite probability law for the physical case, its E feature and a
fair independent report selector. F is the actual outcome coordinate. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {G : Type*} [Fintype G] [Nonempty G]
local instance : DecidableEq (G ⊕ G) := Classical.decEq _

def revealingCaseMass (P : G → G → ℝ) (p : G × G × Bool) : ℝ :=
  P p.1 p.2.1/(2*(Fintype.card G : ℝ))

theorem revealingCaseMass_nonneg (P : G → G → ℝ) (hp : ∀ e h, 0 ≤ P e h)
    (p : G × G × Bool) : 0 ≤ revealingCaseMass P p := by
  exact div_nonneg (hp _ _) (by positivity)

theorem revealingCaseMass_sum (P : G → G → ℝ) (hrows : ∀ e, ∑ h, P e h = 1) :
    ∑ p, revealingCaseMass P p=1 := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (Fintype.card G))
  simp only [Fintype.sum_prod_type,revealingCaseMass,Fintype.sum_bool]
  have hh (e h : G) : P e h/(2*(Fintype.card G : ℝ))+
      P e h/(2*(Fintype.card G : ℝ))=P e h/(Fintype.card G : ℝ) := by ring
  simp_rw [hh,← Finset.sum_div,hrows]
  simp [hn]

def revealingCaseLaw (P : G → G → ℝ) (hp : ∀ e h, 0 ≤ P e h)
    (hrows : ∀ e, ∑ h, P e h = 1) : PMF (G × G × Bool) :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal (revealingCaseMass P p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ revealingCaseMass_nonneg P hp p),
      revealingCaseMass_sum P hrows,ENNReal.ofReal_one])

theorem revealingCaseLaw_atom (P : G → G → ℝ) (hp : ∀ e h, 0 ≤ P e h)
    (hrows : ∀ e, ∑ h, P e h = 1) (p : G × G × Bool) :
    (revealingCaseLaw P hp hrows p).toReal = revealingCaseMass P p := by
  exact ENNReal.toReal_ofReal (revealingCaseMass_nonneg P hp p)

def revealingReport (p : G × G × Bool) : G ⊕ G :=
  if p.2.2 then .inl p.1 else .inr p.2.1

omit [Nonempty G] in
theorem revealing_selector_independent (P : G → G → ℝ) (e h : G) (k : Bool) :
    revealingCaseMass P (e,h,k)=(P e h/(Fintype.card G : ℝ))*(1/2) := by
  dsimp [revealingCaseMass]
  ring

omit [Nonempty G] in
theorem revealing_outcome_uniform (P : G → G → ℝ) (hcols : ∀ h, ∑ e, P e h = 1)
    (h : G) : (∑ e : G, ∑ k : Bool, revealingCaseMass P (e,h,k))=
      1/(Fintype.card G : ℝ) := by
  simp only [Fintype.sum_bool,revealingCaseMass,Finset.sum_add_distrib,
    ← Finset.sum_div,hcols]
  ring

omit [Nonempty G] in
theorem revealing_report_joint (P : G → G → ℝ) (hcols : ∀ h, ∑ e, P e h = 1)
    (a : G ⊕ G) (h : G) :
    (∑ p : G × G × Bool,
      if revealingReport p=a ∧ p.2.1=h then revealingCaseMass P p else 0)=
      (1/(2*(Fintype.card G : ℝ)))*revealingPosterior P a h := by
  cases a with
  | inl e =>
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,revealingReport,
      Bool.false_eq_true,↓reduceIte,Sum.inr_ne_inl,Sum.inl.injEq,false_and,
      add_zero,revealingCaseMass,revealingPosterior]
    have hi (x : G) :
        (∑ y : G, if x=e ∧ y=h then P x y/(2*(Fintype.card G : ℝ)) else 0)=
          if x=e then P x h/(2*(Fintype.card G : ℝ)) else 0 := by
      by_cases hx : x=e
      · simp only [hx,true_and,ite_true]
        exact Fintype.sum_ite_eq' h (fun y ↦ P e y/(2*(Fintype.card G : ℝ)))
      · simp [hx]
    simp_rw [hi]
    rw [Fintype.sum_ite_eq']
    ring
  | inr j =>
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,revealingReport,
      Bool.false_eq_true,↓reduceIte,Sum.inr.injEq,Sum.inl_ne_inr,
      false_and,zero_add,revealingCaseMass,revealingPosterior]
    by_cases hj : h=j
    · subst j
      simp only [and_self,ite_true]
      have hi (x : G) : (∑ y : G, if y=h then P x y/(2*(Fintype.card G : ℝ)) else 0)=
          P x h/(2*(Fintype.card G : ℝ)) :=
        Fintype.sum_ite_eq' h (fun y ↦ P x y/(2*(Fintype.card G : ℝ)))
      simp_rw [hi]
      rw [← Finset.sum_div,hcols]
      ring
    · have he : ∀ x : G, ¬ (x=j ∧ x=h) := by grind
      simp [he,hj]

end
end MindFormal.A617Judgment.Episodes
