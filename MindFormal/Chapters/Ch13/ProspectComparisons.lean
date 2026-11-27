import MindFormal.Chapters.Ch13.ProspectExposure
import MindFormal.Chapters.Ch13.Utility
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.Prospect
noncomputable section
open Set
open scoped BigOperators

/-- A certainty premium has a pure payoff-times-weight form precisely when
it factors with the same payoff code at every tested stake and description. -/
theorem certainty_factorization {K : Type*} (V w bonus : K → ℝ) :
    (∃ w' : K → ℝ, (∀ k l, w k = w l → w' k = w' l) ∧
      ∀ k, w k*V k+bonus k=w' k*V k) ↔
    ∃ correction : K → ℝ, (∀ k l, w k=w l → correction k=correction l) ∧
      ∀ k, bonus k=correction k*V k := by
  constructor
  · rintro ⟨w',hw,h⟩
    exact ⟨fun k ↦ w' k-w k, fun k l hkl ↦ by dsimp; rw [hw k l hkl,hkl],
      fun k ↦ by dsimp; rw [sub_mul]; linarith [h k]⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨fun k ↦ w k+c k,fun k l hkl ↦ by dsimp; rw [hkl,hc k l hkl],
      fun k ↦ by dsimp; rw [h k]; ring⟩

/-- A common irrelevant offset may be removed; every remaining description
premium must factor with the same payoff and probability code across tests. -/
theorem certainty_split {K P : Type*} (key : K → P)
    (V bonus : K → ℝ) (w : P → ℝ) :
    (∃ (offset : ℝ) (w' : P → ℝ),
      ∀ k, w (key k)*V k+bonus k=offset+w' (key k)*V k) ↔
    ∃ (offset : ℝ) (correction : P → ℝ),
      ∀ k, bonus k=offset+correction (key k)*V k := by
  constructor
  · rintro ⟨offset,w',h⟩
    exact ⟨offset,fun p ↦ w' p-w p,
      fun k ↦ by dsimp; rw [sub_mul]; linarith [h k]⟩
  · rintro ⟨offset,c,h⟩
    exact ⟨offset,fun p ↦ w p+c p,
      fun k ↦ by dsimp; rw [h k]; ring⟩

/-- The proof's changing-stake argument for a fixed positive certainty premium. -/
theorem fixed_premium_not_common_weight {v₁ v₂ w premium : ℝ}
    (hp : 0 < premium) (hv : v₁ ≠ v₂) :
    ¬ ∃ w', w*v₁+premium=w'*v₁ ∧ w*v₂+premium=w'*v₂ := by
  rintro ⟨w',h₁,h₂⟩
  have he : (w'-w)*(v₁-v₂)=0 := by nlinarith
  have hw : w'=w := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hv))
  subst w'
  linarith

/-- Paragraph 7's framing score tests, retaining both probability weights.
Multiplying every loss magnitude by one positive factor cancels. -/
theorem framing_tests (G L : ℝ → ℝ) (wg wl N c : ℝ) (hc : 0 < c) :
    (wg*G N < G (N/3) ↔ G (N/3)>wg*G N) ∧
    (-L (2*N/3) < -(wl*L N) ↔ wl*L N<L (2*N/3)) ∧
    (wl*(c*L N)<c*L (2*N/3) ↔ wl*L N<L (2*N/3)) := by
  exact ⟨Iff.rfl, by constructor <;> intro hh <;> linarith, by
    rw [← mul_assoc, mul_comm wl c, mul_assoc, mul_lt_mul_iff_right₀ hc]⟩

/-- The four distinct score tests, with the loss score's negative sign. -/
theorem fourfold_tests {G L : ℝ → ℝ} {p h wg wl : ℝ}
    (hG : 0 < G h) (hL : 0 < L h) :
    (G (p*h)<wg*G h ↔ G (p*h)/G h<wg) ∧
    (wg*G h<G (p*h) ↔ wg<G (p*h)/G h) ∧
    (-(wl*L h)< -L (p*h) ↔ L (p*h)/L h<wl) ∧
    (-L (p*h)< -(wl*L h) ↔ wl<L (p*h)/L h) := by
  refine ⟨(div_lt_iff₀ hG).symm, (lt_div_iff₀ hG).symm, ?_, ?_⟩
  · rw [div_lt_iff₀ hL]; constructor <;> intro hh <;> linarith
  · rw [lt_div_iff₀ hL]; constructor <;> intro hh <;> linarith

/-- PT1.5's curvature threshold is strictly above raw probability. -/
theorem curvature_threshold {A P D p h : ℝ} (hA : 0 < A) (hP : 0 < P)
    (hD : 0 < D) (hp : p ∈ Ioo 0 1) (hh : 0 < h) :
    branch A P D (p*h)/branch A P D h=p*(P+D*h)/(P+D*p*h) ∧
    p<p*(P+D*h)/(P+D*p*h) := by
  have hd : 0 < P+D*p*h := add_pos hP (mul_pos (mul_pos hD hp.1) hh)
  constructor
  · dsimp [branch]
    field_simp [hA.ne',hh.ne']
  · apply (lt_div_iff₀ hd).mpr
    nlinarith [mul_pos (mul_pos (mul_pos hD hp.1) hh) (sub_pos.mpr hp.2)]

/-- The source's exact joint region for the fourfold and framing tests.
These are scalar inequalities, not a constructed experiment or empirical fit. -/
theorem paragraph_seven_numbers :
    weight 1 (1/2) (1/10) (1/10)=247/1270 ∧
    weight 1 (1/2) (1/10) (9/10)=1023/1270 ∧
    (2:ℝ)/11 < weight 1 (1/2) (1/10) (1/10) ∧
    weight 1 (1/2) (1/10) (9/10)<18/19 ∧
    weight 1 (1/2) (1/10) (1/3)=11/27 ∧
    weight 1 (1/2) (1/10) (2/3)=16/27 ∧
    weight 1 (1/2) (1/10) (1/3)<1/2 ∧
    weight 1 (1/2) (1/10) (2/3)<4/5 := by
  norm_num [weight,weightDenom]

end
end MindFormal.Prospect
