import MindFormal.Tools.CompanionTransactions.FiniteClasses

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set
open scoped ENNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {Q : Type*} [Fintype Q]

theorem finite_sum_terms_eq {f g : Q → ℝ≥0∞}
    (h : ∀ y, f y ≤ g y) (hg : ∀ y, g y ≠ ∞) (he : ∑ y, f y = ∑ y, g y) :
    ∀ y, f y = g y := by
  have hf : ∀ y, f y ≠ ∞ := fun y ↦ ne_top_of_le_ne_top (hg y) (h y)
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_sum (fun y _ ↦ hf y), ENNReal.toReal_sum (fun y _ ↦ hg y)] at hr
  intro y
  exact (ENNReal.toReal_eq_toReal_iff' (hf y) (hg y)).mp
    ((Finset.sum_eq_sum_iff_of_le (fun z _ ↦ ENNReal.toReal_mono (hg z) (h z))).mp hr
      y (Finset.mem_univ _))

theorem stochastic_entry_finite (P : Q → Q → ℝ≥0∞)
    (stochastic : ∀ x, ∑ y, P x y = 1) (x y : Q) : P x y ≠ ∞ := by
  have hle : P x y ≤ 1 := by
    rw [← stochastic x]
    exact Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ y)
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

theorem harmonic_one_successor (P : Q → Q → ℝ≥0∞)
    (stochastic : ∀ x, ∑ y, P x y = 1) (f : Q → ℝ≥0∞)
    (bound : ∀ x, f x ≤ 1) (harmonic : ∀ x, finiteStep P f x = f x)
    {x y : Q} (hx : f x = 1) (edge : 0 < P x y) : f y = 1 := by
  have hs : (∑ z, P x z * f z) = ∑ z, P x z := by
    rw [← finiteStep, harmonic, hx, stochastic]
  have ht := finite_sum_terms_eq (fun z ↦ by
    simpa only [mul_one] using
      mul_le_mul (le_refl (P x z)) (bound z) zero_le zero_le)
    (stochastic_entry_finite P stochastic x) hs y
  exact (ENNReal.mul_right_inj (ne_of_gt edge)
    (stochastic_entry_finite P stochastic x y)).mp (by simpa only [mul_one] using ht)

theorem harmonic_one_path (P : Q → Q → ℝ≥0∞)
    (stochastic : ∀ x, ∑ y, P x y = 1) (f : Q → ℝ≥0∞)
    (bound : ∀ x, f x ≤ 1) (harmonic : ∀ x, finiteStep P f x = f x)
    {x y : Q} {n : ℕ} (hx : f x = 1) (path : supportPath P n x y) : f y = 1 := by
  induction n generalizing x with
  | zero => exact (show x = y from path) ▸ hx
  | succ n ih =>
    obtain ⟨z, hz, ht⟩ := path
    exact ih (harmonic_one_successor P stochastic f bound harmonic hx hz) ht

theorem harmonic_min_successor (P : Q → Q → ℝ≥0∞)
    (stochastic : ∀ x, ∑ y, P x y = 1) (f : Q → ℝ≥0∞)
    (bound : ∀ x, f x ≤ 1) (harmonic : ∀ x, finiteStep P f x = f x)
    {x y : Q} (edge : 0 < P x y)
    (minimal : ∀ z, 0 < P x z → f x ≤ f z) : f y = f x := by
  have hs : (∑ z, P x z * f x) = ∑ z, P x z * f z := by
    rw [← Finset.sum_mul, stochastic, one_mul, ← finiteStep, harmonic]
  have ht := finite_sum_terms_eq (fun z ↦ by
    by_cases hz : P x z = 0
    · simp [hz]
    · exact mul_le_mul le_rfl (minimal z (pos_iff_ne_zero.mpr hz)) zero_le zero_le)
    (fun z ↦ ENNReal.mul_ne_top (stochastic_entry_finite P stochastic x z)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (bound z))) hs y
  exact ((ENNReal.mul_right_inj (ne_of_gt edge)
    (stochastic_entry_finite P stochastic x y)).mp ht).symm

/-- The harmonic minimum on the finite reachable set is a closed set.
Taking a minimal closed subset produces an actual recurrent class. -/
theorem harmonic_min_class (P : Q → Q → ℝ≥0∞)
    (stochastic : ∀ x, ∑ y, P x y = 1) (f : Q → ℝ≥0∞)
    (bound : ∀ x, f x ≤ 1) (harmonic : ∀ x, finiteStep P f x = f x) (x : Q) :
    ∃ C : Finset Q, ClosedRecurrentClass P C ∧
      (C : Set Q) ⊆ reachable P x ∧ ∀ y ∈ C, f y ≤ f x := by
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image (reachable P x) f
    (Set.toFinite _) ⟨x, reachable_self P x⟩
  let B : Finset Q := Finset.univ.filter (fun y ↦ y ∈ reachable P x ∧ f y = f z)
  have hB : B.Nonempty := ⟨z, by simp [B, hz]⟩
  have hclosed : SupportClosed P (B : Set Q) := by
    intro y hy w he
    obtain ⟨hyr, hyf⟩ := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, reachable_closed P x y hyr w he, ?_⟩
    exact (harmonic_min_successor P stochastic f bound harmonic he (by
      intro u hu
      rw [hyf]
      exact hmin u (reachable_closed P x y hyr u hu))).trans hyf
  obtain ⟨C, hsub, hC⟩ := exists_closed_class P B hB hclosed
  refine ⟨C, hC, ?_, ?_⟩
  · intro y hy
    exact (Finset.mem_filter.mp (hsub hy)).2.1
  · intro y hy
    rw [(Finset.mem_filter.mp (hsub hy)).2.2]
    exact hmin x (reachable_self P x)

/-- Probability one is decided by the closed recurrent classes reachable
from the initial state. A competing absorbing mark is a nonaccepting class. -/
theorem hitLimit_one_iff_classes (P : Q → Q → ℝ≥0∞)
    (stochastic : ∀ x, ∑ y, P x y = 1) (A : Set Q) (closed : SupportClosed P A)
    (x : Q) : hitLimit P A x = 1 ↔
      ∀ C : Finset Q, ClosedRecurrentClass P C →
        (∃ y ∈ C, y ∈ reachable P x) → (C : Set Q) ⊆ A := by
  constructor
  · intro hx C hC hreach
    by_contra hn
    have hd := closed_class_disjoint P closed hC hn
    obtain ⟨y, hy, n, hn⟩ := hreach
    have hz := hitLimit_zero_of_closed P A (C : Set Q) hC.2.1 hd hy
    have ho := harmonic_one_path P stochastic (hitLimit P A)
      (hitLimit_le_one P stochastic A) (hitLimit_harmonic P stochastic A closed) hx hn
    exact zero_ne_one (hz.symm.trans ho)
  · intro hall
    obtain ⟨C, hC, hreach, hmin⟩ := harmonic_min_class P stochastic (hitLimit P A)
      (hitLimit_le_one P stochastic A) (hitLimit_harmonic P stochastic A closed) x
    obtain ⟨y, hy⟩ := hC.1
    have hA := hall C hC ⟨y, hy, hreach hy⟩
    apply le_antisymm (hitLimit_le_one P stochastic A x)
    rw [← hitLimit_on_accept P stochastic A (hA hy)]
    exact hmin y hy

end
end MindFormal.CompanionTransactions
