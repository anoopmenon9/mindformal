import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Module Submodule Set
open scoped BigOperators

variable {A C : Type*} [Fintype A] [Fintype C] {R : A → Type*} [∀ a,Finite (R a)]

def stackedPrincipal (p : A → C → ℝ) (χ : (a : A) → R a → ℝ) :
    Matrix ((a : A) × R a) C ℝ := fun r j ↦ χ r.1 r.2*p r.1 j

theorem stackedPrincipal_rank (p : A → C → ℝ) (χ : (a : A) → R a → ℝ) :
    (stackedPrincipal p χ).rank ≤ finrank ℝ (span ℝ (range p)) ∧
      finrank ℝ (span ℝ (range p)) ≤ Fintype.card A := by
  constructor
  · rw [Matrix.rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact smul_mem _ (χ r.1 r.2) (subset_span (mem_range_self r.1))
  · exact finrank_range_le_card p

omit [Fintype A] [(a : A) → Finite (R a)] in
theorem stackedPrincipal_one_direction (p : A → C → ℝ)
    (χ : (a : A) → R a → ℝ) (v : C → ℝ) (scale : A → ℝ)
    (hp : ∀ a,p a=scale a • v) : (stackedPrincipal p χ).rank ≤ 1 := by
  have he : stackedPrincipal p χ=Matrix.vecMulVec (fun r ↦ χ r.1 r.2*scale r.1) v := by
    funext r j
    simp only [stackedPrincipal,hp,Pi.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
    ring
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

theorem stackedPrincipal_independent (p : A → C → ℝ)
    (χ : (a : A) → R a → ℝ) (hp : LinearIndependent ℝ p)
    (hχ : ∀ a,∃ r,χ a r ≠ 0) : (stackedPrincipal p χ).rank=Fintype.card A := by
  have he : span ℝ (range (stackedPrincipal p χ).row)=span ℝ (range p) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨r,rfl⟩
      exact smul_mem _ (χ r.1 r.2) (subset_span (mem_range_self r.1))
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      obtain ⟨r,hr⟩ := hχ a
      have hm := smul_mem (span ℝ (range (stackedPrincipal p χ).row))
        (χ a r)⁻¹ (subset_span (mem_range_self (⟨a,r⟩ : (a : A) × R a)))
      have hs : (χ a r)⁻¹ • (stackedPrincipal p χ).row ⟨a,r⟩=p a := by
        funext j
        change (χ a r)⁻¹*(χ a r*p a j)=p a j
        field_simp
      exact hs ▸ hm
  rw [Matrix.rank_eq_finrank_span_row,he]
  exact finrank_span_eq_card hp

end
end MindFormal.A641Awareness
