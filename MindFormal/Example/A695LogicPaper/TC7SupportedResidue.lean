import MindFormal.Example.OmissionTests.SmoothResidue

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set
open scoped NNReal Topology BigOperators

/-- A single smooth residue realizes every examination value and is exactly
zero outside a declared open neighborhood of those values. Its global bound
and Lipschitz constant are fixed before the physical rates and noise. -/
theorem supported_residue {C : Type*} [Fintype C] (x v : C → ℝ)
    (hx : Function.Injective x) (U : Set ℝ) (hU : IsOpen U) (hxU : ∀ i,x i∈U) :
    ∃ R : ℝ → ℝ,ContDiff ℝ (⊤ : ℕ∞) R ∧ HasCompactSupport R ∧
      (∀ i,R (x i)=v i) ∧ (∀ r,r∉U → R r=0) ∧
      (∀ r,|R r|≤∑ i,|v i|) ∧ ∃ K : ℝ≥0,LipschitzWith K R := by
  classical
  have hb (i : C) : ∃ f : ℝ → ℝ,
      tsupport f ⊆ U∩(x '' ({i}ᶜ : Set C))ᶜ ∧ HasCompactSupport f ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ range f ⊆ Icc 0 1 ∧ f (x i)=1 := by
    apply exists_contDiff_tsupport_subset
    apply (hU.inter ((Set.toFinite (x '' ({i}ᶜ : Set C))).isClosed.isOpen_compl)).mem_nhds
    refine ⟨hxU i,?_⟩
    rintro ⟨j,hj,he⟩
    exact hj (hx he)
  choose b hb hc hs hr ho using hb
  let R : ℝ → ℝ := fun y ↦ ∑ i,v i*b i y
  have hR : ContDiff ℝ (⊤ : ℕ∞) R :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hs i)
  have hC : HasCompactSupport R := by
    have he : R=∑ i,fun y ↦ v i*b i y := by
      funext y
      simp only [R,Finset.sum_apply]
    rw [he]
    exact HasCompactSupport.finset_sum (fun i _ ↦ (hc i).mul_left)
  refine ⟨R,hR,hC,?_,?_,?_,ContDiff.lipschitzWith_of_hasCompactSupport hC hR (by simp)⟩
  · intro i
    dsimp only [R]
    rw [Finset.sum_eq_single i]
    · rw [ho i,mul_one]
    · intro j _ hji
      have hz : b j (x i)=0 := by
        by_contra hn
        exact (hb j (subset_closure hn)).2 ⟨i,hji.symm,rfl⟩
      rw [hz,mul_zero]
    · simp
  · intro r hrU
    apply Finset.sum_eq_zero
    intro i _
    have hz : b i r=0 := by
      by_contra hn
      exact hrU (hb i (subset_closure hn)).1
    rw [hz,mul_zero]
  · intro r
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have h := hr i (mem_range_self r)
    rw [abs_mul,abs_of_nonneg h.1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h.2 (abs_nonneg (v i))

end
end MindFormal.A695LogicPaper.TC7
