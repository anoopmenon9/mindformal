import MindFormal.Equations.ComparisonLoad
set_option linter.style.header false

/-! The NC1 sharper pool floor, before a relation-cap exit. -/
namespace MindFormal.A617Judgment
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I]

theorem target_lower_pool_bound {σ g D δ : ℝ} (hσ : 0 < σ)
    (hD : 0 < D) (hδ : 0 ≤ δ) (Z Zbar : I → ℝ)
    (hZ : ∀ i, 0 ≤ Z i) (hbar : ∀ i, 0 ≤ Zbar i)
    (he : ∀ i, |Z i - Zbar i| ≤ δ)
    (hfloor : D ≤ comparisonPool σ Zbar (fun _ ↦ δ)) (i : I) :
    |normalizedTarget σ g Z i - normalizedTarget σ g Zbar i| ≤
      ((Fintype.card I : ℝ)+1)*δ/D := by
  have hpl := comparisonPool_pos hσ Zbar (fun _ ↦ δ)
  have hp := pool_pos σ Zbar hσ hbar
  have hshare : Zbar i / pool σ Zbar ≤ 1 := by
    apply (div_le_one hp).2
    have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hbar j)
      (Finset.mem_univ i)
    dsimp only [pool]
    linarith
  have hs : (∑ _j : I, δ) = (Fintype.card I : ℝ)*δ := by simp
  have hn : δ+Zbar i / pool σ Zbar*(∑ _j : I, δ) ≤
      ((Fintype.card I : ℝ)+1)*δ := by
    rw [hs]
    have hh := mul_le_mul_of_nonneg_right hshare
      (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) hδ)
    nlinarith
  refine (comparison_target_bound hσ Z Zbar (fun _ ↦ δ) hZ hbar he i).trans ?_
  exact (div_le_div_of_nonneg_right hn hpl.le).trans
    (div_le_div_of_nonneg_left (by positivity) hD hfloor)

variable [DecidableEq I]

theorem one_port_comparison_floor {σ U δ : ℝ} (e : I) :
    σ+U-δ ≤ comparisonPool σ (Pi.single e U) (fun _ ↦ δ) := by
  have hs : max (U-δ) 0 ≤ ∑ j : I, max ((Pi.single e U : I → ℝ) j-δ) 0 := by
    simpa only [Pi.single_eq_same] using
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦
        le_max_right ((Pi.single e U : I → ℝ) j-δ) 0) (Finset.mem_univ e))
  dsimp only [comparisonPool]
  linarith [le_max_left (U-δ) 0]

end
end MindFormal.A617Judgment
