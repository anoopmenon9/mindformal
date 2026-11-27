import MindFormal.Tools.A617Judgment.EpisodeRowSubtraction
set_option linter.style.header false

/-! The deterministic comparison stage of NC1. Primitive centered-prefix
estimates are combined with local coefficient errors and the original driver. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators
variable {I : Type*} [Fintype I]

theorem row_acquisition_comparison {T m L D JF JA b : ℝ}
    (hT : 0 ≤ T) (hm : 0 ≤ m) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hJF : 0 ≤ JF) (hJA : 0 ≤ JA) (hb : 0 ≤ b)
    (w v n f F : ℝ → I → ℝ) (fbar : I → ℝ)
    (M A : ℝ → Matrix I I ℝ) (Mbar : Matrix I I ℝ)
    (hwc : Continuous w) (hvc : Continuous v)
    (hw : ∀ t ∈ Icc 0 T, w t = m • (∫ s in 0..t, f s - M s *ᵥ w s) + n t)
    (hv : ∀ t ∈ Icc 0 T, v t = m • (∫ s in 0..t, fbar - Mbar *ᵥ v s))
    (hiw : IntervalIntegrable (fun s ↦ f s - M s *ᵥ w s) volume 0 T)
    (hiv : IntervalIntegrable (fun s ↦ fbar - Mbar *ᵥ v s) volume 0 T)
    (hid : IntervalIntegrable (fun s ↦ f s - F s - (M s - A s) *ᵥ v s) volume 0 T)
    (hic : IntervalIntegrable (fun s ↦ F s - fbar) volume 0 T)
    (hia : IntervalIntegrable (fun s ↦ (A s - Mbar) *ᵥ v s) volume 0 T)
    (hie : IntervalIntegrable (fun s ↦ M s *ᵥ (w s - v s)) volume 0 T)
    (hrow : ∀ s ∈ Icc 0 T, ∀ i, (∑ j, |M s i j|) ≤ L)
    (hlocal : ∀ t ∈ Icc 0 T,
      ‖∫ s in 0..t, f s - F s - (M s - A s) *ᵥ v s‖ ≤ t * D)
    (hforce : ∀ t ∈ Icc 0 T, ‖∫ s in 0..t, F s - fbar‖ ≤ JF)
    (hmatrix : ∀ t ∈ Icc 0 T, ‖∫ s in 0..t, (A s - Mbar) *ᵥ v s‖ ≤ JA)
    (hnoise : ∀ t ∈ Icc 0 T, ‖n t‖ ≤ b) :
    ∀ t ∈ Icc 0 T,
      ‖w t-v t‖ ≤ (m*T*D+m*(JF+JA)+b)*Real.exp ((m*L)*t) := by
  let g : ℝ → I → ℝ := fun t ↦
    m • (∫ s in 0..t, f s - F s - (M s - A s) *ᵥ v s) +
      m • (∫ s in 0..t, F s - fbar) -
      m • (∫ s in 0..t, (A s - Mbar) *ᵥ v s) + n t
  have hB : 0 ≤ m*T*D+m*(JF+JA)+b := by positivity
  have hp : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ m*T*D+m*(JF+JA)+b := by
    intro t ht
    calc
      _ ≤ ‖m • (∫ s in 0..t, f s - F s - (M s - A s) *ᵥ v s)‖ +
          ‖m • (∫ s in 0..t, F s - fbar)‖ +
          ‖m • (∫ s in 0..t, (A s - Mbar) *ᵥ v s)‖ + ‖n t‖ := by
        apply (norm_add_le _ _).trans
        exact add_le_add ((norm_sub_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl
      _ = m*‖∫ s in 0..t, f s - F s - (M s - A s) *ᵥ v s‖ +
          m*‖∫ s in 0..t, F s - fbar‖ +
          m*‖∫ s in 0..t, (A s - Mbar) *ᵥ v s‖ + ‖n t‖ := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm]
      _ ≤ m*(t * D)+m*JF+m*JA+b := by
        gcongr
        · exact hlocal t ht
        · exact hforce t ht
        · exact hmatrix t ht
        · exact hnoise t ht
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hm hD)]
  apply row_prefix_comparison hB hm hL (fun t ↦ w t-v t) (hwc.sub hvc) g M hie hrow hp
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl ht.2
  exact row_subtraction_integral w v n f F fbar M A Mbar (hw t ht) (hv t ht)
    (hiw.mono_set hsub) (hiv.mono_set hsub) (hid.mono_set hsub) (hic.mono_set hsub)
    (hia.mono_set hsub) (hie.mono_set hsub)

end
end MindFormal.A617Judgment
