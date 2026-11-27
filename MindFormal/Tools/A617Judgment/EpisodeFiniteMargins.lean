import MindFormal.Tools.A617Judgment.EpisodeBindingBounds
set_option linter.style.header false

/-! Strict finite bank margins survive sufficiently small entry errors.
The row norm estimate includes every self and reverse relation. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem finite_positive_margin {J : Type*} [Finite J] [Nonempty J]
    (f : J → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ρ < f i := by
  classical
  let := Fintype.ofFinite J
  let s := Finset.univ.image f
  have hs : s.Nonempty := Finset.univ_nonempty.image f
  let m := s.min' hs
  have hm : 0 < m := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (s.min'_mem hs)
    change 0 < s.min' hs
    rw [← hi]
    exact hf i
  refine ⟨m/2,by positivity,?_⟩
  intro i
  have hi : m ≤ f i := s.min'_le _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  linarith

omit [DecidableEq I] [Nonempty I] in
theorem approximation_row_bound (W Z : I → I → ℝ) {γ : ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hsum : ∀ i, ∑ j, W i j ≤ 1)
    (hgap : ∀ i j, |Z i j - W i j| ≤ γ)
    (hγ : (Fintype.card I : ℝ) * γ ≤ 1) (i : I) :
    ∑ j, |Z i j| ≤ 2 := by
  calc
    _ ≤ ∑ j, (W i j+γ) := Finset.sum_le_sum fun j _ ↦ by
      have ht : |Z i j| ≤ |Z i j-W i j|+|W i j| := by
        simpa only [sub_zero] using abs_sub_le (Z i j) (W i j) 0
      rw [abs_of_nonneg (hW i j)] at ht
      linarith [hgap i j]
    _ = (∑ j, W i j)+(Fintype.card I : ℝ)*γ := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ 2 := by linarith [hsum i]

theorem cornerAmplitude_lt_one {σ g t : ℝ} (hσ : 0 < σ) (hg : 0 < g) (ht : 0 < t) :
    cornerAmplitude σ g t < 1 := by
  have hd : 1 < 1+σ*t := by linarith [mul_pos hσ ht]
  have hi : (1+σ*t)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hd
  dsimp only [cornerAmplitude]
  linarith

theorem bindingRow_mono_amplitude (G : Generator I) (d : I → ℝ)
    (hdpos : ∀ i, 0 < d i) {rate A B : ℝ} (hrate : 0 < rate) (hAB : A ≤ B) (i j : I) :
    bindingRow G d A rate i j ≤ bindingRow G d B rate i j := by
  unfold bindingRow
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB (hdpos j).le)
      (G.resolvent_nonneg hrate j i)) (hdpos i).le

end
end MindFormal.A617Judgment.Episodes
