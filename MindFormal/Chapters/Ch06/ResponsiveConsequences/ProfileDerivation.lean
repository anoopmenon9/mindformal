import MindFormal.Chapters.Ch06.ResponsiveConsequences.GlobalClocks
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory

/-- SR5: integrate the complete proportional-rate hold. The affine
profile is a conclusion, not a substitute for the rate hypothesis. -/
theorem affine_of_rate {G : ℝ → ℝ} {a b γ : ℝ} (hab : a ≤ b)
    (ac : AbsolutelyContinuousOnInterval G a b)
    (rate : ∀ᵐ t, t ∈ Icc a b → deriv G t=γ) :
    ∀ t ∈ Icc a b, G t=G a+γ*(t-a) := by
  intro t ht
  have sub := ac.mono (by
    rw [uIcc_of_le ht.1,uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl ht.2)
  have hi : (∫ z in a..t, deriv G z)=∫ _ in a..t, γ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [rate] with z hz hmem
    have hzt := uIoc_subset_uIcc hmem
    rw [uIcc_of_le ht.1] at hzt
    exact hz ⟨hzt.1,hzt.2.trans ht.2⟩
  have ftc := sub.integral_deriv_eq_sub
  rw [hi,intervalIntegral.integral_const,smul_eq_mul] at ftc
  linarith

/-- SR5's finite loss and strict-return calculations with the complete
affine profiles derived from their AC proportional-rate holds. Available
reads and actual event values are retained; each next event's jump is the
actual entering value minus the departing continuous endpoint. -/
theorem clocks_from_rates {ι : Type*} (segments : Finset ℕ)
    (reads : ℕ → Finset ι) (a b : ℕ → ℝ) (γ : ℕ → ι → ℝ) (H : ℝ)
    (S : ι → ℝ → ℝ) (G : ℕ → ι → ℝ → ℝ) (available : ℝ → Finset ι)
    (contained : ∀ k ∈ segments, 0 ≤ a k ∧ b k ≤ H)
    (nonempty : ∀ k ∈ segments, a k < b k)
    (cover : ∀ t ∈ Ico (0:ℝ) H, ∃ k ∈ segments, t ∈ Ico (a k) (b k))
    (hold : ∀ k ∈ segments, ∀ i ∈ reads k,
      AbsolutelyContinuousOnInterval (G k i) (a k) (b k) ∧
      (∀ᵐ t, t ∈ Icc (a k) (b k) → deriv (G k i) t=γ k i))
    (agree : ∀ k ∈ segments, ∀ t ∈ Ico (a k) (b k),
      available t=reads k ∧ ∀ i ∈ reads k, S i t=G k i t) :
    let L := fun k i ↦ G k i (a k)
    (∀ k ∈ segments, ∀ i ∈ reads k, ∀ t ∈ Icc (a k) (b k),
      G k i t=L k i+γ k i*(t-a k)) ∧
    (∀ k ∈ segments, ∀ i ∈ reads k,
      S i (b k)=L k i+γ k i*(b k-a k)+(S i (b k)-G k i (b k))) ∧
    type_of% (explicit_loss segments reads a b L γ H S available contained cover
      (by
        intro k hk t ht
        refine ⟨(agree k hk t ht).1,?_⟩
        intro i hi
        exact ((agree k hk t ht).2 i hi).trans
          (affine_of_rate (nonempty k hk).le (hold k hk i hi).1
            (hold k hk i hi).2 t ⟨ht.1,ht.2.le⟩))) ∧
    type_of% (explicit_return segments reads a b L γ H S available contained cover
      (by
        intro k hk t ht
        refine ⟨(agree k hk t ht).1,?_⟩
        intro i hi
        exact ((agree k hk t ht).2 i hi).trans
          (affine_of_rate (nonempty k hk).le (hold k hk i hi).1
            (hold k hk i hi).2 t ⟨ht.1,ht.2.le⟩))) := by
  intro L
  have profile (k) (hk : k ∈ segments) (i) (hi : i ∈ reads k) :=
    affine_of_rate (nonempty k hk).le (hold k hk i hi).1 (hold k hk i hi).2
  have actual : ∀ k ∈ segments, ∀ t ∈ Ico (a k) (b k),
      available t=reads k ∧ ∀ i ∈ reads k, S i t=L k i+γ k i*(t-a k) := by
    intro k hk t ht
    exact ⟨(agree k hk t ht).1,fun i hi ↦
      ((agree k hk t ht).2 i hi).trans (profile k hk i hi t ⟨ht.1,ht.2.le⟩)⟩
  refine ⟨profile,?_,explicit_loss segments reads a b L γ H S available contained cover actual,
    explicit_return segments reads a b L γ H S available contained cover actual⟩
  intro k hk i hi
  have he := profile k hk i hi (b k) ⟨(nonempty k hk).le,le_rfl⟩
  change G k i (b k)=L k i+γ k i*(b k-a k) at he
  linarith

end
end MindFormal.ResponsiveConsequences
