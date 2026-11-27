import MindFormal.Tools.A640SharedReports.GroupChannel
import Mathlib.Data.Finset.Powerset

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A word is the set of positive report positions. Its full conditional
likelihood is the independent product, before collecting equal counts. -/
def wordPlus (ρ:ℝ) {m:ℕ} (S:Finset (Fin m)) : ℝ := (1-ρ)^S.card*ρ^(m-S.card)
def wordMinus (ρ:ℝ) {m:ℕ} (S:Finset (Fin m)) : ℝ := ρ^S.card*(1-ρ)^(m-S.card)
def wordPosterior (ρ:ℝ) {m:ℕ} (S:Finset (Fin m)) : ℝ :=
  (wordPlus ρ S-wordMinus ρ S)/(wordPlus ρ S+wordMinus ρ S)

theorem sum_words_by_count (m:ℕ) (f:ℕ→ℝ) :
    (∑ S:Finset (Fin m),f S.card)=
      ∑ j∈Finset.range (m+1),(m.choose j:ℝ)*f j := by
  have hf:∀ S∈(Finset.univ:Finset (Finset (Fin m))),S.card∈Finset.range (m+1):=by
    intro S _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to hf (fun S ↦ f S.card)]
  apply Finset.sum_congr rfl
  intro j _
  have he:(Finset.univ.filter (fun S:Finset (Fin m) ↦ S.card=j))=
      (Finset.univ:Finset (Fin m)).powersetCard j:=by
    ext S
    simp
  rw [he]
  calc
    _ = ∑ S∈(Finset.univ:Finset (Fin m)).powersetCard j,f j := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    _ = _ := by simp [Finset.card_powersetCard]

theorem word_likelihood_product (ρ:ℝ) (m:ℕ) (S:Finset (Fin m)) :
    wordPlus ρ S=(∏ i:Fin m,if i∈S then 1-ρ else ρ) ∧
    wordMinus ρ S=(∏ i:Fin m,if i∈S then ρ else 1-ρ) := by
  have hcard:(Finset.univ.filter (fun i:Fin m ↦ i∉S)).card=m-S.card:=by
    have he:(Finset.univ.filter (fun i:Fin m ↦ i∉S))=Finset.univ \ S:=by
      ext i
      simp
    rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    simp
  simp [Finset.prod_ite,
    Finset.prod_const,hcard,wordPlus,wordMinus]

theorem word_posterior_count (ρ:ℝ) {m:ℕ} (S:Finset (Fin m)) :
    wordPosterior ρ S=countPosterior ρ m S.card := by
  have hj:S.card ≤ m:=by simpa using S.card_le_univ
  have hchoose:(m.choose S.card:ℝ)≠0:=by
    exact_mod_cast (Nat.choose_pos hj).ne'
  unfold wordPosterior countPosterior likelihoodPlus likelihoodMinus wordPlus wordMinus
  rw [show (m.choose S.card:ℝ)*(1-ρ)^S.card*ρ^(m-S.card)=
    (m.choose S.card:ℝ)*((1-ρ)^S.card*ρ^(m-S.card)) by ring]
  rw [show (m.choose S.card:ℝ)*ρ^S.card*(1-ρ)^(m-S.card)=
    (m.choose S.card:ℝ)*(ρ^S.card*(1-ρ)^(m-S.card)) by ring]
  rw [← mul_sub,← mul_add,mul_div_mul_left _ _ hchoose]

theorem word_channel_variance {ρ:ℝ} (hρ:ρ∈Set.Icc (0:ℝ) 1) (m:ℕ) :
    (∑ S:Finset (Fin m),
      (wordPlus ρ S*(1-wordPosterior ρ S)^2+
        wordMinus ρ S*(-1-wordPosterior ρ S)^2)/2)=binomialVariance ρ m := by
  simp_rw [word_posterior_count]
  unfold wordPlus wordMinus
  rw [sum_words_by_count m (fun j ↦
    ((1-ρ)^j*ρ^(m-j)*(1-countPosterior ρ m j)^2+
      ρ^j*(1-ρ)^(m-j)*(-1-countPosterior ρ m j)^2)/2)]
  rw [← binomial_variance_is_error hρ m]
  apply Finset.sum_congr rfl
  intro j _
  unfold likelihoodPlus likelihoodMinus
  ring

theorem word_channel_normalized (ρ:ℝ) (m:ℕ) :
    (∑ S:Finset (Fin m),wordPlus ρ S)=1 ∧
    (∑ S:Finset (Fin m),wordMinus ρ S)=1 := by
  unfold wordPlus wordMinus
  rw [sum_words_by_count m (fun j ↦ (1-ρ)^j*ρ^(m-j)),
    sum_words_by_count m (fun j ↦ ρ^j*(1-ρ)^(m-j))]
  constructor
  · convert (likelihood_sum ρ m).1 using 1; simp only [likelihoodPlus,mul_assoc]
  · convert (likelihood_sum ρ m).2 using 1; simp only [likelihoodMinus,mul_assoc]

/-- Projection for EVERY read of the complete report word. Counting loses
no information; execution discrepancy remains an actual nonnegative sum. -/
theorem word_channel_projection {ρ:ℝ} (hρ:ρ∈Set.Icc (0:ℝ) 1) (m:ℕ)
    (f:Finset (Fin m)→ℝ) :
    (∑ S:Finset (Fin m),(wordPlus ρ S*(1-f S)^2+wordMinus ρ S*(-1-f S)^2)/2)=
      binomialVariance ρ m+
        ∑ S:Finset (Fin m),(wordPlus ρ S+wordMinus ρ S)/2*(f S-wordPosterior ρ S)^2 := by
  have hnon (S:Finset (Fin m)):0 ≤ wordPlus ρ S ∧ 0 ≤ wordMinus ρ S:=by
    exact ⟨mul_nonneg (pow_nonneg (sub_nonneg.mpr hρ.2) _) (pow_nonneg hρ.1 _),
      mul_nonneg (pow_nonneg hρ.1 _) (pow_nonneg (sub_nonneg.mpr hρ.2) _)⟩
  have hv:(∑ S:Finset (Fin m),2*wordPlus ρ S*wordMinus ρ S/(wordPlus ρ S+wordMinus ρ S))=
      binomialVariance ρ m:=by
    rw [← word_channel_variance hρ m]
    apply Finset.sum_congr rfl
    intro S _
    exact (cell_variance (hnon S).1 (hnon S).2).symm
  rw [← hv,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  exact cell_projection (hnon S).1 (hnon S).2 (f S)

end
end MindFormal.A640SharedReports
