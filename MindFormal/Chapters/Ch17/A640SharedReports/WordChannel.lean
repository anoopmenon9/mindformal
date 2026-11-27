import MindTag
import MindFormal.Tools.A640SharedReports.WordChannel
import MindFormal.Tools.A640SharedReports.Numerics
import MindFormal.Tools.A640SharedReports.Composition
import MindFormal.Tools.BinaryInformation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- KM1.10 full-word channel. P: all m conditionally independent calibrated
reports of a fair sign. H: the declared fixed flip probability. Steps: none.
C: the normalized product likelihoods, sufficient count posterior, exact
expected posterior variance and the projection identity for EVERY full-word
read. Thus the binomial sum is the attained Bayes risk, not a supplied
count-channel law; zero-mass cells contribute zero. -/
@[clause "19.28" 28]
theorem result_19_28_28_words_L642 {ρ:ℝ} (hρ:ρ∈Ico (0:ℝ) (1/2)) (m:ℕ) :
    ((∑ S:Finset (Fin m),wordPlus ρ S)=1 ∧
      (∑ S:Finset (Fin m),wordMinus ρ S)=1) ∧
    (∀ S:Finset (Fin m),
      wordPlus ρ S=(∏ i:Fin m,if i∈S then 1-ρ else ρ) ∧
      wordMinus ρ S=(∏ i:Fin m,if i∈S then ρ else 1-ρ)) ∧
    (∀ S:Finset (Fin m),wordPosterior ρ S=countPosterior ρ m S.card) ∧
    ((∑ S:Finset (Fin m),
      (wordPlus ρ S*(1-wordPosterior ρ S)^2+
        wordMinus ρ S*(-1-wordPosterior ρ S)^2)/2)=binomialVariance ρ m) ∧
    (∀ f:Finset (Fin m)→ℝ,
      (∑ S:Finset (Fin m),(wordPlus ρ S*(1-f S)^2+wordMinus ρ S*(-1-f S)^2)/2)=
        binomialVariance ρ m+
          ∑ S:Finset (Fin m),(wordPlus ρ S+wordMinus ρ S)/2*(f S-wordPosterior ρ S)^2) ∧
    binomialVariance ρ 0=1 := by
  have hr:ρ∈Icc (0:ℝ) 1:=⟨hρ.1,by linarith [hρ.2]⟩
  exact ⟨word_channel_normalized ρ m,word_likelihood_product ρ m,
    word_posterior_count ρ,word_channel_variance hr m,word_channel_projection hr m,binomial_zero ρ⟩

end
end MindFormal.A640SharedReports
