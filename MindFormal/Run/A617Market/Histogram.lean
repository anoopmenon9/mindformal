import MindFormal.Tools.A617Market.ErgodicPointwise
import MindFormal.Run.A617Market.Marks

set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

def markFlag {K : ℕ} (ok : Option (Fin K) → Bool) (z : Option (Fin K)) : ℝ :=
  if ok z then 1 else 0

theorem histogram_ergodic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} (mark : Ω → Option (Fin K)) (hm : Measurable mark)
    (T : Ω → Ω) (hT : Ergodic T μ)
    (ha : 0 < (MarkedMass.ofLaw μ mark hm).accepted Option.isSome) :
    ∀ᵐ ω ∂μ,∀ k : Fin K,Tendsto (fun n ↦
      (∑ j ∈ Finset.range n,markFlag (fun z ↦ decide (z=some k)) (mark (T^[j] ω)))/
        (∑ j ∈ Finset.range n,markFlag Option.isSome (mark (T^[j] ω)))) atTop
      (𝓝 ((MarkedMass.ofLaw μ mark hm).mass (some k)/
        (MarkedMass.ofLaw μ mark hm).accepted Option.isSome)) := by
  have hlim (ok : Option (Fin K) → Bool) : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ birkhoffAverage ℝ T (markFlag ok ∘ mark) n ω) atTop
        (𝓝 ((MarkedMass.ofLaw μ mark hm).accepted ok)) := by
    have hf : Measurable (markFlag ok ∘ mark) :=
      (measurable_of_countable (markFlag ok)).comp hm
    have hb : ∀ ω,|markFlag ok (mark ω)| ≤ 1 := fun ω ↦ by
      dsimp [markFlag]; split_ifs <;> norm_num
    have he := ErgodicAverage.bounded_pointwise hT hf (by norm_num) hb
    simpa only [MarkedMass.ofLaw_accepted,markFlag,Function.comp_apply] using he
  have hall := ae_all_iff.mpr (fun k : Fin K ↦ hlim (fun z ↦ decide (z=some k)))
  filter_upwards [hlim Option.isSome,hall] with ω hden hnum k
  have hh := (hnum k).div hden ha.ne'
  have hm' : (MarkedMass.ofLaw μ mark hm).accepted (fun z ↦ decide (z=some k))=
      (MarkedMass.ofLaw μ mark hm).mass (some k) := by simp [MarkedMass.accepted]
  rw [hm'] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [Pi.div_apply,birkhoffAverage,birkhoffSum,smul_eq_mul,Function.comp_apply]
  exact mul_div_mul_left _ _ (inv_ne_zero hn0)

end
end MindFormal.A617Market
