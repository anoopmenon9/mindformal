import MindFormal.Tools.A630EncounterLaws.GaussianMaximum
import MindFormal.Tools.A640Standards.HistoryRegret

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory FiniteDecision A640Standards
open scoped BigOperators NNReal

variable {C : Type*} [Fintype C] [Nonempty C] [LinearOrder C]
attribute [local instance] Classical.propDecidable

omit [LinearOrder C] in
/-- The half-range fit controls every payoff contrast, without requiring
matching absolute levels. -/
theorem fit_contrast (learned actual : C → ℝ) (a b : C) :
    actual a-actual b ≤ learned a-learned b+2*fit learned actual := by
  have hl := lower_le (learned-actual) a
  have hu := le_upper (learned-actual) b
  dsimp only [Pi.sub_apply] at hl hu
  unfold fit
  linarith

/-- Integrating the maximizing inequality pays two fits and the derived
Gaussian maximum price. The winner is constructed from the noisy scores;
its optimality and regret bound are not additional inputs. -/
theorem subgaussian_regret {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [MeasurableSpace C] [MeasurableSingletonClass C]
    (X : C → Ω → ℝ) (hm : ∀ a, Measurable (X a))
    {σ : ℝ≥0} (hs : 0 < σ) (sg : ∀ a, HasSubgaussianMGF (X a) (σ^2) μ)
    (centered : ∀ a, (∫ ω, X a ω ∂μ)=0) (learned actual : C → ℝ) :
    upper actual-mean (choiceMass μ
      (fun ω ↦ Quantal.winner (fun a ↦ learned a+X a ω))) actual ≤
      2*fit learned actual+(σ:ℝ)*Real.sqrt (2*Real.log (Fintype.card C)) := by
  let chosen := fun ω ↦ Quantal.winner (fun a ↦ learned a+X a ω)
  have hc : Measurable chosen := (Quantal.winner_measurable learned).comp
    (Measurable.of_eval hm)
  have hchosen := chosen_integrable μ chosen hc actual
  have hmax := integrable_upper X hm (fun a ↦ (sg a).integrable)
  let a := Quantal.winner actual
  have point (ω : Ω) : actual a-actual (chosen ω) ≤
      2*fit learned actual+upper (fun b ↦ X b ω)-X a ω := by
    have hw := Quantal.winner_max (fun b ↦ learned b+X b ω) a
    have hf := fit_contrast learned actual a (chosen ω)
    have hx := le_upper (fun b ↦ X b ω) (chosen ω)
    change learned a+X a ω ≤ learned (chosen ω)+X (chosen ω) ω at hw
    linarith
  have hi := integral_mono ((integrable_const (actual a)).sub hchosen)
    (((integrable_const (2*fit learned actual)).add hmax).sub (sg a).integrable) point
  change (∫ ω, actual a-actual (chosen ω) ∂μ) ≤
    (∫ ω, 2*fit learned actual+upper (fun b ↦ X b ω)-X a ω ∂μ) at hi
  have hr := integral_sub ((integrable_const (2*fit learned actual)).add hmax)
    (sg a).integrable
  have ha := integral_add (integrable_const (2*fit learned actual)) hmax
  simp only [Pi.add_apply] at hr ha
  rw [integral_sub (integrable_const (actual a)) hchosen,hr,ha,
    integral_const,integral_const,probReal_univ,one_smul,one_smul,
    centered a,sub_zero,choice_integral μ chosen hc actual] at hi
  rw [upper_winner]
  exact hi.trans (add_le_add le_rfl (subgaussian_maximum X hm hs sg centered))

/-- Independent errors in actual payoff units, with the fixed positive
Gaussian scale used by the comparison. -/
def gaussianErrors (σ : ℝ≥0) : Measure (C → ℝ) :=
  Measure.pi (fun _ ↦ gaussianReal 0 (σ^2))

instance gaussianErrors_probability (σ : ℝ≥0) :
    IsProbabilityMeasure (gaussianErrors (C:=C) σ) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _ : C ↦ gaussianReal 0 (σ^2))))

omit [Nonempty C] [LinearOrder C] in
theorem gaussian_coordinate (σ : ℝ≥0) (a : C) :
    HasLaw (fun e : C → ℝ ↦ e a) (gaussianReal 0 (σ^2)) (gaussianErrors σ) :=
  (measurePreserving_eval (fun _ : C ↦ gaussianReal 0 (σ^2)) a).hasLaw

/-- OM2.3 with the Gaussian law instantiated internally. The singleton
menu has zero regret and zero logarithmic term. -/
theorem gaussian_regret (learned actual : C → ℝ) {σ : ℝ≥0} (hs : 0 < σ) :
    upper actual-mean (Quantal.response (gaussianErrors σ) learned) actual ≤
      2*fit learned actual+(σ:ℝ)*Real.sqrt (2*Real.log (Fintype.card C)) := by
  let : MeasurableSpace C := ⊤
  have sg (a : C) : HasSubgaussianMGF (fun e : C → ℝ ↦ e a) (σ^2) (gaussianErrors σ) := by
    constructor
    · intro t
      exact (gaussian_coordinate σ a).integrable_comp (integrable_exp_mul_gaussianReal t)
    · intro t
      rw [mgf_gaussianReal (gaussian_coordinate σ a) t]
      simp
  have centered (a : C) : (∫ e : C → ℝ, e a ∂gaussianErrors σ)=0 := by
    rw [(gaussian_coordinate σ a).integral_eq,integral_id_gaussianReal]
  exact subgaussian_regret (gaussianErrors σ) (fun a e ↦ e a)
    (fun a ↦ measurable_pi_apply a) hs sg centered learned actual

end
end MindFormal.A630EncounterLaws
