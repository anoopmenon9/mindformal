import MindFormal.Tools.QuantalIdentification
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.GumbelComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

/-- Unit exponential coordinates are the change of variables in (3.5). -/
def unitExp : Measure ℝ := expMeasure 1

instance : IsProbabilityMeasure unitExp := isProbabilityMeasure_expMeasure zero_lt_one
instance : NullSingletonClass unitExp := by
  unfold unitExp expMeasure gammaMeasure
  infer_instance

theorem tail (x : ℝ) (hx : 0 ≤ x) : unitExp.real (Ioi x) = Real.exp (-x) := by
  have h := probReal_add_probReal_compl (μ := unitExp) (measurableSet_Iic : MeasurableSet (Iic x))
  have hc := cdf_expMeasure_eq (r := 1) zero_lt_one x
  change cdf unitExp x = _ at hc
  rw [cdf_eq_real] at hc
  change unitExp.real (Iic x) = _ at hc
  simp only [hx, ite_true, one_mul] at hc
  rw [compl_Iic] at h
  linarith

theorem tail_closed (x : ℝ) (hx : 0 ≤ x) : unitExp.real (Ici x) = Real.exp (-x) := by
  have he : unitExp.real (Ici x) = unitExp.real (Ioi x) :=
    congrArg ENNReal.toReal (measure_congr (Ioi_ae_eq_Ici (μ := unitExp)).symm)
  rw [he, tail x hx]

theorem positive : ∀ᵐ x ∂unitExp, 0 < x := by
  have h : unitExp (Iic 0) = 0 := by
    have hc := cdf_expMeasure_eq (r := 1) zero_lt_one 0
    change cdf unitExp 0 = _ at hc
    rw [cdf_eq_real] at hc
    have : unitExp.real (Iic 0) = 0 := by simpa [unitExp] using hc
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp this
  rw [ae_iff]
  have he : {x : ℝ | ¬0 < x} = Iic 0 := by ext x; simp
  rw [he]
  exact h

theorem laplace (c : ℝ) (hc : 0 ≤ c) :
    (∫ x, Real.exp (-(c*x)) ∂unitExp) = 1/(1+c) := by
  change (∫ x, Real.exp (-(c*x)) ∂volume.withDensity (gammaPDF 1 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 1 1)
    ((measurable_gammaPDFReal 1 1).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  have he : (fun x ↦ (gammaPDF 1 1 x).toReal • Real.exp (-(c*x))) =
      (Ici 0).indicator (fun x ↦ Real.exp ((-(1+c))*x)) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (show x ∈ Ici 0 from hx)]
      simp only [gammaPDF, gammaPDFReal, hx, ite_true, Real.rpow_one, Real.Gamma_one,
        div_one, sub_self, Real.rpow_zero, mul_one, one_mul, smul_eq_mul,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
      rw [← Real.exp_add]
      congr 1
      ring
    · simp [gammaPDF, gammaPDFReal, hx]
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (by linarith : -(1+c) < 0) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- Fubini for a measurable finite-mass event, stated with real probabilities. -/
theorem product_event {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set (X × Y)) (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x, ν.real {y | (x,y) ∈ S} ∂μ := by
  rw [← integral_indicator_one hS]
  change (∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p ∂μ.prod ν) = _
  rw [integral_prod (μ := μ) (ν := ν) _ ((integrable_const (1 : ℝ)).indicator hS)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦ by
    change (∫ y, ({y | (x,y) ∈ S}).indicator (fun _ ↦ (1 : ℝ)) y ∂ν) = _
    exact integral_indicator_one (hS.preimage (measurable_const.prodMk measurable_id)))

def tailSet (strict : Bool) (x : ℝ) : Set ℝ := if strict then Ioi x else Ici x

theorem tailSet_measurable (strict : Bool) (x : ℝ) : MeasurableSet (tailSet strict x) := by
  cases strict <;> simp [tailSet]

theorem tailSet_probability (strict : Bool) (x : ℝ) (hx : 0 ≤ x) :
    unitExp.real (tailSet strict x) = Real.exp (-x) := by
  cases strict
  · exact tail_closed x hx
  · exact tail x hx

/-- Integrating one exponential against all independent competitors proves
the finite race formula; strict and weak comparison regions have equal mass. -/
theorem survival_integral {n : ℕ} (strict : Bool) (w : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) :
    (unitExp.prod (Measure.pi (fun _ : Fin n ↦ unitExp))).real
      {p | ∀ j, p.2 j ∈ tailSet strict (p.1*w j)} = 1/(1+∑ j, w j) := by
  have hS : MeasurableSet {p : ℝ × (Fin n → ℝ) |
      ∀ j, p.2 j ∈ tailSet strict (p.1*w j)} := by
    cases strict
    · change MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ j, p.1*w j ≤ p.2 j}
      simpa only [ofPred_forall, Function.comp_apply] using
        (MeasurableSet.iInter (fun j : Fin n ↦ measurableSet_le
          ((measurable_fst : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ p.1)).mul_const (w j))
          ((measurable_pi_apply j).comp measurable_snd)))
    · change MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ j, p.1*w j < p.2 j}
      simpa only [ofPred_forall, Function.comp_apply] using
        (MeasurableSet.iInter (fun j : Fin n ↦ measurableSet_lt
          ((measurable_fst : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ p.1)).mul_const (w j))
          ((measurable_pi_apply j).comp measurable_snd)))
  rw [product_event _ _ _ hS]
  calc
    _ = ∫ x, Real.exp (-((∑ j, w j)*x)) ∂unitExp := by
      apply integral_congr_ae
      filter_upwards [positive] with x hx
      have he : {v : Fin n → ℝ | ∀ j, v j ∈ tailSet strict (x*w j)} =
          Set.pi univ (fun j ↦ tailSet strict (x*w j)) := by ext v; simp
      rw [he, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      change (∏ j, unitExp.real (tailSet strict (x*w j))) = _
      simp_rw [tailSet_probability strict _ (mul_nonneg hx.le (hw _))]
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    _ = _ := laplace _ (Finset.sum_nonneg (fun j _ ↦ hw j))

/-- The exponential race calculation for any nonempty finite menu. -/
theorem race_probability {n : ℕ} (strict : Bool) (w : Fin (n+1) → ℝ)
    (hw : ∀ j, 0 < w j) (i : Fin (n+1)) :
    (Measure.pi (fun _ : Fin (n+1) ↦ unitExp)).real
      {e | ∀ j : Fin n,
        e (i.succAbove j) ∈ tailSet strict (e i*(w (i.succAbove j)/w i))} =
      w i/(∑ j, w j) := by
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i
  let S : Set (ℝ × (Fin n → ℝ)) :=
    {p | ∀ j, p.2 j ∈ tailSet strict (p.1*(w (i.succAbove j)/w i))}
  have hs : MeasurableSet S := by
    cases strict
    · change MeasurableSet {p : ℝ × (Fin n → ℝ) |
        ∀ j, p.1*(w (i.succAbove j)/w i) ≤ p.2 j}
      simpa only [ofPred_forall, Function.comp_apply] using
        (MeasurableSet.iInter (fun j : Fin n ↦
          measurableSet_le
            ((measurable_fst : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ p.1)).mul_const
              (w (i.succAbove j)/w i))
            ((measurable_pi_apply j).comp measurable_snd)))
    · change MeasurableSet {p : ℝ × (Fin n → ℝ) |
        ∀ j, p.1*(w (i.succAbove j)/w i) < p.2 j}
      simpa only [ofPred_forall, Function.comp_apply] using
        (MeasurableSet.iInter (fun j : Fin n ↦
          measurableSet_lt
            ((measurable_fst : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ p.1)).mul_const
              (w (i.succAbove j)/w i))
            ((measurable_pi_apply j).comp measurable_snd)))
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ unitExp) i
  have hm : (Measure.pi (fun _ : Fin (n+1) ↦ unitExp)) (split ⁻¹' S) =
      (unitExp.prod (Measure.pi (fun _ : Fin n ↦ unitExp))) S := by
    rw [← mp.map_eq, Measure.map_apply mp.measurable hs]
  have changeCoordinates :
      (Measure.pi (fun _ : Fin (n+1) ↦ unitExp)).real
        {e | ∀ j : Fin n, e (i.succAbove j) ∈ tailSet strict (e i*(w (i.succAbove j)/w i))} =
      (unitExp.prod (Measure.pi (fun _ : Fin n ↦ unitExp))).real S := by
    exact congrArg ENNReal.toReal hm
  rw [changeCoordinates]
  have calculated := survival_integral strict (fun j : Fin n ↦ w (i.succAbove j)/w i)
    (fun j ↦ (div_pos (hw _) (hw _)).le)
  change (unitExp.prod (Measure.pi (fun _ : Fin n ↦ unitExp))).real S = _ at calculated ⊢
  rw [calculated]
  have total : (∑ j, w j) = w i + ∑ j : Fin n, w (i.succAbove j) :=
    i.sum_univ_succAbove w
  rw [total, ← Finset.sum_div]
  have hi := (hw i).ne'
  have ht : w i + ∑ j : Fin n, w (i.succAbove j) ≠ 0 := by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ (hw (i.succAbove j)).le)
    linarith [hw i]
  field_simp

theorem weighted_le {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -y/b ≤ -x/a ↔ x*(b/a) ≤ y := by
  simp only [neg_div]
  rw [neg_le_neg_iff, div_le_div_iff₀ ha hb, ← mul_div_assoc, div_le_iff₀ ha]

theorem weighted_lt {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -y/b < -x/a ↔ x*(b/a) < y := by
  simp only [neg_div]
  rw [neg_lt_neg_iff, div_lt_div_iff₀ ha hb, ← mul_div_assoc, div_lt_iff₀ ha]

/-- The fixed-priority maximum has the race probabilities, including ties. -/
theorem exponential_choice {n : ℕ} (w : Fin (n+1) → ℝ)
    (hw : ∀ j, 0 < w j) (i : Fin (n+1)) :
    (Measure.pi (fun _ : Fin (n+1) ↦ unitExp)).real
      {e | Quantal.winner (fun j ↦ -e j/w j) = i} = w i/(∑ j, w j) := by
  have lower : {e : Fin (n+1) → ℝ | ∀ j : Fin n,
      e (i.succAbove j) ∈ tailSet true (e i*(w (i.succAbove j)/w i))} ⊆
      {e | Quantal.winner (fun j ↦ -e j/w j) = i} := by
    intro e he
    apply Quantal.winner_of_strict
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact (weighted_lt (hw i) (hw _)).mpr (he k)
  have upper : {e : Fin (n+1) → ℝ | Quantal.winner (fun j ↦ -e j/w j) = i} ⊆
      {e | ∀ j : Fin n, e (i.succAbove j) ∈ tailSet false (e i*(w (i.succAbove j)/w i))} := by
    intro e he j
    have hm := Quantal.winner_max (fun j ↦ -e j/w j) (i.succAbove j)
    rw [he] at hm
    exact (weighted_le (hw i) (hw _)).mp hm
  apply le_antisymm
  · exact (measureReal_mono upper).trans_eq (race_probability false w hw i)
  · exact (race_probability true w hw i).symm.trans_le (measureReal_mono lower)

/-- The score comparison law in the entry, defined independently of native
innovations. Its CDF and finite choice formula are proved below. -/
def gumbel (s : ℝ) : Measure ℝ := unitExp.map (fun x ↦ -s*Real.log x)

instance (s : ℝ) : IsProbabilityMeasure (gumbel s) := by
  unfold gumbel
  infer_instance

theorem gumbel_le {s x z : ℝ} (hs : 0 < s) (hx : 0 < x) :
    -s*Real.log x ≤ z ↔ Real.exp (-z/s) ≤ x := by
  rw [← Real.log_le_log_iff (Real.exp_pos _) hx, Real.log_exp, div_le_iff₀ hs]
  constructor <;> intro h <;> nlinarith

theorem gumbel_cdf {s : ℝ} (hs : 0 < s) (z : ℝ) :
    (gumbel s).real (Iic z) = Real.exp (-Real.exp (-z/s)) := by
  unfold gumbel Measure.real
  rw [Measure.map_apply (f := fun x : ℝ ↦ -s*Real.log x)
    (by fun_prop) measurableSet_Iic]
  have he : (fun x ↦ -s*Real.log x) ⁻¹' Iic z =ᵐ[unitExp]
      Ici (Real.exp (-z/s)) := by
    filter_upwards [positive] with x hx
    exact propext (gumbel_le hs hx)
  rw [measure_congr he]
  exact tail_closed _ (Real.exp_pos _).le

theorem gumbel_score_order {s x y a b : ℝ} (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    b-s*Real.log y ≤ a-s*Real.log x ↔
      -y/Real.exp (b/s) ≤ -x/Real.exp (a/s) := by
  have px : 0 < x/Real.exp (a/s) := div_pos hx (Real.exp_pos _)
  have py : 0 < y/Real.exp (b/s) := div_pos hy (Real.exp_pos _)
  have ha : a/s*s = a := div_mul_cancel₀ _ hs.ne'
  have hb : b/s*s = b := div_mul_cancel₀ _ hs.ne'
  calc
    _ ↔ Real.log (x/Real.exp (a/s)) ≤ Real.log (y/Real.exp (b/s)) := by
      rw [Real.log_div hx.ne' (Real.exp_ne_zero _),
        Real.log_div hy.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
      constructor <;> intro h <;> nlinarith
    _ ↔ x/Real.exp (a/s) ≤ y/Real.exp (b/s) := Real.log_le_log_iff px py
    _ ↔ _ := by simp only [neg_div, neg_le_neg_iff]

theorem gumbel_winner {n : ℕ} {s : ℝ} (hs : 0 < s)
    (b e : Fin (n+1) → ℝ) (he : ∀ j, 0 < e j) :
    Quantal.winner (fun j ↦ b j + -s*Real.log (e j)) =
      Quantal.winner (fun j ↦ -e j/Real.exp (b j/s)) := by
  have hm : Quantal.maximizers (fun j ↦ b j + -s*Real.log (e j)) =
      Quantal.maximizers (fun j ↦ -e j/Real.exp (b j/s)) := by
    ext i
    simp only [Quantal.maximizers, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h j
    · exact (gumbel_score_order hs (he i) (he j)).mp (by simpa [sub_eq_add_neg] using h j)
    · have hh := (gumbel_score_order hs (he i) (he j)).mpr (h j)
      simpa [sub_eq_add_neg] using hh
  unfold Quantal.winner
  congr 1

/-- Formula (3.5), for independent common-scale Gumbel errors, with no
conditional-success independence assumption. -/
theorem logit {n : ℕ} {s : ℝ} (hs : 0 < s) (b : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    Quantal.response (Measure.pi (fun _ : Fin (n+1) ↦ gumbel s)) b i =
      Real.exp (b i/s)/(∑ j, Real.exp (b j/s)) := by
  have hg : Measurable (fun x : ℝ ↦ -s*Real.log x) := measurable_const.mul Real.measurable_log
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin (n+1) ↦ unitExp)
    (f := fun _ x ↦ -s*Real.log x) (fun _ ↦ hg.aemeasurable)
  change (Measure.pi (fun _ : Fin (n+1) ↦ unitExp)).map
      (fun e j ↦ -s*Real.log (e j)) = Measure.pi (fun _ : Fin (n+1) ↦ gumbel s) at hmap
  unfold Quantal.response
  have hchoice : MeasurableSet {e : Fin (n+1) → ℝ | Quantal.winner (fun j ↦ b j+e j) = i} :=
    (Quantal.winner_measurable b) (measurableSet_singleton i)
  rw [← hmap, Measure.real, Measure.map_apply
    (f := fun (e : Fin (n+1) → ℝ) j ↦ -s*Real.log (e j))
    (s := {e | Quantal.winner (fun j ↦ b j+e j) = i})
    (by fun_prop) hchoice]
  have allPositive : ∀ᵐ e ∂Measure.pi (fun _ : Fin (n+1) ↦ unitExp), ∀ j, 0 < e j := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval (fun _ : Fin (n+1) ↦ unitExp) j).quasiMeasurePreserving.ae
      positive
  have he : (fun (e : Fin (n+1) → ℝ) j ↦ -s*Real.log (e j)) ⁻¹'
      {e : Fin (n+1) → ℝ | Quantal.winner (fun j ↦ b j+e j) = i} =ᵐ[
        Measure.pi (fun _ : Fin (n+1) ↦ unitExp)]
      {e | Quantal.winner (fun j ↦ -e j/Real.exp (b j/s)) = i} := by
    filter_upwards [allPositive] with e he
    exact congrArg (fun a ↦ a = i) (gumbel_winner hs b e he)
  rw [measure_congr he]
  exact exponential_choice _ (fun _ ↦ Real.exp_pos _) i

end
end MindFormal.GumbelComparison
