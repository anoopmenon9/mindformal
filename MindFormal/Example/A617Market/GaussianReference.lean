import MindFormal.Tools.A617Market.Gaussian
import MindFormal.Tools.A617Market.FiniteLaw

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory MarketComparisonMath
open scoped NNReal BigOperators

/-- Parameters of PM1 section 6's fixed-calendar, constant-gain, quiet-focus
scalar reference. The two contraction modes are retained separately. This
reference is compared with a native finite run by the complete enclosure,
and is not asserted to be the invariant law of that native run. -/
structure CalendarTrader where
  ePlus : ℝ
  eMinus : ℝ
  sigma : ℝ
  conversion : ℝ
  good : ℝ
  money : ℝ
  plus_pos : 0 < ePlus
  plus_lt : ePlus < 1
  minus_pos : 0 < eMinus
  minus_lt : eMinus < 1
  sigma_pos : 0 < sigma
  conversion_pos : 0 < conversion
  money_pos : 0 < money

namespace CalendarTrader
def cutoff (T : CalendarTrader) : ℝ := T.good/T.money
def scale (T : CalendarTrader) : ℝ := moneyScale T.eMinus T.sigma T.conversion T.money
def variance (T : CalendarTrader) : ℝ≥0 :=
  ⟨contrastVariance T.eMinus T.sigma,
    (contrast_variance_positive T.minus_pos T.minus_lt T.sigma_pos).le⟩
def buyingMean (T : CalendarTrader) (p : ℝ) : ℝ := T.conversion*(T.good-T.money*p)
def sellingMean (T : CalendarTrader) (p : ℝ) : ℝ := -T.buyingMean p

theorem variance_ne (T : CalendarTrader) : T.variance≠0 := by
  exact ne_of_gt (NNReal.coe_pos.mp
    (contrast_variance_positive T.minus_pos T.minus_lt T.sigma_pos))

theorem scale_positive (T : CalendarTrader) : 0 < T.scale :=
  (money_scale_identity T.minus_pos T.minus_lt T.sigma_pos T.conversion_pos T.money_pos).1

theorem buying_standardized (T : CalendarTrader) (p : ℝ) :
    T.buyingMean p/Real.sqrt T.variance=(T.cutoff-p)/T.scale := by
  have h := (money_scale_identity T.minus_pos T.minus_lt T.sigma_pos
    T.conversion_pos T.money_pos).2
  change T.buyingMean p/Real.sqrt (contrastVariance T.eMinus T.sigma)=_
  change Real.sqrt (contrastVariance T.eMinus T.sigma)=T.conversion*T.money*T.scale at h
  rw [h]
  dsimp only [buyingMean,cutoff]
  field_simp [T.conversion_pos.ne',T.money_pos.ne',T.scale_positive.ne']

theorem selling_standardized (T : CalendarTrader) (p : ℝ) :
    T.sellingMean p/Real.sqrt T.variance=(p-T.cutoff)/T.scale := by
  have h := T.buying_standardized p
  dsimp only [sellingMean]
  rw [neg_div,h]
  ring

/-- Both modes of L=ePlus J+eMinus (I-J) have their derived stationary
Gaussian law. The contrast mode has the original two-coordinate variance
2 sigma squared, rather than a postulated choice probability. -/
theorem mode_invariants (T : CalendarTrader) (p : ℝ) :
    (gaussianAffineKernel T.eMinus (T.buyingMean p) ⟨2*T.sigma^2,by positivity⟩).Invariant
      (gaussianReal (T.buyingMean p) T.variance) ∧
    (gaussianAffineKernel T.ePlus (T.conversion*(T.good+T.money*p))
      ⟨2*T.sigma^2,by positivity⟩).Invariant
      (gaussianReal (T.conversion*(T.good+T.money*p))
        ⟨contrastVariance T.ePlus T.sigma,
          (contrast_variance_positive T.plus_pos T.plus_lt T.sigma_pos).le⟩) :=
  ⟨gaussian_contrast_invariant T.minus_pos T.minus_lt T.sigma_pos _,
    gaussian_contrast_invariant T.plus_pos T.plus_lt T.sigma_pos _⟩
end CalendarTrader

def calendarPairLaw (seller buyer : CalendarTrader) (p : ℝ) : Measure (ℝ×ℝ) :=
  (gaussianReal (seller.sellingMean p) seller.variance).prod
    (gaussianReal (buyer.buyingMean p) buyer.variance)

instance calendarPairProbability (s b : CalendarTrader) (p : ℝ) :
    IsProbabilityMeasure (calendarPairLaw s b p) := by
  unfold calendarPairLaw
  infer_instance

theorem calendar_pair_acceptance (s b : CalendarTrader) (p : ℝ) :
    (calendarPairLaw s b p).real {z | 0 < z.1 ∧ 0 < z.2}=
      normalCDF ((p-s.cutoff)/s.scale)*normalCDF ((b.cutoff-p)/b.scale) := by
  let ν := gaussianReal (s.sellingMean p) s.variance
  let γ := gaussianReal (b.buyingMean p) b.variance
  have hs : HasLaw Prod.fst ν (ν.prod γ) := ⟨measurable_fst.aemeasurable,by simp [ν,γ]⟩
  have hb : HasLaw Prod.snd γ (ν.prod γ) := ⟨measurable_snd.aemeasurable,by simp [ν,γ]⟩
  have hi : IndepFun Prod.fst Prod.snd (ν.prod γ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simpa only [Function.id_def,Prod.mk.eta,Measure.map_fst_prod,Measure.map_snd_prod,
      measure_univ,one_smul] using Measure.map_id (μ:=ν.prod γ)
  have h := independent_gaussian_positive hs hb hi s.variance_ne b.variance_ne
  change (ν.prod γ).real {z | 0 < z.1 ∧ 0 < z.2}=_
  simpa only [CalendarTrader.selling_standardized,CalendarTrader.buying_standardized] using h

/-- Fixed opportunities are sampled independently of the complete Gaussian
query branch. They include pair selection and quoted price. -/
def calendarMass {P K : Type*} [Fintype P] [Fintype K]
    (seller buyer : P → CalendarTrader) (grid : K → ℝ) (rho : P → K → ℝ) (k : K) : ℝ :=
  ∑ a, rho a k*(calendarPairLaw (seller a) (buyer a) (grid k)).real
    {z | 0 < z.1 ∧ 0 < z.2}

theorem calendar_mass_formula {P K : Type*} [Fintype P] [Fintype K]
    (seller buyer : P → CalendarTrader) (grid : K → ℝ) (rho : P → K → ℝ) (k : K) :
    calendarMass seller buyer grid rho k=
      ∑ a, rho a k*normalCDF ((grid k-(seller a).cutoff)/(seller a).scale)*
        normalCDF (((buyer a).cutoff-grid k)/(buyer a).scale) := by
  simp only [calendarMass,calendar_pair_acceptance,mul_assoc]

theorem calendar_mass_nonneg {P K : Type*} [Fintype P] [Fintype K]
    (seller buyer : P → CalendarTrader) (grid : K → ℝ) (rho : P → K → ℝ)
    (hr : ∀ a k, 0 ≤ rho a k) (k : K) : 0 ≤ calendarMass seller buyer grid rho k :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (hr a k) measureReal_nonneg

theorem calendar_mass_positive {P K : Type*} [Fintype P] [Fintype K]
    (seller buyer : P → CalendarTrader) (grid : K → ℝ) (rho : P → K → ℝ)
    (hr : ∀ a k, 0 ≤ rho a k) (a : P) (k : K) (hk : 0 < rho a k) :
    0 < calendarMass seller buyer grid rho k := by
  rw [calendar_mass_formula]
  apply lt_of_lt_of_le (mul_pos (mul_pos hk (normalCDF_pos _)) (normalCDF_pos _))
  exact Finset.single_le_sum (fun i _ ↦
    mul_nonneg (mul_nonneg (hr i k) (normalCDF_pos _).le) (normalCDF_pos _).le)
      (Finset.mem_univ a)

end
end MindFormal.A617Market
