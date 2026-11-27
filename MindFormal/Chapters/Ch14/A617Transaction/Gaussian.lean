import MindTag
import MindFormal.Run.A617Transaction.Acceptance

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A595Trade Set A617Market
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- TX1.11, both bounds for actual first acceptance. Coupling hypotheses
are full score/qualification/release/earlier-act inequalities on the actual
continuation, with every rival retained. They are not acceptance events.
The named Gaussian comparison need not be the actual mean. -/
@[clause "17.10" 27]
theorem result_17_10_27_L619
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (a : Fin N) (index : ℕ) (accept refuse : Fin (M a))
    (entry deadline e : ℝ) (D : Ω → ℝ) {mean : ℝ} {variance : ℝ≥0}
    (hD : HasLaw D (gaussianReal mean variance) μ) (hDm : Measurable D)
    (hv : variance≠0) (bad : Set Ω) {ε : ℝ} (hb : μ.real bad ≤ ε)
    (hc : ∀ ω, ω ∉ bad → BinaryReleaseCoupling r H a index accept refuse entry deadline e D ω) :
    normalCDF ((mean-e)/Real.sqrt variance)-ε ≤
      μ.real {ω | FirstMark (nativeHistories r H ω) a index accept entry deadline} ∧
    μ.real {ω | FirstMark (nativeHistories r H ω) a index accept entry deadline} ≤
      normalCDF ((mean+e)/Real.sqrt variance)+ε :=
  native_gaussian_bounds r H a index accept refuse entry deadline e D hD hDm hv bad hb hc

/-- TX1.11, one failure bill plus the evaluated Gaussian boundary strip.
No independence of the good event and comparison contrast is assumed. -/
@[clause "17.10" 28]
theorem result_17_10_28_L619
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (a : Fin N) (index : ℕ) (accept refuse : Fin (M a))
    (entry deadline e : ℝ) (he : 0 ≤ e) (D : Ω → ℝ) {mean : ℝ} {variance : ℝ≥0}
    (hD : HasLaw D (gaussianReal mean variance) μ) (hDm : Measurable D)
    (hv : variance≠0) (bad : Set Ω) {ε : ℝ} (hb : μ.real bad ≤ ε)
    (hc : ∀ ω, ω ∉ bad → BinaryReleaseCoupling r H a index accept refuse entry deadline e D ω) :
    |μ.real {ω | FirstMark (nativeHistories r H ω) a index accept entry deadline}-
        normalCDF (mean/Real.sqrt variance)| ≤
      min 1 (ε+normalCDF ((e-mean)/Real.sqrt variance)-
        normalCDF ((-e-mean)/Real.sqrt variance)) :=
  native_gaussian_error r H a index accept refuse entry deadline e he D hD hDm hv bad hb hc

/-- Every actual median crossing in the calibrated constant-spread corner
has the finite TX1.11 price enclosure. No monotonicity or uniqueness of the
actual curve is assumed. An observed grid bracket adds its full mesh bound. -/
@[clause "17.10" 35]
theorem result_17_10_35_L619
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (a : Fin N) (index : ℕ) (accept refuse : Fin (M a))
    (entry deadline e cutoff price χ : ℝ) (D : Ω → ℝ) {variance : ℝ≥0}
    (hχ : 0 < χ)
    (hD : HasLaw D (gaussianReal (χ*(cutoff-price)) variance) μ) (hDm : Measurable D)
    (hv : variance≠0) (bad : Set Ω) {ε : ℝ} (hε : 0 ≤ ε) (hεh : ε < 1/2)
    (hb : μ.real bad ≤ ε)
    (hc : ∀ ω, ω ∉ bad → BinaryReleaseCoupling r H a index accept refuse entry deadline e D ω)
    (hmedian : μ.real {ω | FirstMark (nativeHistories r H ω) a index accept entry deadline}=1/2)
    (gridPrice mesh : ℝ) (hgrid : |gridPrice-price| ≤ mesh) :
    |price-cutoff| ≤ (e+Real.sqrt variance*normalQuantile (1/2+ε))/χ ∧
    |gridPrice-cutoff| ≤ (e+Real.sqrt variance*normalQuantile (1/2+ε))/χ+mesh := by
  have hs : 0 < Real.sqrt variance := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hbds := native_gaussian_bounds r H a index accept refuse entry deadline e D hD hDm hv bad hb hc
  have hp := median_enclosure hχ hs hε hεh hbds.1 hbds.2 hmedian
  refine ⟨hp,?_⟩
  calc
    |gridPrice-cutoff| = |(gridPrice-price)+(price-cutoff)| := by congr 1; ring
    _ ≤ |gridPrice-price|+|price-cutoff| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Paragraph 6, history-uniform stochastic reservation criterion. This
equivalence applies to the actual offer-conditioned acceptance family:
every tested history must have one and the same antitone curve. It does not
identify a median or a numerical value ranking with that whole curve. -/
@[clause "17.10" 31]
theorem result_17_10_31_L619 {History Price : Type*} [Nonempty History] [Preorder Price]
    (acceptance : History → Price → ℝ) :
    (∃ f : Price → ℝ, Antitone f ∧ ∀ h, acceptance h=f) ↔
      (∀ h h', acceptance h=acceptance h') ∧ ∀ h, Antitone (acceptance h) :=
  stochastic_reservation_iff acceptance

/-- TX1.8, full mean/spread chain rule and the signed partials. The mean
argument may contain every separately rated value and support write; the
spread derivative is an additional contribution. -/
@[clause "17.10" 32]
theorem result_17_10_32_L619 {m s : ℝ → ℝ} {dm ds x : ℝ}
    (hm : HasDerivAt m dm x) (hs : HasDerivAt s ds x) (hp : 0 < s x) :
    HasDerivAt (fun y ↦ gaussianAcceptance (m y) (s y))
      (gaussianPDFReal 0 1 (m x/s x)*(s x*dm-m x*ds)/(s x)^2) x ∧
    (HasDerivAt (fun y ↦ gaussianAcceptance y (s x))
      (gaussianPDFReal 0 1 (m x/s x)/s x) (m x) ∧
      0 < gaussianPDFReal 0 1 (m x/s x)/s x) ∧
    (HasDerivAt (fun y ↦ gaussianAcceptance (m x) y)
      (-(m x)*gaussianPDFReal 0 1 (m x/s x)/(s x)^2) (s x) ∧
      ((-(m x)*gaussianPDFReal 0 1 (m x/s x)/(s x)^2 < 0 ↔ 0 < m x) ∧
       (-(m x)*gaussianPDFReal 0 1 (m x/s x)/(s x)^2 = 0 ↔ m x=0) ∧
       (0 < -(m x)*gaussianPDFReal 0 1 (m x/s x)/(s x)^2 ↔ m x < 0))) :=
  ⟨gaussian_derivative hm hs hp,gaussian_mean_partial (m x) hp,gaussian_spread_partial (m x) hp⟩

/-- Paragraph 6: preserving the whole positive-variance Gaussian curve is
equivalent to preserving every standardized mean contrast. Arbitrary tested
price sets and entering cross-element covariance changes are allowed. -/
@[clause "17.10" 34]
theorem result_17_10_34_L619 {Price : Type*} (m s m' s' : Price → ℝ) :
    (∀ p, gaussianAcceptance (m p) (s p)=gaussianAcceptance (m' p) (s' p)) ↔
      ∀ p, m p/s p=m' p/s' p := gaussian_curve_iff m s m' s'

end
end MindFormal.A617Transaction
