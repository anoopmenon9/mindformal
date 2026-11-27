import MindTag
import MindFormal.Example.A617Transaction.MoneyNative
import MindFormal.Example.A617Transaction.MoneyEvent
import MindFormal.Tools.A617Transaction.MoneyCutoff
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory ReceiptTiming A617Market
open scoped NNReal BigOperators

/-- Actual positive-noise acquisition from the blank bank has a derived
finite preparation event of arbitrarily high probability. This discharges
the training condition of the named affine comparison before its cutoffs
are evaluated below. Deliveries follow the same native redemption record. -/
@[clause "17.10" 33]
theorem result_17_10_33_acquisition_L619 {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ≥0} (hH : 0 < H) {δ η p : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hp : 0 ≤ p) :
    ∃ ε : ℝ,∃ hε : 0 < ε,ε ≤ 1 ∧
      ∀ (G : EquationGround Ω Source) (hG : CompletedEquationGround G),
      ∃ good : Set Ω,MeasurableSet good ∧ 1-η ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        ((((Money.experiment hε hp G hG H).supportHistory ω).native H false).search 0).event=some (0,b) ∧
        |mindValue ((Money.finite hε hp G hG H ω).coupledPath
          ⟨H,H.coe_nonneg,le_rfl⟩).val b 0 ()-trainingValue 1 1 H*p| < δ :=
  Money.native_bank_probability hH hδ hη hp

/-- TX1.9's blank-to-acquired scalar money corner. H and its positive
slope are finite and fixed before the represented delivered amounts. For
each amount the native redemption opens the actual primary delivery. All
live writers, original innovations, both clocks and the positive epsilon
perturbation stay in the acquired-training bound. The final formulas are
for the named Gaussian comparison, with explicit grid bracketing; neither
the noisy bank nor a noisy median is assumed affine or unique. -/
@[clause "17.10" 33]
theorem result_17_10_33_L619 {Ω : Type*} [MeasurableSpace Ω] :
    ∃ H : ℝ≥0,0 < H ∧ let χ := trainingValue 1 1 H
      0 < χ ∧
      (∀ p,mindValue (Money.trainingPath H p ⟨H,H.coe_nonneg,le_rfl⟩) b 0 ()=χ*p) ∧
      (∀ (p : ℝ) (hp : 0 ≤ p),∀ δ : ℝ,0 < δ →
        ∃ L : ℝ≥0,∀ ε bnd : ℝ,∀ hε : 0 < ε,ε ≤ 1 → 0 ≤ bnd →
          ∀ (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω),
          let E := Money.experiment hε hp G hG H
          E.own.data.toPhysicalNoiseData.Good ω →
          ‖(Money.finite hε hp G hG H ω).driver‖ ≤ bnd →
          2*(H*(L*(ε+2*ε^2))+bnd)*Real.exp (2*L*H) < δ →
          (((E.supportHistory ω).native H false).search 0).event=some (0,b) ∧
          |mindValue ((Money.finite hε hp G hG H ω).coupledPath
            ⟨H,H.coe_nonneg,le_rfl⟩).val b 0 ()-χ*p| < δ) ∧
      (∀ (dx good intercept s u : ℝ),0 < s → u ∈ Ioo (0:ℝ) 1 →
        (∀ p,dx+good-(intercept+χ*p)=χ*(affineMoneyCutoff dx good intercept χ-p)) ∧
        normalCDF (χ*(affineMoneyCutoff dx good intercept χ-affineMoneyCutoff dx good intercept χ)/s)=1/2 ∧
        normalCDF (χ*(affineMoneyCutoff dx good intercept χ-
          moneyQuantile (affineMoneyCutoff dx good intercept χ) s χ u)/s)=u ∧
        (∀ lo hi,lo ≤ moneyQuantile (affineMoneyCutoff dx good intercept χ) s χ u →
          moneyQuantile (affineMoneyCutoff dx good intercept χ) s χ u ≤ hi →
          normalCDF (χ*(affineMoneyCutoff dx good intercept χ-hi)/s) ≤ u ∧
          u ≤ normalCDF (χ*(affineMoneyCutoff dx good intercept χ-lo)/s))) := by
  obtain ⟨H,hH,hχ⟩ := Money.finite_positive_slope
  let horizon : ℝ≥0 := ⟨H,hH.le⟩
  refine ⟨horizon,hH,hχ,?_,?_,?_⟩
  · intro p
    exact Money.trainingPath_bank H p ⟨H,hH.le,le_rfl⟩
  · intro p hp δ hδ
    obtain ⟨L,hL⟩ := Money.native_bank (Ω:=Ω) (H:=horizon) hδ hp
    refine ⟨L,fun ε bnd hε hε1 hb G hG ω hgood hw hbudget ↦ ?_⟩
    have hh := hL ε bnd hε hε1 hb G hG ω hgood hw hbudget ⟨H,hH.le,le_rfl⟩
    refine ⟨Money.redemption hε hp G hG horizon ω,?_⟩
    let bank := mindValue ((Money.finite hε hp G hG horizon ω).coupledPath
      ⟨horizon,horizon.coe_nonneg,le_rfl⟩).val b 0 ()
    have hh' : trainingValue 1 1 H*p-δ < bank ∧ bank < trainingValue 1 1 H*p+δ := hh
    change |bank-trainingValue 1 1 H*p| < δ
    exact abs_lt.mpr ⟨by linarith only [hh'.1],by linarith only [hh'.2]⟩
  · intro dx good intercept s u hs hu
    exact affine_money_cutoffs hχ hs dx good intercept hu

/-- The general vector-bank formula retains every signed read weight.
The scalar acquired construction above is its one-positive-bank corner;
any other preparation must establish its own bank coefficients and charge
its full acquired-state error before applying this comparison identity. -/
@[clause "17.10" 33]
theorem result_17_10_33_vector_L619 {I : Type*} [Fintype I]
    (ell good intercept slope : I → ℝ) (dx : ℝ)
    (hχ : 0 < ∑ i,ell i*slope i) {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0:ℝ) 1) :
    let χ := ∑ i,ell i*slope i
    let pstar := (dx+∑ i,ell i*(good i-intercept i))/χ
    (∀ p,dx+∑ i,ell i*(good i-(intercept i+slope i*p))=χ*(pstar-p)) ∧
    normalCDF (χ*(pstar-pstar)/s)=1/2 ∧
    normalCDF (χ*(pstar-moneyQuantile pstar s χ u)/s)=u ∧
    (∀ lo hi,lo ≤ moneyQuantile pstar s χ u → moneyQuantile pstar s χ u ≤ hi →
      normalCDF (χ*(pstar-hi)/s) ≤ u ∧ u ≤ normalCDF (χ*(pstar-lo)/s)) := by
  intro χ pstar
  have hh := affine_money_cutoffs hχ hs dx (∑ i,ell i*(good i-intercept i)) 0 hu
  refine ⟨?_,?_,?_,?_⟩
  · intro p
    rw [affine_bank_contrast]
    simpa only [χ,pstar,affineMoneyCutoff,sub_zero,add_zero,zero_add] using hh.1 p
  · simpa only [χ,pstar,affineMoneyCutoff,sub_zero] using hh.2.1
  · simpa only [χ,pstar,affineMoneyCutoff,sub_zero] using hh.2.2.1
  · simpa only [χ,pstar,affineMoneyCutoff,sub_zero] using hh.2.2.2

/-- A represented finite grid brackets an interpolated cutoff whenever
the tested grid reaches both sides. The nearest tested prices and their
comparison probabilities are derived, including endpoint equality. -/
@[clause "17.10" 33]
theorem result_17_10_33_grid_L619 (grid : Finset ℝ) {χ s u cutoff : ℝ}
    (hχ : 0 < χ) (hs : 0 < s) (hu : u ∈ Ioo (0:ℝ) 1)
    (hlo : ∃ p ∈ grid,p ≤ moneyQuantile cutoff s χ u)
    (hhi : ∃ p ∈ grid,moneyQuantile cutoff s χ u ≤ p) :
    ∃ lo ∈ grid,∃ hi ∈ grid,lo ≤ moneyQuantile cutoff s χ u ∧
      moneyQuantile cutoff s χ u ≤ hi ∧
      (∀ p ∈ grid,p ≤ moneyQuantile cutoff s χ u → p ≤ lo) ∧
      (∀ p ∈ grid,moneyQuantile cutoff s χ u ≤ p → hi ≤ p) ∧
      normalCDF (χ*(cutoff-hi)/s) ≤ u ∧ u ≤ normalCDF (χ*(cutoff-lo)/s) := by
  obtain ⟨lo,hl,hi,hh,hlo,hhi,hmax,hmin⟩ := finite_price_bracket grid _ hlo hhi
  refine ⟨lo,hl,hi,hh,hlo,hhi,hmax,hmin,?_⟩
  have hc : affineMoneyCutoff (χ*cutoff) 0 0 χ=cutoff := by
    simp only [affineMoneyCutoff,add_zero,sub_zero,mul_div_cancel_left₀ _ hχ.ne']
  have h := (affine_money_cutoffs hχ hs (χ*cutoff) 0 0 hu).2.2.2 lo hi
  rw [hc] at h
  exact h hlo hhi

end
end MindFormal.A617Transaction
