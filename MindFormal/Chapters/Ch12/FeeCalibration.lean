import MindFormal.Chapters.Ch12.FeeNative
import MindFormal.Chapters.Ch15.EventError
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Judgment
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- Conditioning a proved numerator error pays the actual completion mass. -/
theorem fee_ratio_error {a q b δ ε : ℝ} (he : ε < 1) (hb : 1-ε ≤ b)
    (hδ : 0 ≤ δ) (error : |a-q*b| ≤ δ) :
    |a/b-q| ≤ δ/(1-ε) := by
  have hp : 0 < 1-ε := sub_pos.mpr he
  have hb0 := hp.trans_le hb
  have id : a/b-q=(a-q*b)/b := by field_simp
  rw [id,abs_div,abs_of_pos hb0]
  exact (div_le_div_of_nonneg_right error hb0.le).trans
    (div_le_div_of_nonneg_left hδ hp hb)

/-- VN9.8. This calculation is used only after the original answer and
rating good event is derived. Failure may depend arbitrarily on the key. -/
theorem fee_conditioning {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D C K good : Set Ω) (hD : MeasurableSet D) (hg : MeasurableSet good)
    (Q : Ω → ℝ) (hQi : IntegrableOn Q D μ)
    (range : ∀ ω ∈ D, Q ω ∈ Icc (1/2:ℝ) 1)
    (q ε dQ : ℝ) (hq : q ∈ Icc (1/2:ℝ) 1) (he : ε < 1) (hdQ : 0 ≤ dQ)
    (mass : 1-ε ≤ μ.real good) (complete : good ⊆ D)
    (same : ∀ ω ∈ good, ω ∈ C ↔ ω ∈ K)
    (rating : ∀ ω ∈ good, |Q ω-q| ≤ dQ) :
    0 < μ.real D ∧
    |μ.real (D ∩ C)/μ.real D-μ.real K| ≤ 2*ε/(1-ε) ∧
    |(∫ ω in D,Q ω ∂μ)/μ.real D-q| ≤ (dQ+ε/2)/(1-ε) ∧
    |((∫ ω in D,Q ω ∂μ)/μ.real D-μ.real (D ∩ C)/μ.real D)-(q-μ.real K)| ≤
      (dQ+(5/2)*ε)/(1-ε) := by
  have hε : 0 ≤ ε := by have := (mass.trans (measureReal_le_one (μ := μ))); linarith
  have hb : 1-ε ≤ μ.real D := mass.trans (measureReal_mono complete)
  have hb1 : μ.real D ≤ 1 := measureReal_le_one
  have hb0 : 0 < μ.real D := (sub_pos.mpr he).trans_le hb
  have bad : μ.real goodᶜ ≤ ε := by
    have := probReal_add_probReal_compl (μ := μ) hg
    linarith
  have error := Transactions.event_error_on_good μ (D ∩ C) K good hg mass (fun ω hω ↦ by
    simp only [mem_inter_iff,complete hω,true_and]
    exact same ω hω)
  have hp0 : 0 ≤ μ.real K := measureReal_nonneg
  have hp1 : μ.real K ≤ 1 := measureReal_le_one
  have hn : |μ.real (D ∩ C)-μ.real K*μ.real D| ≤ 2*ε := by
    have hh := abs_le.mp error
    rw [abs_le]
    constructor <;> nlinarith
  have accuracy := fee_ratio_error he hb (by positivity : 0 ≤ 2*ε) hn
  have deviation : |(∫ ω in D,Q ω ∂μ)-q*μ.real D| ≤ dQ+ε/2 := by
    let f := D.indicator (fun ω ↦ Q ω-q)
    let cap := fun ω : Ω ↦ dQ+goodᶜ.indicator (fun _ ↦ (1/2:ℝ)) ω
    have hc : Integrable cap μ := (integrable_const dQ).add ((integrable_const (1/2:ℝ)).indicator hg.compl)
    have point (ω : Ω) : ‖f ω‖ ≤ cap ω := by
      by_cases hωD : ω ∈ D
      · rw [show f ω=Q ω-q by simp [f,hωD],Real.norm_eq_abs]
        by_cases hωg : ω ∈ good
        · simpa [cap,hωg] using rating ω hωg
        · have hqω := range ω hωD
          have ha : |Q ω-q| ≤ 1/2 := abs_le.mpr
            ⟨by linarith [hq.1,hq.2,hqω.1,hqω.2],by linarith [hq.1,hq.2,hqω.1,hqω.2]⟩
          simpa [cap,hωg] using (ha.trans (by linarith : (1/2:ℝ) ≤ dQ+1/2))
      · have hcap : 0 ≤ cap ω := add_nonneg hdQ (indicator_nonneg (fun _ _ ↦ by norm_num) _)
        simpa [f,hωD] using hcap
    have hh := norm_integral_le_of_norm_le hc (Filter.Eventually.of_forall point)
    rw [integral_add (integrable_const dQ) ((integrable_const (1/2:ℝ)).indicator hg.compl),
      integral_const,integral_indicator hg.compl,setIntegral_const] at hh
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul] at hh
    change |∫ ω, f ω ∂μ| ≤ _ at hh
    dsimp [f] at hh
    rw [integral_indicator hD,integral_sub hQi (integrable_const q),setIntegral_const,smul_eq_mul] at hh
    change |(∫ ω in D,Q ω ∂μ)-μ.real D*q| ≤ dQ+μ.real goodᶜ*(1/2) at hh
    convert hh.trans (show dQ+μ.real goodᶜ*(1/2) ≤ dQ+ε/2 by linarith) using 1; ring_nf
  have confidence := fee_ratio_error he hb (by positivity : 0 ≤ dQ+ε/2) deviation
  refine ⟨hb0,accuracy,confidence,?_⟩
  have hh := Transactions.paired_read_error confidence accuracy
  convert hh using 1; ring_nf

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The original selected first-answer slot. This is a statistic of the
existing record, not a new record or run interface. -/
def feeAnswerRecord (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (fav riv : Ω → Fin N) (r : Ω → ℝ) (ω : Ω) : ActionSlot (Fin N) :=
  E.supportRecord H false (firstNumberIndex ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω)) ω

def feeCompleted (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (fav riv : Ω → Fin N) (r : Ω → ℝ) (slot : Ω → ℕ) (band : Set (Fin N))
    (delay : ℝ) : Set Ω := {ω | ∃ ta tr i j,
      feeAnswerRecord E H fav riv r ω=(ta,Sum.inl i) ∧ i ∈ ({fav ω,riv ω}:Set (Fin N)) ∧
      E.supportRecord H false (slot ω) ω=(tr,Sum.inl j) ∧ j ∈ band ∧
      0 ≤ ta ∧ ta ≤ tr ∧ tr ≤ H ∧ tr ≤ ta+delay}

def feeRating (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (slot : Ω → ℕ) (ell : Fin N → ℝ) (ω : Ω) : ℝ :=
  (E.supportRecord H false (slot ω) ω).2.elim ell (fun _ ↦ 1/2)

end
end MindFormal.Judgment
