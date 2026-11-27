import MindFormal.Tools.A654StandardsWhole.Sampling
import MindFormal.Tools.A640Standards.KernelError
import MindFormal.Tools.A640Standards.HistoryRegret

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory A640Standards
open scoped BigOperators NNReal

theorem conditioned_integral {R : Type*} [MeasurableSpace R]
    (ρ : Measure R) (complete : Set R) (hc : MeasurableSet complete) (f : R → ℝ) :
    (∫ r, f r ∂(cond ρ complete))=
      (∫ r, complete.indicator f r ∂ρ)/ρ.real complete := by
  rw [ProbabilityTheory.cond,integral_smul_measure,← integral_indicator hc]
  simp only [ENNReal.toReal_inv,smul_eq_mul,measureReal_def,div_eq_mul_inv]
  ring

theorem expectation_from_event {R : Type*} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] (f : R → ℝ) (hf : Measurable f)
    (bounds : ∀ r, f r ∈ Icc (0 : ℝ) 1) {reference error δ : ℝ}
    (href : reference ∈ Icc (0 : ℝ) 1) (he : 0 ≤ error)
    (good : Set R) (hg : MeasurableSet good) (hbad : ρ.real goodᶜ ≤ δ)
    (enclosure : ∀ r ∈ good, |f r - reference| ≤ error) :
    |(∫ r, f r ∂ρ)-reference| ≤ error+δ := by
  have hi := KernelError.bounded_integrable ρ f hf
    (fun r ↦ (bounds r).1) (fun r ↦ (bounds r).2)
  have hb : Integrable (goodᶜ.indicator (fun _ : R ↦ (1 : ℝ))) ρ :=
    (integrable_const 1).indicator hg.compl
  have hp (r) : |f r-reference| ≤ error+goodᶜ.indicator (fun _ ↦ (1 : ℝ)) r := by
    by_cases hr : r ∈ good
    · simpa only [indicator_of_notMem (show r ∉ goodᶜ from not_not.mpr hr),add_zero]
        using enclosure r hr
    · rw [indicator_of_mem hr]
      rw [abs_le]
      constructor <;> linarith [(bounds r).1,(bounds r).2,href.1,href.2]
  have hh := integral_mono (hi.sub (integrable_const reference)).abs
    ((integrable_const error).add hb) hp
  change (∫ r, |f r-reference| ∂ρ) ≤
    ∫ r, error+goodᶜ.indicator (fun _ ↦ (1 : ℝ)) r ∂ρ at hh
  rw [integral_add (integrable_const _) hb,integral_const,probReal_univ,one_smul,
    integral_indicator_const (1 : ℝ) hg.compl,smul_eq_mul,mul_one] at hh
  have hn := norm_integral_le_integral_norm (f := fun r ↦ f r-reference) (μ := ρ)
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at hn
  simp only [Real.norm_eq_abs] at hn
  linarith

/-- All finite observables are sampled together with the same completion
flag. Counts are normalized by the sample count before the ratio is formed. -/
def completeObservable {R Q : Type*} (complete : Set R) (f : Q → R → ℝ) :
    Option Q → R → ℝ
  | none => complete.indicator (fun _ ↦ 1)
  | some q => complete.indicator (f q)

theorem complete_sampling {Ξ R I Q : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace R] [Fintype I] [Nonempty I] [Fintype Q]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (ρ : Measure R) [IsProbabilityMeasure ρ]
    (Z : I → Ξ → R) (hm : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z ν) (law : ∀ i, HasLaw (Z i) ρ ν)
    (complete : Set R) (hc : MeasurableSet complete)
    (positive : 0 < ρ.real complete) (f : Q → R → ℝ)
    (hf : ∀ q, Measurable (f q)) (bounds : ∀ q r, f q r ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 ≤ ε) (small : ε < ρ.real complete) :
    ∃ good : Set Ξ, MeasurableSet good ∧
      1-min 1 (((Fintype.card Q : ℝ)+1)*2*
        Real.exp (-2*(Fintype.card I : ℝ)*ε^2)) ≤ ν.real good ∧
      ∀ ω ∈ good,
        |empirical Z (completeObservable complete f none) ω-ρ.real complete| < ε ∧
        0 < empirical Z (completeObservable complete f none) ω ∧
        ∀ q,
          |empirical Z (completeObservable complete f (some q)) ω-
            ∫ r, complete.indicator (f q) r ∂ρ| < ε ∧
          |empirical Z (completeObservable complete f (some q)) ω /
              empirical Z (completeObservable complete f none) ω-
            (∫ r, complete.indicator (f q) r ∂ρ)/ρ.real complete| ≤
              2*ε/(ρ.real complete-ε) := by
  have hfm (q : Option Q) : Measurable (completeObservable complete f q) := by
    cases q with
    | none => exact measurable_const.indicator hc
    | some q => exact (hf q).indicator hc
  have hfb (q : Option Q) (r : R) :
      completeObservable complete f q r ∈ Icc (0 : ℝ) 1 := by
    cases q with
    | none => by_cases hr : r ∈ complete <;> simp [completeObservable,hr]
    | some q =>
      by_cases hr : r ∈ complete
      · simpa [completeObservable,hr] using bounds q r
      · simp [completeObservable,hr]
  obtain ⟨good,hg,hp,hh⟩ := sampled_record_event ν ρ Z hm hind law
    (completeObservable complete f) hfm hfb hε
  have hd : (∫ r, completeObservable complete f none r ∂ρ)=ρ.real complete := by
    simp only [completeObservable,integral_indicator_const (1 : ℝ) hc,smul_eq_mul,mul_one]
  refine ⟨good,hg,by simpa only [Fintype.card_option,Nat.cast_add,Nat.cast_one] using hp,
    fun ω hω ↦ ?_⟩
  have hden := hh ω hω none
  rw [hd] at hden
  have hnum (q) := hh ω hω (some q)
  have ha (q) : (∫ r, complete.indicator (f q) r ∂ρ) ∈ Icc 0 (ρ.real complete) := by
    have hi := KernelError.bounded_integrable ρ (f q) (hf q)
      (fun r ↦ (bounds q r).1) (fun r ↦ (bounds q r).2)
    refine ⟨integral_nonneg (fun r ↦ indicator_nonneg (fun r _ ↦ (bounds q r).1) r),?_⟩
    have hh := integral_mono (hi.indicator hc) ((integrable_const (1 : ℝ)).indicator hc)
      (fun r ↦ by
        by_cases hr : r ∈ complete
        · simpa only [indicator_of_mem hr] using (bounds q r).2
        · simp only [indicator_of_notMem hr,le_refl])
    simpa only [integral_indicator_const (1 : ℝ) hc,smul_eq_mul,mul_one] using hh
  have hr (q) := conditional_ratio positive hε small (ha q) (hnum q).le hden.le
  exact ⟨hden,by linarith [(abs_lt.mp hden).1],
    fun q ↦ ⟨hnum q,(hr q).2⟩⟩

end
end MindFormal.A654StandardsWhole
