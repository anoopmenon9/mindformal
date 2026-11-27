import MindFormal.Chapters.Ch14.RefreshStreamPreparation
import Mathlib.Data.List.Sort

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Agreement and bounded-test total variation for the particular
finite marked stream. The agreement event is measurable in the packet
space; no measurability of a singleton in an uncountable product is used. -/
namespace MindFormal.RefreshStream
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

variable {J : Type*} [MeasurableSpace J]

/-- The actual initial post of the same packet that supplies the times and marks. -/
def initial (p : Sample J) : J := p.2.1

theorem initial_measurable : Measurable (initial (J := J)) := by
  apply Measurable.of_le_map
  change _ ≤ MeasurableSpace.map initial (⨅ n,MeasurableSpace.map (Sigma.mk n) inferInstance)
  rw [MeasurableSpace.map_iInf]
  apply le_iInf
  intro n
  rw [MeasurableSpace.map_comp]
  exact (show Measurable (fun p : Fibre J n ↦ p.1) from measurable_fst).le_map

theorem count_measurable : Measurable (Sigma.fst : Sample J → ℕ) := by
  apply Measurable.of_le_map
  change _ ≤ MeasurableSpace.map Sigma.fst (⨅ n,MeasurableSpace.map (Sigma.mk n) inferInstance)
  rw [MeasurableSpace.map_iInf]
  apply le_iInf
  intro n
  rw [MeasurableSpace.map_comp]
  exact (show Measurable (fun _ : Fibre J n ↦ n) from measurable_const).le_map

/-- The times and their own marks sorted into chronological order.
Sorting permutes whole time/mark pairs, so a mark remains attached to
the event that supplied it. Equal times retain an enumeration convention. -/
def ordered {n : ℕ} (p : Fibre J n) : List (ℝ × J) :=
  (List.ofFn fun i ↦ (p.2.1 i,p.2.2 i)).mergeSort (fun a b ↦ a.1 ≤ b.1)

omit [MeasurableSpace J] in
theorem ordered_perm {n : ℕ} (p : Fibre J n) :
    (ordered p).Perm (List.ofFn fun i ↦ (p.2.1 i,p.2.2 i)) :=
  List.mergeSort_perm _ _

omit [MeasurableSpace J] in
theorem ordered_length {n : ℕ} (p : Fibre J n) : (ordered p).length = n := by
  rw [(ordered_perm p).length_eq,List.length_ofFn]

omit [MeasurableSpace J] in
theorem ordered_times {n : ℕ} (p : Fibre J n) :
    (ordered p).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
  simpa only [ordered,decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun a b : ℝ × J ↦ decide (a.1 ≤ b.1))
      (fun a b c hab hbc ↦ by simpa using le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
      (fun a b ↦ by simpa using le_total a.1 b.1) (List.ofFn fun i ↦ (p.2.1 i,p.2.2 i))

variable [MeasurableSingletonClass J]

/-- A sufficient common-stream agreement event, before applying any
response kernel: the initial post is b and no refresh occurs in [0,2]. -/
def good (b : J) : Set (Sample J) := {p | p.1=0 ∧ initial p=b}

theorem good_measurable (b : J) : MeasurableSet (good b) :=
  (count_measurable (measurableSet_singleton 0)).inter
    (initial_measurable (measurableSet_singleton b))

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- This is pathwise agreement at every declared time, on one common event. -/
theorem agreement_on_good (b : J) {p : Sample J} (hp : p ∈ good b) :
    stream p = fun _ ↦ b := by
  rcases p with ⟨n,p⟩
  rcases hp with ⟨hn,hb⟩
  change n=0 at hn
  subst n
  exact (zero_refresh_stream p).trans (by simpa [initial] using congrArg (fun j _ ↦ j) hb)

/-- The exact agreement-event mass includes the possibility that a
perturbed initial draw also equals b; this is why the eventual bound is a lower bound. -/
theorem good_measure (eps : ℝ≥0) (b : J)
    (mu : Measure J) [IsProbabilityMeasure mu] :
    coupling eps b mu (good b) =
      (poissonMeasure (2*eps)) {0} * initialLaw eps b mu {b} := by
  rw [coupling,Measure.sum_apply _ (good_measurable b)]
  have hp (n : ℕ) :
      Measure.map (Sigma.mk n) (fibreLaw eps b mu n) (good b) =
        if n=0 then initialLaw eps b mu {b} else 0 := by
    rw [Measure.map_apply (packet_measurable n) (good_measurable b)]
    by_cases hn : n=0
    · subst n
      have hs : Sigma.mk 0 ⁻¹' good b =
          ({b} : Set J) ×ˢ (univ : Set ((Fin 0 → ℝ) × (Fin 0 → J))) := by
        ext p
        simp [good,initial]
      rw [hs,fibreLaw,Measure.prod_prod]
      simp
    · have hs : Sigma.mk n ⁻¹' good b = (∅ : Set (Fibre J n)) := by
        ext p
        simp [good,hn]
      simp [hs,hn]
  simp_rw [Measure.smul_apply,smul_eq_mul,hp]
  simp

omit [MeasurableSingletonClass J] in
theorem initial_atom_lower (eps : ℝ≥0) (b : J) (mu : Measure J) :
    ENNReal.ofReal (1-(eps:ℝ)) ≤ initialLaw eps b mu {b} := by
  simp only [initialLaw,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  simp only [Measure.dirac_apply_of_mem (mem_singleton b),mul_one]
  exact le_add_right le_rfl

/-- The source agreement bound, with both endpoint parameters allowed. -/
theorem good_mass_lower (eps : ℝ≥0) (he : eps ≤ 1) (b : J)
    (mu : Measure J) [IsProbabilityMeasure mu] :
    (1-(eps:ℝ))*Real.exp (-2*(eps:ℝ)) ≤ (coupling eps b mu).real (good b) := by
  let := coupling_probability eps he b mu
  have h : (poissonMeasure (2*eps)) {0} * ENNReal.ofReal (1-(eps:ℝ)) ≤
      coupling eps b mu (good b) := by
    rw [good_measure eps b mu]
    gcongr
    exact initial_atom_lower eps b mu
  have hn : 0 ≤ 1-(eps:ℝ) := sub_nonneg.mpr (by exact_mod_cast he)
  have hl : (poissonMeasure (2*eps)) {0} * ENNReal.ofReal (1-(eps:ℝ)) =
      ENNReal.ofReal ((1-(eps:ℝ))*Real.exp (-2*(eps:ℝ))) := by
    simp only [poissonMeasure_singleton,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    simp [mul_comm]
  rw [hl] at h
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) h
  simpa only [measureReal_def,ENNReal.toReal_ofReal (mul_nonneg hn (Real.exp_nonneg _))] using hr

/-- The law is the measurable pushforward of the entire common packet. -/
def law (eps : ℝ≥0) (b : J) (mu : Measure J) : Measure (Icc (0:ℝ) 2 → J) :=
  Measure.map stream (coupling eps b mu)

omit [MeasurableSingletonClass J] in
theorem law_probability (eps : ℝ≥0) (he : eps ≤ 1) (b : J)
    (mu : Measure J) [IsProbabilityMeasure mu] : IsProbabilityMeasure (law eps b mu) := by
  let := coupling_probability eps he b mu
  exact (Measure.isProbabilityMeasure_map_iff stream_measurable.aemeasurable).mpr inferInstance

/-- Bounded tests differ only off the single measurable common agreement
event. This uses the whole history, rather than unrelated one-time couplings. -/
theorem tv_bound (eps : ℝ≥0) (he : eps ≤ 1) (b : J)
    (mu : Measure J) [IsProbabilityMeasure mu] :
    RecordTotalVariation.tv (law eps b mu) (Measure.dirac (fun _ ↦ b)) ≤
      1-(1-(eps:ℝ))*Real.exp (-2*(eps:ℝ)) := by
  let P := coupling eps b mu
  let := coupling_probability eps he b mu
  let := law_probability eps he b mu
  apply RecordTotalVariation.le_of_tests
  intro f hf hb
  have hfi := RecordTotalVariation.integrable_test P (hf.comp stream_measurable)
    (fun p ↦ hb (stream p))
  change Integrable (fun p ↦ f (stream p)) P at hfi
  rw [law,integral_map stream_measurable.aemeasurable hf.aestronglyMeasurable,
    integral_dirac' _ _ hf.stronglyMeasurable]
  have hpoint : ∀ p : Sample J,
      ‖f (stream p)-f (fun _ ↦ b)‖ ≤ (good b)ᶜ.indicator (fun _ ↦ (1:ℝ)) p := by
    intro p
    by_cases hp : p ∈ good b
    · simp [agreement_on_good b hp,hp]
    · have h0 := hb (stream p)
      have h1 := hb (fun _ ↦ b)
      simp only [Real.norm_eq_abs,indicator_of_mem (mem_compl hp)]
      exact abs_le.mpr ⟨by linarith [h0.1,h1.2],by linarith [h0.2,h1.1]⟩
  have hbound := norm_integral_le_of_norm_le
    ((integrable_const (μ := P) (1:ℝ)).indicator (good_measurable b).compl)
      (Eventually.of_forall hpoint)
  rw [integral_sub hfi (integrable_const (f (fun _ ↦ b))),integral_const] at hbound
  simp only [probReal_univ,Real.norm_eq_abs,integral_indicator (good_measurable b).compl,
    setIntegral_const,smul_eq_mul,mul_one,one_mul] at hbound
  have hc := probReal_add_probReal_compl (μ := P) (good_measurable b)
  have hm := good_mass_lower eps he b mu
  change (1-(eps:ℝ))*Real.exp (-2*(eps:ℝ)) ≤ P.real (good b) at hm
  change |(∫ x,f (stream x) ∂P)-f (fun _ ↦ b)| ≤ _
  linarith

end
end MindFormal.RefreshStream
