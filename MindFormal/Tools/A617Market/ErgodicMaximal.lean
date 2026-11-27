import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market.ErgodicAverage
noncomputable section
open Set MeasureTheory Filter Topology
attribute [local instance] Classical.propDecidable

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

def maximum (T : S → S) (f : S → ℝ) : ℕ → S → ℝ
  | 0,_ => 0
  | n+1,x => max 0 (f x+maximum T f n (T x))

omit [MeasurableSpace S] in
theorem maximum_nonnegative (T : S → S) (f : S → ℝ) (n : ℕ) (x : S) :
    0≤ maximum T f n x := by cases n <;> simp [maximum]

omit [MeasurableSpace S] in
theorem maximum_mono (T : S → S) (f : S → ℝ) (x : S) :
    Monotone (fun n ↦ maximum T f n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact maximum_nonnegative T f 1 x
  | succ n ih => exact max_le_max le_rfl (add_le_add le_rfl (ih (T x)))

theorem maximum_measurable {T : S → S} {f : S → ℝ}
    (hT : Measurable T) (hf : Measurable f) (n : ℕ) : Measurable (maximum T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hf.add (ih.comp hT))

theorem maximum_integrable {T : S → S} {f : S → ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (n : ℕ) :
    Integrable (maximum T f n) μ := by
  induction n with
  | zero => exact integrable_const 0
  | succ n ih =>
    exact (integrable_const (μ := μ) (0:ℝ)).sup
      (hf.add (hT.integrable_comp_of_integrable ih))

omit [MeasurableSpace S] in
theorem prefix_le_maximum (T : S → S) (f : S → ℝ) (n : ℕ) (x : S) :
    birkhoffSum T f n x ≤  maximum T f n x := by
  induction n generalizing x with
  | zero => simp [maximum]
  | succ n ih =>
    rw [birkhoffSum_succ_apply']
    exact (add_le_add le_rfl (ih (T x))).trans (le_max_right _ _)

omit [MeasurableSpace S] in
theorem maximum_prefix (T : S → S) (f : S → ℝ) (n : ℕ) (x : S) :
    ∃ k≤n,maximum T f n x=birkhoffSum T f k x := by
  induction n generalizing x with
  | zero => exact ⟨0,le_rfl,by simp [maximum]⟩
  | succ n ih =>
    by_cases hh : f x+maximum T f n (T x)≤0
    · exact ⟨0,Nat.zero_le _,by simp [maximum,max_eq_left hh]⟩
    · obtain ⟨k,hk,he⟩ := ih (T x)
      refine ⟨k+1,Nat.succ_le_succ hk,?_⟩
      rw [maximum,max_eq_right (le_of_not_ge hh),he,birkhoffSum_succ_apply']

/-- The finite Hopf maximal inequality, proved on the actual orbit. -/
theorem finite_maximal {T : S → S} {f : S → ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (hm : Measurable f) (n : ℕ) :
    0≤∫ x,({x | 0< maximum T f n x}).indicator f x ∂μ := by
  let E := {x | 0< maximum T f n x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (maximum_measurable hT.measurable hm n)
  have hi := maximum_integrable hT hf n
  have hcomp : Integrable (fun x ↦ maximum T f n (T x)) μ :=
    hT.integrable_comp_of_integrable hi
  have he : (∫ x,maximum T f n (T x) ∂μ)=∫ x,maximum T f n x ∂μ := by
    calc
      _ = ∫ x,maximum T f n x ∂μ.map T :=
        (integral_map hT.measurable.aemeasurable
          (maximum_measurable hT.measurable hm n).aestronglyMeasurable).symm
      _ = _ := by rw [hT.map_eq]
  have hbound (x : S) : maximum T f n x-maximum T f n (T x)≤E.indicator f x := by
    by_cases hx : x∈E
    · rw [Set.indicator_of_mem hx]
      cases n with
      | zero => simp [E,maximum] at hx
      | succ n =>
        have hp : 0<f x+maximum T f n (T x) := by
          simpa only [E,mem_ofPred_eq,maximum,lt_max_iff,lt_self_iff_false,false_or] using hx
        rw [maximum,max_eq_right hp.le]
        have hh := maximum_mono T f (T x) (Nat.le_succ n)
        linarith
    · rw [Set.indicator_of_notMem hx]
      have hz : maximum T f n x=0 :=
        le_antisymm (le_of_not_gt hx) (maximum_nonnegative T f n x)
      rw [hz,zero_sub]
      exact neg_nonpos.mpr (maximum_nonnegative T f n (T x))
  have hh := integral_mono (hi.sub hcomp) (hf.indicator hE) hbound
  change (∫ x,maximum T f n x-maximum T f n (T x) ∂μ) ≤ _ at hh
  rw [integral_sub hi hcomp,he,sub_self] at hh
  exact hh

/-- The infinite Hopf maximal inequality. No mixing rate is assumed. -/
theorem maximal {T : S → S} {f : S → ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (hm : Measurable f) :
    0≤∫ x,({x | ∃ n,0<birkhoffSum T f n x}).indicator f x ∂μ := by
  let E := {x | ∃ n,0< maximum T f n x}
  have hE : MeasurableSet E := by
    simp only [E,ofPred_exists]
    exact MeasurableSet.iUnion (fun n ↦ measurableSet_lt measurable_const
      (maximum_measurable hT.measurable hm n))
  have hlim : ∀ x,Tendsto (fun n ↦ ({x | 0< maximum T f n x}).indicator f x) atTop
      (𝓝 (E.indicator f x)) := by
    intro x
    by_cases hx : x∈E
    · have hxmem := hx
      obtain ⟨n,hn⟩ := hx
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with k hk
      rw [Set.indicator_of_mem hxmem,Set.indicator_of_mem
        (show x ∈ {x | 0 < maximum T f k x} from
          hn.trans_le (maximum_mono T f x hk))]
    · have hn : ∀ n,¬0< maximum T f n x := by simpa only [E,mem_ofPred_eq,not_exists] using hx
      have heq : (fun n ↦ ({x | 0 < maximum T f n x}).indicator f x) =
          fun _ : ℕ ↦ (0:ℝ) := by
        funext n
        exact Set.indicator_of_notMem
          (show x ∉ {x | 0 < maximum T f n x} from hn n) f
      rw [heq,Set.indicator_of_notMem hx]
      exact tendsto_const_nhds
  have hi := tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
    (fun n ↦ (hm.indicator (measurableSet_lt measurable_const
      (maximum_measurable hT.measurable hm n))).aestronglyMeasurable)
    hf.norm (fun n ↦ .of_forall fun x ↦ by
      by_cases hx : x ∈ {x | 0 < maximum T f n x}
      · simp only [Set.indicator_of_mem hx,le_refl]
      · simp only [Set.indicator_of_notMem hx,norm_zero,norm_nonneg])
    (.of_forall hlim)
  have hnon := le_of_tendsto_of_tendsto tendsto_const_nhds hi
    (.of_forall fun n ↦ finite_maximal hT hf hm n)
  have hsame : E={x | ∃ n,0<birkhoffSum T f n x} := by
    ext x
    constructor
    · rintro ⟨n,hn⟩
      obtain ⟨k,_,he⟩ := maximum_prefix T f n x
      exact ⟨k,he ▸ hn⟩
    · rintro ⟨n,hn⟩
      exact ⟨n,hn.trans_le (prefix_le_maximum T f n x)⟩
  simpa only [hsame] using hnon

end
end MindFormal.A617Market.ErgodicAverage
