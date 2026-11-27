import MindFormal.Tools.A695LogicPaper.ShortQueryTails
import MindFormal.Tools.A695LogicPaper.InferenceEpisodes

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.ShortQuery
noncomputable section
open Set Filter A617Judgment.Episodes
open scoped Topology

theorem positive_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ c*t) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hh : ContinuousAt (fun t : ℝ ↦ c*t) 0 := by fun_prop
    simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0,0 < t from self_mem_nhdsWithin] with t ht
    exact mul_pos hc ht

theorem quadratic_scale {f : ℝ → ℝ} {l c : ℝ}
    (hf : Tendsto (fun t : ℝ ↦ f t/t^2) (𝓝[>] 0) (𝓝 l)) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ f (c*t)/t^2) (𝓝[>] 0) (𝓝 (l*c^2)) := by
  apply ((hf.comp (positive_scale hc)).mul_const (c^2)).congr'
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0,0 < t from self_mem_nhdsWithin] with t ht
  dsimp
  field_simp

def remainder (h : ℝ) : ℝ :=
  thirdTail 1 h/100+h*secondTail 1 h/10000+|secondTail 1 h-h^2/2|/200

theorem remainder_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ remainder h := by
  exact add_nonneg (add_nonneg
    (div_nonneg (thirdTail_nonneg (by norm_num) hh) (by norm_num))
    (div_nonneg (mul_nonneg hh (secondTail_nonneg (by norm_num) hh)) (by norm_num)))
    (div_nonneg (abs_nonneg _) (by norm_num))

theorem remainder_quadratic {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ remainder (c*t)/t^2) (𝓝[>] 0) (𝓝 0) := by
  have h2 := quadratic_scale second_quadratic hc
  have h3 := quadratic_scale third_quadratic hc
  have hc0 : Tendsto (fun t : ℝ ↦ c*t) (𝓝[>] 0) (𝓝 0) := by
    exact (positive_scale hc).mono_right nhdsWithin_le_nhds
  have hd : Tendsto (fun t : ℝ ↦ |secondTail 1 (c*t)/t^2-c^2/2|)
      (𝓝[>] 0) (𝓝 0) := by
    have h2' : Tendsto (fun t : ℝ ↦ secondTail 1 (c*t)/t^2)
        (𝓝[>] 0) (𝓝 (c^2/2)) := by
      convert h2 using 1; norm_num; ring
    have hh := (h2'.sub (tendsto_const_nhds (x := c^2/2))).abs
    convert hh using 1; simp
  have hh := ((h3.div_const 100).add ((hc0.mul h2).div_const 10000)).add (hd.div_const 200)
  have hh' : Tendsto
      (fun t : ℝ ↦ thirdTail 1 (c*t)/t^2/100+
        (c*t)*(secondTail 1 (c*t)/t^2)/10000+
        |secondTail 1 (c*t)/t^2-c^2/2|/200) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,zero_div,mul_zero,zero_add,add_zero] using hh
  apply hh'.congr'
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0,0 < t from self_mem_nhdsWithin] with t ht
  have habs : |secondTail 1 (c*t)-(c*t)^2/2|/t^2=
      |secondTail 1 (c*t)/t^2-c^2/2| := by
    calc
      _ = |(secondTail 1 (c*t)-(c*t)^2/2)/t^2| := by
        rw [abs_div,abs_of_nonneg (sq_nonneg t)]
      _ = _ := by congr 1; field_simp
  calc
    _ = thirdTail 1 (c*t)/t^2/100+(c*t)*(secondTail 1 (c*t)/t^2)/10000+
        (|secondTail 1 (c*t)-(c*t)^2/2|/t^2)/200 := by rw [habs]
    _ = remainder (c*t)/t^2 := by unfold remainder; ring

/-- One strictly positive finite short parameter serves all three
deadline ratios. This proves a finite choice, rather than postulating
the desired twelve signs as a certificate field. -/
theorem finite_deadlines {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℝ,0 < v ∧ v < 1 ∧ ∀ j : Fin 3,
      v/Real.sqrt (Inferences.cut j) < 1 ∧
      remainder (v/Real.sqrt (Inferences.cut j)) < δ*v^2 := by
  have hs (j : Fin 3) : 0 < Real.sqrt (Inferences.cut j) :=
    Real.sqrt_pos.mpr (Inferences.cut_pos j)
  have he (j : Fin 3) : ∀ᶠ v : ℝ in 𝓝[>] 0,
      v/Real.sqrt (Inferences.cut j) < 1 ∧
      remainder (v/Real.sqrt (Inferences.cut j))/v^2 < δ := by
    have hlim := remainder_quadratic (inv_pos.mpr (hs j))
    have hrem : ∀ᶠ v : ℝ in 𝓝[>] 0,
        remainder (v/Real.sqrt (Inferences.cut j))/v^2 < δ := by
      simpa only [div_eq_mul_inv,mul_comm] using hlim.eventually (Iio_mem_nhds hδ)
    have hc : ContinuousAt (fun v : ℝ ↦ v/Real.sqrt (Inferences.cut j)) 0 := by fun_prop
    have hlt : ∀ᶠ v : ℝ in 𝓝[>] 0,v/Real.sqrt (Inferences.cut j) < 1 := by
      apply (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds ?_)
      simp
    exact hlt.and hrem
  have hall : ∀ᶠ v : ℝ in 𝓝[>] 0,∀ j : Fin 3,
      v/Real.sqrt (Inferences.cut j) < 1 ∧
      remainder (v/Real.sqrt (Inferences.cut j))/v^2 < δ := Filter.eventually_all.mpr he
  have hpos : ∀ᶠ v : ℝ in 𝓝[>] 0,0 < v := self_mem_nhdsWithin
  have hsmall : ∀ᶠ v : ℝ in 𝓝[>] 0,v < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨v,hv,hv1,hall⟩ := (hpos.and (hsmall.and hall)).exists
  refine ⟨v,hv,hv1,fun j ↦ ⟨(hall j).1,?_⟩⟩
  exact (div_lt_iff₀ (pow_pos hv 2)).mp (hall j).2

end
end MindFormal.A695LogicPaper.ShortQuery
