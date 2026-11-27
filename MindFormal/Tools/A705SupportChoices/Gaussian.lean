import MindFormal.Tools.A705SupportChoices.Retained

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16 §5, FM1.7: the named scalar comparison with retained independent centered
Gaussian contrast increments of variance `ς²` per block, from a deterministic
preparation. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The nonnegative square `x²`. -/
def sqNN (x : ℝ) : ℝ≥0 := ⟨x ^ 2, sq_nonneg x⟩

@[simp] theorem sqNN_coe (x : ℝ) : (sqNN x : ℝ) = x ^ 2 := rfl

/-- Finite weighted sums of independent centered Gaussians are centered Gaussian with
the summed weighted variance. -/
theorem weighted_gaussian (ξ : ℕ → Ω → ℝ) (v : ℝ≥0)
    (hξ : ∀ k, HasLaw (ξ k) (gaussianReal 0 v) μ) (hind : iIndepFun ξ μ) (c : ℕ → ℝ)
    (s : Finset ℕ) :
    HasLaw (fun ω ↦ ∑ k ∈ s, c k * ξ k ω)
      (gaussianReal 0 (∑ k ∈ s, sqNN (c k) * v)) μ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  | insert i s hi ih =>
    have hg : iIndepFun (fun k ω ↦ c k * ξ k ω) μ :=
      hind.comp (fun k x ↦ c k * x) (fun k ↦ measurable_const.mul measurable_id)
    have hind' := hg.indepFun_finsetSum_of_notMem₀
      (fun k ↦ (hξ k).aemeasurable.const_mul (c k)) hi
    have hsum_eq : (∑ j ∈ s, fun ω ↦ c j * ξ j ω) = fun ω ↦ ∑ j ∈ s, c j * ξ j ω := by
      ext ω; simp [Finset.sum_apply]
    rw [hsum_eq] at hind'
    have hci : HasLaw (fun ω ↦ c i * ξ i ω) (gaussianReal 0 (sqNN (c i) * v)) μ := by
      have h := gaussianReal_const_mul (hξ i) (c i)
      rw [mul_zero] at h
      exact h
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind' ih hci
    refine ⟨(ih.aemeasurable.add hci.aemeasurable).congr (ae_of_all _ fun ω ↦ ?_), ?_⟩
    · simp [sum_insert hi, add_comm]
    · have heq : (fun ω ↦ ∑ k ∈ insert i s, c k * ξ k ω) =
          (fun ω ↦ ∑ k ∈ s, c k * ξ k ω) + fun ω ↦ c i * ξ i ω := by
        ext ω; simp [sum_insert hi, add_comm]
      rw [heq, hmap, sum_insert hi, add_zero, add_comm]

/-- The noisy block recursion `V(ℓ+1) = ϱV(ℓ) + (1-ϱ)bΔ + ξ_ℓ`. -/
def noisyRetained (ρ b Δ V0 : ℝ) (ξ : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ V0
  | l + 1 => fun ω ↦ ρ * noisyRetained ρ b Δ V0 ξ l ω + (1 - ρ) * b * Δ + ξ l ω

omit [MeasurableSpace Ω] in
theorem noisyRetained_eq (ρ b Δ V0 : ℝ) (ξ : ℕ → Ω → ℝ) (l : ℕ) (ω : Ω) :
    noisyRetained ρ b Δ V0 ξ l ω =
      retained ρ b Δ V0 l + ∑ k ∈ range l, ρ ^ (l - 1 - k) * ξ k ω := by
  induction l with
  | zero => simp [noisyRetained, retained]
  | succ l ih =>
    simp only [noisyRetained, ih, retained, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, one_mul, mul_add, mul_sum]
    have : ∀ k ∈ range l, ρ * (ρ ^ (l - 1 - k) * ξ k ω) = ρ ^ (l - k) * ξ k ω := by
      intro k hk
      have hk' : k < l := mem_range.mp hk
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
    rw [sum_congr rfl this]
    ring

/-- FM1.7's block variance `s²(ℓ) = ς² Σ_{k<ℓ} ϱ^{2k} = ς²(1-ϱ^{2ℓ})/(1-ϱ²)`. -/
theorem variance_sum {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (v : ℝ) (l : ℕ) :
    ∑ k ∈ range l, (ρ ^ (l - 1 - k)) ^ 2 * v = v * (1 - ρ ^ (2 * l)) / (1 - ρ ^ 2) := by
  have h1 : ∑ k ∈ range l, (ρ ^ (l - 1 - k)) ^ 2 = ∑ k ∈ range l, (ρ ^ 2) ^ k := by
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [← pow_mul, ← pow_mul, mul_comm]
    congr 1
    omega
  rw [← sum_mul, h1, geom_sum_eq hρ, ← pow_mul]
  have : (1 : ℝ) - ρ ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  field_simp
  ring

/-- FM1.7: from a deterministic preparation the noisy comparison after `ℓ` blocks is
Gaussian with mean FM1.3 and variance `ς²(1-ϱ^{2ℓ})/(1-ϱ²)`. -/
theorem noisy_law (ρ b Δ V0 : ℝ) (ξ : ℕ → Ω → ℝ) (v : ℝ≥0)
    (hξ : ∀ k, HasLaw (ξ k) (gaussianReal 0 v) μ) (hind : iIndepFun ξ μ) (l : ℕ) :
    HasLaw (noisyRetained ρ b Δ V0 ξ l)
      (gaussianReal (retained ρ b Δ V0 l)
        (∑ k ∈ range l, sqNN (ρ ^ (l - 1 - k)) * v)) μ := by
  have hw := weighted_gaussian ξ v hξ hind (fun k ↦ ρ ^ (l - 1 - k)) (range l)
  have ha := gaussianReal_add_const hw (retained ρ b Δ V0 l)
  rw [zero_add] at ha
  have heq : noisyRetained ρ b Δ V0 ξ l =
      fun ω ↦ (∑ k ∈ range l, ρ ^ (l - 1 - k) * ξ k ω) + retained ρ b Δ V0 l := by
    funext ω; rw [noisyRetained_eq]; ring
  rw [heq]
  exact ha

omit [IsProbabilityMeasure μ] in
/-- FM1.7's probability: a Gaussian comparison with mean `m₀` and positive variance
`w` exceeds `m` with probability `Φ((m₀-m)/√w)`, `Φ` the standard normal CDF. -/
theorem prob_exceeds (X : Ω → ℝ) (m0 : ℝ) (w : ℝ≥0) (hw : 0 < w)
    (hX : HasLaw X (gaussianReal m0 w) μ) (m : ℝ) :
    μ.real {ω | m < X ω} = cdf (gaussianReal 0 1) ((m0 - m) / Real.sqrt w) := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr (by exact_mod_cast hw)
  set c : ℝ := -1 / Real.sqrt w
  have hY := gaussianReal_add_const (gaussianReal_const_mul hX c) (m0 / Real.sqrt w)
  change HasLaw _ (gaussianReal _ (sqNN c * w)) μ at hY
  have hmean : c * m0 + m0 / Real.sqrt w = 0 := by simp only [c]; field_simp; ring
  have hvar : sqNN c * w = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, sqNN_coe, NNReal.coe_one, c]
    rw [div_pow, Real.sq_sqrt (NNReal.coe_nonneg w)]
    field_simp
  rw [hmean, hvar] at hY
  have hset : {ω | m < X ω} =
      (fun ω ↦ c * X ω + m0 / Real.sqrt w) ⁻¹' Set.Iio ((m0 - m) / Real.sqrt w) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, c]
    rw [div_mul_eq_mul_div, neg_one_mul, neg_div, ← sub_eq_neg_add, div_sub_div_same,
      div_lt_div_iff_of_pos_right hs]
    constructor <;> intro h <;> linarith
  rw [hset, ← map_measureReal_apply_of_aemeasurable hY.aemeasurable measurableSet_Iio, hY.map_eq,
    cdf_eq_real]
  have hnull : gaussianReal 0 1 {(m0 - m) / Real.sqrt w} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
  simp only [Measure.real]
  rw [measure_congr (Iio_ae_eq_Iic' hnull)]

omit [IsProbabilityMeasure μ] in
theorem increment_cov (ξ : ℕ → Ω → ℝ) (v : ℝ≥0)
    (hξ : ∀ k, HasLaw (ξ k) (gaussianReal 0 v) μ) (hind : iIndepFun ξ μ) (k j : ℕ) :
    cov[ξ k, ξ j; μ] = if k = j then (v : ℝ) else 0 := by
  have hL (k : ℕ) : MemLp (ξ k) 2 μ := (hξ k).memLp (memLp_id_gaussianReal' 2 (by simp))
  split_ifs with h
  · subst h
    rw [covariance_self (hξ k).aemeasurable, (hξ k).variance_eq, variance_id_gaussianReal]
  · exact (hind.indepFun h).covariance_eq_zero (hL k) (hL j)

/-- FM1.7's covariance: `Cov(V(ℓ),V(l)) = ϱ^{|ℓ-l|} s²(min(ℓ,l))`. -/
theorem noisy_cov (ρ b Δ V0 : ℝ) (ξ : ℕ → Ω → ℝ) (v : ℝ≥0)
    (hξ : ∀ k, HasLaw (ξ k) (gaussianReal 0 v) μ) (hind : iIndepFun ξ μ) (l l' : ℕ) :
    cov[noisyRetained ρ b Δ V0 ξ l, noisyRetained ρ b Δ V0 ξ l'; μ] =
      ρ ^ (max l l' - min l l') *
        ∑ k ∈ range (min l l'), (ρ ^ (min l l' - 1 - k)) ^ 2 * (v : ℝ) := by
  have hL (k : ℕ) : MemLp (ξ k) 2 μ := (hξ k).memLp (memLp_id_gaussianReal' 2 (by simp))
  have hS (m : ℕ) : MemLp (fun ω ↦ ∑ k ∈ range m, ρ ^ (m - 1 - k) * ξ k ω) 2 μ := by
    have h := memLp_finsetSum' (range m) fun k (_ : k ∈ range m) ↦ (hL k).const_mul (ρ ^ (m - 1 - k))
    convert h using 1
    ext ω; simp [Finset.sum_apply]
  have hfun (m : ℕ) : noisyRetained ρ b Δ V0 ξ m =
      fun ω ↦ retained ρ b Δ V0 m + ∑ k ∈ range m, ρ ^ (m - 1 - k) * ξ k ω := by
    funext ω; exact noisyRetained_eq ρ b Δ V0 ξ m ω
  rw [hfun, hfun, covariance_const_add_left ((hS l).integrable one_le_two),
    covariance_const_add_right ((hS l').integrable one_le_two),
    covariance_fun_sum_fun_sum' (fun k _ ↦ (hL k).const_mul _) (fun k _ ↦ (hL k).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, increment_cov ξ v hξ hind,
    mul_ite, mul_zero, sum_ite_eq, mem_range]
  rw [← sum_filter]
  have hfilter : (range l).filter (fun k ↦ k < l') = range (min l l') := by
    ext k; simp [lt_min_iff]
  rw [hfilter, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k < min l l' := mem_range.mp hk
  have hkl : k < l := lt_of_lt_of_le hk' (min_le_left _ _)
  have hkl' : k < l' := lt_of_lt_of_le hk' (min_le_right _ _)
  rw [← pow_mul, ← mul_assoc, ← pow_add]
  have he : l' - 1 - k + (l - 1 - k) = max l l' - min l l' + (min l l' - 1 - k) * 2 := by
    rcases le_total l l' with h | h
    · rw [max_eq_right h, min_eq_left h]; omega
    · rw [max_eq_left h, min_eq_right h]; omega
  rw [he, pow_add]
  ring

end
end MindFormal.A705SupportChoices
