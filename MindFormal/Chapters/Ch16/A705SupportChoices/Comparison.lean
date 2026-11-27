import MindFormal.Tools.A705SupportChoices.Retained
import MindFormal.Tools.A705SupportChoices.Gaussian
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16 (supporting, ORDER L708) §3--§4: the named retained-value comparison.
The weight threshold, the duration, the seed's separate retention and the
one-mind specialization are different tests of the same scalar comparison; it
holds the gain, the quiet focus and the averaged scalar value only as a
reference, which §5 transfers to the native minds. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open scoped BigOperators
open Finset

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- 19.16.6, FM1.3; ORDER L708. In the named retained-value comparison, the coordination
return table `Σ_{j≠i}γ_ij1[a_i=a_j] - c_i1[a_i=new]` against the partners' retained
commitments `S` gives learner `i` the experienced new-minus-old contrast
`Δ_i(S) = 2Σ_{j∈S∖{i}}γ_ij - Γ_i - c_i`; the block recursion with retention `ϱ` and
payoff-to-value factor `b` has `V_i(ℓ) = ϱ^ℓ V_i(0) + (1-ϱ^ℓ) b Δ_i(S)`; and for an
unseeded learner `i ∉ S` starting at `-d` (`0<ϱ<1`, `b>0`, `ℓ≥1`) the contrast is
strictly positive exactly when the received weight exceeds
`(Γ_i+c_i)/2 + ϱ^ℓ d/(2b(1-ϱ^ℓ))`. -/
@[clause "19.16" 6]
theorem result_19_16_6_L708 (γ : M → M → ℝ) (c : M → ℝ) (S : Finset M) :
    (∀ i, coordinationPayoff γ c (Function.update (fun j ↦ decide (j ∈ S)) i true) i -
      coordinationPayoff γ c (Function.update (fun j ↦ decide (j ∈ S)) i false) i =
        2 * ∑ j ∈ S.erase i, γ i j - ∑ j ∈ univ.erase i, γ i j - c i) ∧
    (∀ ρ b Δ V0 : ℝ, ∀ l, retained ρ b Δ V0 l = ρ ^ l * V0 + (1 - ρ ^ l) * b * Δ) ∧
    (∀ i, i ∉ S → ∀ ρ b d : ℝ, 0 < ρ → ρ < 1 → 0 < b → ∀ l, 1 ≤ l →
      (0 < retained ρ b (contrast γ c S i) (-d) l ↔
        (∑ j ∈ univ.erase i, γ i j + c i) / 2 + ρ ^ l * d / (2 * b * (1 - ρ ^ l)) <
          ∑ j ∈ S, γ i j)) :=
  ⟨fun i ↦ payoff_contrast γ c S i, retained_eq,
    fun _ hi _ _ _ h0 h1 hb _ hl ↦ threshold_iff γ c S hi h0 h1 hb hl⟩

/-- 19.16.7, FM1.4--FM1.5; ORDER L708. The same comparison separately gives the
duration: for `Δ > 0` the least number of complete blocks making the initially
negative contrast strictly positive is `1 + ⌊log(bΔ/(d+bΔ))/log ϱ⌋` (strict
rounding), and for `Δ ≤ 0` it is never positive. With equal weights, cost and
`b, d, ϱ`, a remaining receiver crosses by block `ℓ` exactly when
`|S| > h_ℓ = (γ(𝔫-1)+c+ϱ^ℓ d/(b(1-ϱ^ℓ)))/(2γ)`, i.e. `|S| ≥ max{0,1+⌊h_ℓ⌋}`; if that
integer exceeds `𝔫-1`, no coalition leaving a receiver suffices at that duration. -/
@[clause "19.16" 7]
theorem result_19_16_7_L708 :
    (∀ ρ b Δ d : ℝ, 0 < ρ → ρ < 1 → 0 < b → 0 < Δ → 0 < d → ∀ l : ℕ,
      0 < retained ρ b Δ (-d) l ↔ 1 + ⌊Real.log (b * Δ / (d + b * Δ)) / Real.log ρ⌋₊ ≤ l) ∧
    (∀ ρ b Δ d : ℝ, 0 < ρ → ρ < 1 → 0 < b → Δ ≤ 0 → 0 < d → ∀ l : ℕ,
      retained ρ b Δ (-d) l < 0) ∧
    (∀ γ c ρ b d : ℝ, 0 < γ → 0 < ρ → ρ < 1 → 0 < b → ∀ (S : Finset M) (i : M), i ∉ S →
      ∀ l, 1 ≤ l →
      ((0 < retained ρ b (contrast (fun _ _ ↦ γ) (fun _ ↦ c) S i) (-d) l ↔
          sizeThreshold γ c d b ρ (Fintype.card M) l < S.card) ∧
        (sizeThreshold γ c d b ρ (Fintype.card M) l < S.card ↔
          leastSize (sizeThreshold γ c d b ρ (Fintype.card M) l) ≤ S.card)) ∧
      ((Fintype.card M : ℤ) - 1 < leastSize (sizeThreshold γ c d b ρ (Fintype.card M) l) →
        ¬ 0 < retained ρ b (contrast (fun _ _ ↦ γ) (fun _ ↦ c) S i) (-d) l)) := by
  refine ⟨fun ρ b Δ d h0 h1 hb hΔ hd l ↦ least_blocks h0 h1 hb hΔ hd l,
    fun ρ b Δ d h0 h1 hb hΔ hd l ↦ never_blocks h0 h1 hb hΔ hd l, ?_⟩
  intro γ c ρ b d hγ h0 h1 hb S i hi l hl
  have hw := equal_weight_iff (c := c) (d := d) hγ h0 h1 hb S hi hl
  refine ⟨hw, fun hbig hpos ↦ ?_⟩
  have hle := hw.2.mp (hw.1.mp hpos)
  have hcard : S.card ≤ Fintype.card M - 1 := by
    have : S ⊆ univ.erase i := fun j hj ↦ mem_erase.mpr ⟨fun h ↦ hi (h ▸ hj), mem_univ j⟩
    have := card_le_card this
    rwa [card_erase_of_mem (mem_univ i), card_univ] at this
  have hpos' : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨i⟩
  have : (S.card : ℤ) ≤ (Fintype.card M : ℤ) - 1 := by omega
  linarith

/-- 19.16.8, FM1.6; ORDER L708. The seed group's own retention is a separate test:
a seed starting at `d_seed` has `V_i(l) = ϱ^l d_seed + (1-ϱ^l) b Δ_i(S)`, which must
stay positive at every tested release; with fixed forcing the path is monotone, so
its minimum over a release interval is at an endpoint; after everyone changes the
contrast is `Γ_i - c_i` and the all-old contrast `-Γ_i - c_i` has a strictly
negative fixed point when `Γ_i + c_i > 0`; faster learning erases a seed with a
negative own contrast faster; and the receivers' test does not imply it: with five
equal-weight minds, cost one, `ϱ = 1/2`, `b = 1`, two blocks and three seeds, every
receiver starting at `-1/4` reaches `11/16 > 0` while every seed starting at `1/4`
falls to `-11/16 < 0`. -/
@[clause "19.16" 8]
theorem result_19_16_8_L708 :
    (∀ ρ b Δ d : ℝ, ∀ l, retained ρ b Δ d l = ρ ^ l * d + (1 - ρ ^ l) * b * Δ) ∧
    (∀ ρ b Δ V0 : ℝ, 0 ≤ ρ → ρ ≤ 1 → ∀ l L : ℕ, l ≤ L →
      min (retained ρ b Δ V0 0) (retained ρ b Δ V0 L) ≤ retained ρ b Δ V0 l) ∧
    (∀ (γ : M → M → ℝ) (c : M → ℝ) (i : M) (ρ b : ℝ), 0 < b →
      contrast γ c univ i = totalWeight γ i - c i ∧ contrast γ c ∅ i = -totalWeight γ i - c i ∧
      (0 < totalWeight γ i + c i → b * contrast γ c ∅ i < 0) ∧
      ∀ V, ρ * V + (1 - ρ) * b * contrast γ c univ i = V → ρ ≠ 1 → V = b * contrast γ c univ i) ∧
    (∀ ρ ρ' b Δ d : ℝ, 0 ≤ ρ' → ρ' < ρ → b * Δ < d → ∀ l, 1 ≤ l →
      retained ρ' b Δ d l < retained ρ b Δ d l) ∧
    (let S : Finset (Fin 5) := {0, 1, 2}
     (∀ i ∉ S, 0 < retained (1 / 2) 1 (contrast (fun _ _ ↦ 1) (fun _ ↦ 1) S i) (-1 / 4) 2) ∧
     ∀ i ∈ S, retained (1 / 2) 1 (contrast (fun _ _ ↦ 1) (fun _ ↦ 1) S i) (1 / 4) 2 = -11 / 16) := by
  refine ⟨seed_retained, fun ρ b Δ V0 h0 h1 l L hlL ↦ endpoint_minimum h0 h1 hlL,
    fun γ c i ρ b hb ↦ regimes γ c i hb, fun ρ ρ' b Δ d h0 hlt hneg l hl ↦ faster_erases h0 hlt hneg hl, ?_⟩
  intro S
  have hu : ∀ i : Fin 5, (univ.erase i).card = 4 := by decide
  have h3o : ∀ i ∉ ({0, 1, 2} : Finset (Fin 5)), (({0, 1, 2} : Finset (Fin 5)).erase i).card = 3 := by
    decide
  have h3i : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), (({0, 1, 2} : Finset (Fin 5)).erase i).card = 2 := by
    decide
  simp only [retained_eq, contrast, totalWeight, S, sum_const, nsmul_eq_mul, mul_one]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [h3o i hi, hu]; norm_num
  · rw [h3i i hi, hu]; norm_num

/-- 19.16.11; ORDER L708. The one-mind, multiple-content specialization: with `N`
alternative contents in one mind, equal held internal relations `W > 0`, fixed
common input `I` and its own fixed external load `ℋ > 0` (its own complete pool),
`ϑ = g + x^need` with `Nϑ < 1`, and `m` alternatives at the requirement, the common
target `[(I+Wm x^need)/(ℋ+N(I+Wm x^need)) - g]_+` exceeds the requirement exactly when
`m > [ϑℋ/(1-Nϑ) - I]/(W x^need)`, whose least natural solution is
`max{0, 1+⌊·⌋}` (11.14's count, with its zero convention). It is not the
substitution `𝔫 = 1` into the peer calendar: with one mind, cost `c ≥ 0` and old
advantage `d > 0`, FM1.5's least size exceeds `𝔫 - 1 = 0`, so that calendar never
recruits, while the one-mind threshold is met for large `m`. -/
@[clause "19.16" 11]
theorem result_19_16_11_L708 :
    (∀ (I W H g x : ℝ) (Nc : ℕ) (m : ℝ), 0 < W → 0 < x → 0 < H → 0 ≤ I → 0 ≤ m →
      (Nc : ℝ) * (g + x) < 1 →
      (x < max ((I + W * m * x) / (H + Nc * (I + W * m * x)) - g) 0 ↔
        ((g + x) * H / (1 - Nc * (g + x)) - I) / (W * x) < m)) ∧
    (∀ (h : ℝ) (m : ℕ), h < m ↔ leastSize h ≤ m) ∧
    (∀ (γ c ρ b d : ℝ), 0 < γ → 0 ≤ c → 0 < d → 0 < ρ → ρ < 1 → 0 < b → ∀ l, 1 ≤ l →
      (1 : ℤ) ≤ leastSize (sizeThreshold γ c d b ρ 1 l) ∧
      ∀ (S : Finset Unit) (i : Unit), i ∉ S →
        ¬ 0 < retained ρ b (contrast (fun _ _ ↦ γ) (fun _ ↦ c) S i) (-d) l) := by
  refine ⟨fun I W H g x Nc m hW hx hH hI hm hN ↦ ?_, leastSize_iff, ?_⟩
  · have hz : 0 ≤ I + W * m * x := by positivity
    have hP : 0 < H + Nc * (I + W * m * x) := by positivity
    have hq : 0 < 1 - Nc * (g + x) := by linarith
    have hWx : 0 < W * x := mul_pos hW hx
    constructor
    · intro h
      have h1 : x < (I + W * m * x) / (H + Nc * (I + W * m * x)) - g := by
        rcases le_or_gt ((I + W * m * x) / (H + Nc * (I + W * m * x)) - g) 0 with h0 | h0
        · rw [max_eq_right h0] at h; linarith
        · rwa [max_eq_left h0.le] at h
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hP] at h1
      rw [div_lt_iff₀ hWx, sub_lt_iff_lt_add, div_lt_iff₀ hq]
      nlinarith
    · intro h
      rw [div_lt_iff₀ hWx, sub_lt_iff_lt_add, div_lt_iff₀ hq] at h
      have h1 : x < (I + W * m * x) / (H + Nc * (I + W * m * x)) - g := by
        rw [lt_sub_iff_add_lt, lt_div_iff₀ hP]
        nlinarith
      exact h1.trans_le (le_max_left _ _)
  · intro γ c ρ b d hγ hc hd h0 h1 hb l hl
    have hp : ρ ^ l < 1 := pow_lt_one₀ h0.le h1 (by omega)
    have hpos : 0 < sizeThreshold γ c d b ρ 1 l := by
      unfold sizeThreshold
      apply div_pos _ (by positivity)
      have : 0 < ρ ^ l * d / (b * (1 - ρ ^ l)) :=
        div_pos (mul_pos (pow_pos h0 l) hd) (mul_pos hb (by linarith))
      push_cast; linarith
    refine ⟨?_, fun S i hi hlt ↦ ?_⟩
    · have h0' : ¬ leastSize (sizeThreshold γ c d b ρ 1 l) ≤ ((0 : ℕ) : ℤ) := fun h ↦
        (not_lt.mpr hpos.le) (by exact_mod_cast (leastSize_iff _ 0).mpr h)
      push_cast at h0'; omega
    · have hS : S = ∅ := by
        ext j; simp only [Finset.notMem_empty, iff_false]
        intro hj; exact hi (Subsingleton.elim j i ▸ hj)
      have hw := (equal_weight_iff (c := c) (d := d) hγ h0 h1 hb S hi hl).1.mp hlt
      rw [hS] at hw
      simp only [Fintype.card_unit, card_empty, CharP.cast_eq_zero] at hw
      linarith

/-- 19.16.12, §5 (FM1.7 and the finite transfer); ORDER L708. In the named scalar
comparison with a deterministic preparation and retained independent centered
Gaussian contrast increments of variance `ς²` per block: after `ℓ` blocks the
comparison is Gaussian with mean FM1.3 and variance
`s²(ℓ) = ς²Σ_{k<ℓ}ϱ^{2k} = ς²(1-ϱ^{2ℓ})/(1-ϱ²)`; it exceeds `m` with probability
`Φ((EV(ℓ)-m)/s(ℓ))`; and `Cov(V(ℓ),V(l)) = ϱ^{|ℓ-l|}s²(min(ℓ,l))`, so tested releases
are jointly Gaussian and correlated. Independent reads across minds multiply for one
common read. For the native run, a stopped enclosure of mass `1-Q_H` on which every
value coordinate is within `E_H` makes every value difference cost `2E_H`; when every
contrast margin is at least `2E_H`, the actual native contrasts keep their signs with
probability at least `1 - (Q_H + Σ_i P(reference contrast ≤ its margin))`, by the
union bound and with no independence. §3's example has least margin `1/2`, so
`2E_H < 1/2` protects all its signs. -/
@[clause "19.16" 12]
theorem result_19_16_12_L708 :
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] (ρ b Δ V0 : ℝ) (ξ : ℕ → Ω → ℝ) (v : NNReal),
      (∀ k, ProbabilityTheory.HasLaw (ξ k) (ProbabilityTheory.gaussianReal 0 v) μ) →
      ProbabilityTheory.iIndepFun ξ μ →
      (∀ l, ProbabilityTheory.HasLaw (noisyRetained ρ b Δ V0 ξ l)
        (ProbabilityTheory.gaussianReal (retained ρ b Δ V0 l)
          (∑ k ∈ range l, sqNN (ρ ^ (l - 1 - k)) * v)) μ) ∧
      (ρ ^ 2 ≠ 1 → ∀ l, ∑ k ∈ range l, (ρ ^ (l - 1 - k)) ^ 2 * (v : ℝ) =
        v * (1 - ρ ^ (2 * l)) / (1 - ρ ^ 2)) ∧
      (∀ l (m : ℝ), 0 < ∑ k ∈ range l, sqNN (ρ ^ (l - 1 - k)) * v →
        μ.real {ω | m < noisyRetained ρ b Δ V0 ξ l ω} =
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
            ((retained ρ b Δ V0 l - m) /
              Real.sqrt ((∑ k ∈ range l, sqNN (ρ ^ (l - 1 - k)) * v : NNReal) : ℝ))) ∧
      (∀ l l', ProbabilityTheory.covariance (noisyRetained ρ b Δ V0 ξ l)
          (noisyRetained ρ b Δ V0 ξ l') μ =
        ρ ^ (max l l' - min l l') *
          ∑ k ∈ range (min l l'), (ρ ^ (min l l' - 1 - k)) ^ 2 * (v : ℝ))) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] {I : Type} [Fintype I] (V : I → Ω → ℝ) (m : I → ℝ),
      (∀ i, Measurable (V i)) → ProbabilityTheory.iIndepFun V μ →
      μ (⋂ i ∈ (univ : Finset I), V i ⁻¹' Set.Ioi (m i)) = ∏ i, μ (V i ⁻¹' Set.Ioi (m i))) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] {I : Type} [Fintype I]
      (good : Set Ω), MeasurableSet good → ∀ QH : ℝ, 1 - QH ≤ μ.real good →
      ∀ (Act Ref : I → Ω → ℝ) (EH : ℝ) (m : I → ℝ), (∀ i, Measurable (Ref i)) →
      (∀ ω ∈ good, ∀ i, |Act i ω - Ref i ω| ≤ 2 * EH) → (∀ i, 2 * EH ≤ m i) →
      ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ good ∧
        1 - (QH + ∑ i, μ.real {ω | Ref i ω ≤ m i}) ≤ μ.real G ∧ ∀ ω ∈ G, ∀ i, 0 < Act i ω) ∧
    (∀ (v1 v2 r1 r2 EH : ℝ), |v1 - r1| ≤ EH → |v2 - r2| ≤ EH →
      |(v1 - v2) - (r1 - r2)| ≤ 2 * EH) ∧
    (∀ EH : ℝ, 2 * EH < 1 / 2 → ∀ x : ℝ, x ∈ ({1 / 2, 1, -2, -5 / 2, -1} : Set ℝ) →
      ∀ y, |y - x| ≤ 2 * EH → (0 < y ↔ 0 < x)) := by
  refine ⟨fun μ _ ρ b Δ V0 ξ v hξ hind ↦ ⟨fun l ↦ noisy_law ρ b Δ V0 ξ v hξ hind l,
      fun hρ l ↦ variance_sum hρ v l, fun l m hpos ↦ prob_exceeds _ _ _ hpos (noisy_law ρ b Δ V0 ξ v hξ hind l) m,
      fun l l' ↦ noisy_cov ρ b Δ V0 ξ v hξ hind l l'⟩, ?_, ?_, ?_, ?_⟩
  · intro Ω _ μ _ I _ V m hV hind
    exact hind.measure_inter_preimage_eq_mul univ (fun i _ ↦ measurableSet_Ioi)
  · intro Ω _ μ _ I _ good hg QH hQ Act Ref EH m hRef hclose hmargin
    let G := good ∩ ⋂ i, {ω | m i < Ref i ω}
    have hGm : MeasurableSet G :=
      hg.inter (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (hRef i))
    refine ⟨G, hGm, Set.inter_subset_left, ?_, fun ω hω i ↦ ?_⟩
    · have hcompl : Gᶜ ⊆ goodᶜ ∪ ⋃ i, {ω | Ref i ω ≤ m i} := by
        intro ω hω
        simp only [G, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
          not_and, not_forall, not_lt] at hω
        by_cases hgω : ω ∈ good
        · obtain ⟨i, hi⟩ := hω hgω
          exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
        · exact Or.inl hgω
      have h1 := MeasureTheory.measureReal_mono (μ := μ) hcompl
      have h2 := MeasureTheory.measureReal_union_le (μ := μ) goodᶜ (⋃ i, {ω | Ref i ω ≤ m i})
      have h3 := MeasureTheory.measureReal_iUnion_fintype_le (μ := μ) fun i ↦ {ω | Ref i ω ≤ m i}
      rw [MeasureTheory.probReal_compl_eq_one_sub hGm] at h1
      rw [MeasureTheory.probReal_compl_eq_one_sub hg] at h2
      linarith
    · have hr := (Set.mem_iInter.mp hω.2) i
      have hc := abs_le.mp (hclose ω hω.1 i)
      simp only [Set.mem_ofPred_eq] at hr
      linarith [hmargin i]
  · intro v1 v2 r1 r2 EH h1 h2
    have := abs_le.mp h1
    have := abs_le.mp h2
    rw [abs_le]; constructor <;> linarith
  · intro EH hE x hx y hy
    have hy' := abs_le.mp hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> constructor <;> intro h <;> norm_num <;> linarith

end
end MindFormal.A705SupportChoices
