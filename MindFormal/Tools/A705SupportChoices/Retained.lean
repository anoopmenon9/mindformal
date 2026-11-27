import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16 §3: the named retained-value comparison FM1.3--FM1.6. Learner `i`'s
new-minus-old learned value moves block by block toward `b Δ_i(S)`, the payoff
contrast it experiences against the partners' retained last free commitments,
with retention `ϱ` per exposure block. This is the scalar comparison only. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open scoped BigOperators
open Finset

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The coordination return table: `Σ_{j≠i} γ_ij 1[a_i = a_j] - c_i 1[a_i = new]`. -/
def coordinationPayoff (γ : M → M → ℝ) (c : M → ℝ) (act : M → Bool) (i : M) : ℝ :=
  ∑ j ∈ univ.erase i, (if act i = act j then γ i j else 0) - if act i then c i else 0

/-- `Γ_i = Σ_{j≠i} γ_ij`. -/
def totalWeight (γ : M → M → ℝ) (i : M) : ℝ := ∑ j ∈ univ.erase i, γ i j

/-- FM1.3's experienced contrast `Δ_i(S) = 2Σ_{j∈S∖{i}} γ_ij - Γ_i - c_i`. -/
def contrast (γ : M → M → ℝ) (c : M → ℝ) (S : Finset M) (i : M) : ℝ :=
  2 * ∑ j ∈ S.erase i, γ i j - totalWeight γ i - c i

/-- The experienced new-minus-old payoff against the retained commitments `S`
(partners in `S` committed to the new act) is exactly `Δ_i(S)`. -/
theorem payoff_contrast (γ : M → M → ℝ) (c : M → ℝ) (S : Finset M) (i : M) :
    coordinationPayoff γ c (Function.update (fun j ↦ decide (j ∈ S)) i true) i -
      coordinationPayoff γ c (Function.update (fun j ↦ decide (j ∈ S)) i false) i =
      contrast γ c S i := by
  unfold coordinationPayoff contrast totalWeight
  simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]
  have h1 : ∀ j ∈ univ.erase i, (if true = Function.update (fun j ↦ decide (j ∈ S)) i true j
      then γ i j else 0) = if j ∈ S then γ i j else 0 := by
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
    by_cases h : j ∈ S <;> simp [h]
  have h2 : ∀ j ∈ univ.erase i, (if false = Function.update (fun j ↦ decide (j ∈ S)) i false j
      then γ i j else 0) = γ i j - if j ∈ S then γ i j else 0 := by
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
    by_cases h : j ∈ S <;> simp [h]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_sub_distrib]
  have h3 : ∑ j ∈ univ.erase i, (if j ∈ S then γ i j else 0) = ∑ j ∈ S.erase i, γ i j := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext j; simp [and_comm]
  rw [h3]
  ring

/-- The block recursion of the named comparison. -/
def retained (ρ b Δ V0 : ℝ) : ℕ → ℝ
  | 0 => V0
  | l + 1 => ρ * retained ρ b Δ V0 l + (1 - ρ) * b * Δ

/-- FM1.3's closed form `V(ℓ) = ϱ^ℓ V(0) + (1-ϱ^ℓ) b Δ`. -/
theorem retained_eq (ρ b Δ V0 : ℝ) (l : ℕ) :
    retained ρ b Δ V0 l = ρ ^ l * V0 + (1 - ρ ^ l) * b * Δ := by
  induction l with
  | zero => simp [retained]
  | succ l ih => rw [retained, ih, pow_succ]; ring

/-- FM1.3's received-weight threshold for an unseeded learner `i ∉ S` with old
advantage `d > 0`: positive after `ℓ ≥ 1` blocks exactly when
`Σ_{j∈S}γ_ij > (Γ_i+c_i)/2 + ϱ^ℓ d/(2b(1-ϱ^ℓ))`. -/
theorem threshold_iff (γ : M → M → ℝ) (c : M → ℝ) (S : Finset M) {i : M} (hi : i ∉ S)
    {ρ b d : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 < b) {l : ℕ} (hl : 1 ≤ l) :
    0 < retained ρ b (contrast γ c S i) (-d) l ↔
      (totalWeight γ i + c i) / 2 + ρ ^ l * d / (2 * b * (1 - ρ ^ l)) < ∑ j ∈ S, γ i j := by
  have hS : S.erase i = S := erase_eq_of_notMem hi
  have hp : ρ ^ l < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hq : 0 < 1 - ρ ^ l := by linarith
  have hk : 0 < 2 * b * (1 - ρ ^ l) := by positivity
  rw [retained_eq]
  unfold contrast
  rw [hS]
  constructor
  · intro h
    rw [← sub_pos]
    have : 0 < (∑ j ∈ S, γ i j - ((totalWeight γ i + c i) / 2 +
        ρ ^ l * d / (2 * b * (1 - ρ ^ l)))) * (2 * b * (1 - ρ ^ l)) := by
      field_simp
      nlinarith
    exact pos_of_mul_pos_left this hk.le
  · intro h
    rw [← sub_pos] at h
    have := mul_pos h hk
    field_simp at this
    nlinarith

/-- FM1.4: the least number of complete blocks making an initially negative
contrast `-d` strictly positive is `1 + ⌊log(bΔ/(d+bΔ))/log ϱ⌋` when `Δ > 0`. -/
theorem least_blocks {ρ b Δ d : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 < b) (hΔ : 0 < Δ)
    (hd : 0 < d) (l : ℕ) :
    0 < retained ρ b Δ (-d) l ↔
      1 + ⌊Real.log (b * Δ / (d + b * Δ)) / Real.log ρ⌋₊ ≤ l := by
  have hbΔ : 0 < b * Δ := mul_pos hb hΔ
  have hq0 : 0 < b * Δ / (d + b * Δ) := div_pos hbΔ (by linarith)
  have hq1 : b * Δ / (d + b * Δ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hlq : Real.log (b * Δ / (d + b * Δ)) < 0 := Real.log_neg hq0 hq1
  set z := Real.log (b * Δ / (d + b * Δ)) / Real.log ρ with hz
  have hz0 : 0 ≤ z := (div_pos_of_neg_of_neg hlq hlρ).le
  rw [retained_eq]
  have key : 0 < ρ ^ l * -d + (1 - ρ ^ l) * b * Δ ↔ z < l := by
    have h1 : 0 < ρ ^ l * -d + (1 - ρ ^ l) * b * Δ ↔ ρ ^ l < b * Δ / (d + b * Δ) := by
      rw [lt_div_iff₀ (by linarith)]
      constructor <;> intro h <;> nlinarith
    rw [h1, ← Real.log_lt_log_iff (pow_pos hρ0 l) hq0, Real.log_pow, hz,
      div_lt_iff_of_neg hlρ]
  rw [key]
  constructor
  · intro h
    have := (Nat.floor_lt hz0).mpr h
    omega
  · intro h
    have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ l := by exact_mod_cast (show ⌊z⌋₊ + 1 ≤ l by omega)
    linarith [Nat.lt_floor_add_one z]

/-- For a nonpositive contrast an initially negative value never becomes positive. -/
theorem never_blocks {ρ b Δ d : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 < b) (hΔ : Δ ≤ 0)
    (hd : 0 < d) (l : ℕ) : retained ρ b Δ (-d) l < 0 := by
  rw [retained_eq]
  have hp : 0 < ρ ^ l := pow_pos hρ0 l
  have hp1 : ρ ^ l ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hp1) hb.le) hΔ]

end
end MindFormal.A705SupportChoices

namespace MindFormal.A705SupportChoices
noncomputable section
open scoped BigOperators
open Finset

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- FM1.5's equal-weight size `h_ℓ = (γ(𝔫-1) + c + ϱ^ℓ d/(b(1-ϱ^ℓ)))/(2γ)`. -/
def sizeThreshold (γ c d b ρ : ℝ) (m : ℕ) (l : ℕ) : ℝ :=
  (γ * (m - 1) + c + ρ ^ l * d / (b * (1 - ρ ^ l))) / (2 * γ)

/-- FM1.5's least receiving group size `max{0, 1 + ⌊h_ℓ⌋}`. -/
def leastSize (h : ℝ) : ℤ := max 0 (1 + ⌊h⌋)

theorem leastSize_iff (h : ℝ) (m : ℕ) : h < m ↔ leastSize h ≤ m := by
  unfold leastSize
  rw [max_le_iff]
  constructor
  · intro hh
    refine ⟨by positivity, ?_⟩
    have := Int.floor_lt.mpr (show h < ((m : ℤ) : ℝ) by exact_mod_cast hh)
    omega
  · rintro ⟨-, hh⟩
    have h1 : ⌊h⌋ < (m : ℤ) := by omega
    exact_mod_cast Int.floor_lt.mp h1

/-- FM1.5: with equal weights `γ > 0` on every partner, equal cost and equal
`b, d, ϱ`, an unseeded receiver crosses by block `ℓ ≥ 1` exactly when `|S| > h_ℓ`,
i.e. `|S| ≥ max{0, 1+⌊h_ℓ⌋}`. -/
theorem equal_weight_iff {γ c ρ b d : ℝ} (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 < b)
    (S : Finset M) {i : M} (hi : i ∉ S) {l : ℕ} (hl : 1 ≤ l) :
    (0 < retained ρ b (contrast (fun _ _ ↦ γ) (fun _ ↦ c) S i) (-d) l ↔
      sizeThreshold γ c d b ρ (Fintype.card M) l < S.card) ∧
      (sizeThreshold γ c d b ρ (Fintype.card M) l < S.card ↔
        leastSize (sizeThreshold γ c d b ρ (Fintype.card M) l) ≤ S.card) := by
  have hw := threshold_iff (fun _ _ ↦ γ) (fun _ ↦ c) S hi hρ0 hρ1 hb hl (d := d)
  have hΓ : totalWeight (fun _ _ ↦ γ) i = γ * (Fintype.card M - 1) := by
    unfold totalWeight
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩)]
    push_cast; ring
  have hS : ∑ j ∈ S, (fun _ _ ↦ γ : M → M → ℝ) i j = γ * S.card := by
    simp [mul_comm]
  rw [hw, hΓ, hS]
  have hp : ρ ^ l < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hq : 0 < 1 - ρ ^ l := by linarith
  refine ⟨?_, ?_⟩
  · unfold sizeThreshold
    rw [div_lt_iff₀ (by positivity)]
    constructor
    · intro h
      have : ρ ^ l * d / (2 * b * (1 - ρ ^ l)) = (ρ ^ l * d / (b * (1 - ρ ^ l))) / 2 := by
        field_simp
      rw [this] at h
      linarith
    · intro h
      have : ρ ^ l * d / (2 * b * (1 - ρ ^ l)) = (ρ ^ l * d / (b * (1 - ρ ^ l))) / 2 := by
        field_simp
      rw [this]
      linarith
  · exact leastSize_iff _ _

/-- FM1.6: the seed's retained contrast after `l` blocks, and the separate test. -/
theorem seed_retained (ρ b Δ d : ℝ) (l : ℕ) :
    retained ρ b Δ d l = ρ ^ l * d + (1 - ρ ^ l) * b * Δ := retained_eq ρ b Δ d l

/-- With fixed forcing the comparison path is monotone between its start and its
fixed point, so its minimum over a release interval is at an endpoint. -/
theorem endpoint_minimum {ρ b Δ V0 : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {l L : ℕ} (hlL : l ≤ L) :
    min (retained ρ b Δ V0 0) (retained ρ b Δ V0 L) ≤ retained ρ b Δ V0 l := by
  rw [retained_eq, retained_eq, retained_eq]
  have hp : ρ ^ L ≤ ρ ^ l := pow_le_pow_of_le_one hρ0 hρ1 hlL
  have hp0 : 0 ≤ ρ ^ L := pow_nonneg hρ0 L
  have hl1 : ρ ^ l ≤ 1 := pow_le_one₀ hρ0 hρ1
  rcases le_total V0 (b * Δ) with h | h
  · exact (min_le_left _ _).trans (by simp only [pow_zero]; nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

/-- After everyone changes, continued reinforcement has contrast `Γ_i - c_i`; the
all-old profile has contrast `-Γ_i - c_i`, a strictly negative fixed point when
`Γ_i + c_i > 0`. These are the two self-maintaining regimes of the comparison. -/
theorem regimes (γ : M → M → ℝ) (c : M → ℝ) (i : M) {ρ b : ℝ} (hb : 0 < b) :
    contrast γ c univ i = totalWeight γ i - c i ∧ contrast γ c ∅ i = -totalWeight γ i - c i ∧
    (0 < totalWeight γ i + c i → b * contrast γ c ∅ i < 0) ∧
    ∀ V, ρ * V + (1 - ρ) * b * contrast γ c univ i = V → ρ ≠ 1 →
      V = b * contrast γ c univ i := by
  refine ⟨by unfold contrast totalWeight; ring, by unfold contrast; simp, fun h ↦ ?_,
    fun V hV hρ ↦ ?_⟩
  · unfold contrast; simp only [erase_empty, sum_empty, mul_zero, zero_sub]; nlinarith
  · have : (1 - ρ) * (V - b * contrast γ c univ i) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linarith : ρ = 1) hρ
    · linarith

/-- Faster value learning (smaller retention) erases a seed faster when its own
contrast is negative. -/
theorem faster_erases {ρ ρ' b Δ d : ℝ} (hρ' : 0 ≤ ρ') (hlt : ρ' < ρ) (hneg : b * Δ < d)
    {l : ℕ} (hl : 1 ≤ l) : retained ρ' b Δ d l < retained ρ b Δ d l := by
  rw [retained_eq, retained_eq]
  have hp : ρ' ^ l < ρ ^ l := pow_lt_pow_left₀ hlt hρ' (by omega)
  nlinarith

/-- §3's five-mind example: `𝔫 = 5`, `γ = b = 1`, `c = 0`, `ϱ = 1/2`, two blocks,
unseeded `-4`, seeded `+4`. Three seeds: receivers `1/2`, seeds `1`, next forcing `4`.
One seed: seed `-2`, others `-5/2`. Two seeds: receivers `-1`. -/
theorem five_mind :
    let γ : Fin 5 → Fin 5 → ℝ := fun _ _ ↦ 1
    let c : Fin 5 → ℝ := fun _ ↦ 0
    let S3 : Finset (Fin 5) := {0, 1, 2}
    let S2 : Finset (Fin 5) := {0, 1}
    let S1 : Finset (Fin 5) := {0}
    retained (1 / 2) 1 (contrast γ c S3 3) (-4) 2 = 1 / 2 ∧
    retained (1 / 2) 1 (contrast γ c S3 4) (-4) 2 = 1 / 2 ∧
    (∀ i ∈ S3, retained (1 / 2) 1 (contrast γ c S3 i) 4 2 = 1) ∧
    contrast γ c univ 0 = 4 ∧
    retained (1 / 2) 1 (contrast γ c S1 0) 4 2 = -2 ∧
    (∀ i ∉ S1, retained (1 / 2) 1 (contrast γ c S1 i) (-4) 2 = -5 / 2) ∧
    (∀ i ∉ S2, retained (1 / 2) 1 (contrast γ c S2 i) (-4) 2 = -1) := by
  intro γ c S3 S2 S1
  have hu : ∀ i : Fin 5, (univ.erase i).card = 4 := by decide
  have h3o : ∀ i ∉ ({0, 1, 2} : Finset (Fin 5)), (({0, 1, 2} : Finset (Fin 5)).erase i).card = 3 := by
    decide
  have h3i : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), (({0, 1, 2} : Finset (Fin 5)).erase i).card = 2 := by
    decide
  have h1i : (({0} : Finset (Fin 5)).erase 0).card = 0 := by decide
  have h1o : ∀ i ∉ ({0} : Finset (Fin 5)), (({0} : Finset (Fin 5)).erase i).card = 1 := by decide
  have h2o : ∀ i ∉ ({0, 1} : Finset (Fin 5)), (({0, 1} : Finset (Fin 5)).erase i).card = 2 := by
    decide
  simp only [retained_eq, contrast, totalWeight, γ, c, S3, S2, S1, sum_const, nsmul_eq_mul,
    mul_one]
  refine ⟨?_, ?_, fun i hi ↦ ?_, ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [h3o 3 (by decide), hu]; norm_num
  · rw [h3o 4 (by decide), hu]; norm_num
  · rw [h3i i hi, hu]; norm_num
  · rw [hu]; norm_num
  · rw [h1i, hu]; norm_num
  · rw [h1o i hi, hu]; norm_num
  · rw [h2o i hi, hu]; norm_num

end
end MindFormal.A705SupportChoices
