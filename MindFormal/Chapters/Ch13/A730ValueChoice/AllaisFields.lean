import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Fields
import MindFormal.Tools.A730ValueChoice.AllaisScores

set_option linter.style.header false

/-! The support-and-load family read on complete fields of Equation I: every
transformed support and the floor are in the pool, and a represented outcome's
coefficient is its normalized target over the fixed activity unit. The (AC7)
numbers, the gain-code field and its explicit `ζ_G = 1` member. -/
namespace MindFormal.A730ValueChoice
noncomputable section
open DescriptionWeights DescriptionWeightsAlgebra Coefficients
open scoped BigOperators

/-- (AC6) on any complete field: when the `m` represented outcomes have
supports `z∘ + z_p p_i` with probabilities summing to one, and the floor with
every other transformed support sums to `L`, the pool is `L + m z∘ + z_p` and
each represented outcome's coefficient is `fam … m p_i`. -/
theorem family_field {C : Type*} [Fintype C] [DecidableEq C] {σ : ℝ}
    (F : Field C σ) (O : Finset C) (p : C → ℝ) {zc zp L g χ : ℝ}
    (hp : ∑ i ∈ O, p i = 1) (hsupp : ∀ i ∈ O, F.z i = zc + zp * p i)
    (hload : σ + ∑ j ∈ Oᶜ, F.z j = L) :
    F.total = famPool zc zp L O.card ∧
      ∀ i ∈ O, F.weight χ g i = fam zc zp L g χ O.card (p i) := by
  have htot : F.total = famPool zc zp L O.card := by
    have hs : ∑ i ∈ O, F.z i = O.card * zc + zp := by
      rw [Finset.sum_congr rfl hsupp, Finset.sum_add_distrib, ← Finset.mul_sum, hp]
      simp
    simp only [Field.total, pool, famPool]
    rw [← Finset.sum_add_sum_compl O F.z, hs, ← hload]
    ring
  refine ⟨htot, fun i hi ↦ ?_⟩
  rw [Field.weight_eq, htot, hsupp i hi]
  rfl

/-! ### The (AC7) field -/

/-- An (AC7) complete field for a catalogue of outcome probabilities: floor
`1/2`, one neutral background with support `9/2`, and outcome supports `1+4p`. -/
def ac7Field {m : ℕ} (ps : Fin m → ℝ) (hps : ∀ i, 0 ≤ ps i) : Field (Fin m ⊕ Unit) (1 / 2) where
  z := Sum.elim (fun i ↦ 1 + 4 * ps i) (fun _ ↦ 9 / 2)
  nonneg := by
    rintro (i | _)
    · simp only [Sum.elim_inl]; linarith [hps i]
    · simp only [Sum.elim_inr]; norm_num

theorem ac7Field_family {m : ℕ} (ps : Fin m → ℝ) (hps : ∀ i, 0 ≤ ps i)
    (hsum : ∑ i, ps i = 1) (g χ : ℝ) :
    (ac7Field ps hps).total = 9 + m ∧
      ∀ i, (ac7Field ps hps).weight χ g (Sum.inl i) = fam 1 4 5 g χ m (ps i) := by
  classical
  let O : Finset (Fin m ⊕ Unit) := Finset.univ.map Function.Embedding.inl
  let p : Fin m ⊕ Unit → ℝ := Sum.elim ps (fun _ ↦ 0)
  have hO : O.card = m := by simp [O]
  have hp : ∑ i ∈ O, p i = 1 := by simp [O, p, hsum]
  have hsupp : ∀ i ∈ O, (ac7Field ps hps).z i = 1 + 4 * p i := by
    intro i hi
    simp only [O, Finset.mem_map, Finset.mem_univ, true_and] at hi
    obtain ⟨j, rfl⟩ := hi
    rfl
  have hc : Oᶜ = {Sum.inr ()} := by
    ext x
    rcases x with j | u
    · simp [O]
    · simp [O]
  have hload : (1 / 2 : ℝ) + ∑ j ∈ Oᶜ, (ac7Field ps hps).z j = 5 := by
    rw [hc, Finset.sum_singleton]
    norm_num [ac7Field]
  obtain ⟨ht, hw⟩ := family_field (χ := χ) (g := g) (ac7Field ps hps) O p hp hsupp hload
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [ht, hO, famPool]; ring
  · have := hw (Sum.inl i) (by simp [O])
    rw [this, hO]
    rfl

/-- The (AC7) coefficients (AO4) and the sure unit. -/
theorem ac7_values :
    (21 / 50 : ℝ) = (1 + 4) / famPool 1 4 5 1 - 2 / 25 ∧
    famPool 1 4 5 1 = 10 ∧ famPool 1 4 5 2 = 11 ∧ famPool 1 4 5 3 = 12 ∧
    fam 1 4 5 (2 / 25) (21 / 50) 1 1 = 1 ∧
    fam 1 4 5 (2 / 25) (21 / 50) 2 (10 / 100) = 26 / 231 ∧
    fam 1 4 5 (2 / 25) (21 / 50) 2 (11 / 100) = 28 / 231 ∧
    fam 1 4 5 (2 / 25) (21 / 50) 2 (89 / 100) = 184 / 231 ∧
    fam 1 4 5 (2 / 25) (21 / 50) 3 (10 / 100) = 11 / 126 ∧
    fam 1 4 5 (2 / 25) (21 / 50) 3 (89 / 100) = 5 / 7 ∧
    fam 1 4 5 (2 / 25) (21 / 50) 3 (1 / 100) = 1 / 63 := by
  refine ⟨by norm_num [famPool], by norm_num [famPool], by norm_num [famPool],
    by norm_num [famPool], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [fam_active (by norm_num [famPool])]
    norm_num [famPool]

/-! ### The gain code -/

/-- (AO5)'s field: a gain code with complete-field support `g P₀ + d m` in a
pool `P₀ + D m` has settled target `(d − g D) m/(P₀ + D m)`; a common
projected read `γ` with linear presence gives `G(m) = A m/(P₀ + D m)`. -/
theorem gain_code_target {C : Type*} [Fintype C] {σ : ℝ} (F : Field C σ) (k : C)
    {P0 D d g m : ℝ} (hP0 : 0 < P0) (hD : 0 ≤ D) (hm : 0 ≤ m) (hdg : g * D ≤ d)
    (hz : F.z k = g * P0 + d * m) (hpool : F.total = P0 + D * m) :
    normalizedTarget σ g F.z k = (d - g * D) * m / (P0 + D * m) := by
  have hP : 0 < P0 + D * m := by positivity
  have e : F.z k / pool σ F.z - g = (d - g * D) * m / (P0 + D * m) := by
    change F.z k / F.total - g = _
    rw [hz, hpool]
    field_simp
    ring
  rw [normalizedTarget, e, max_eq_left (div_nonneg (mul_nonneg (by linarith) hm) hP.le)]

/-- The gain curve. -/
def gainCurve (A P0 D m : ℝ) : ℝ := A * m / (P0 + D * m)

/-- (AO5): the amplitude cancels; the ratio of the 500 and 100 reads is
`5(1+ζ)/(1+5ζ)`, `ζ = D m_s/P₀`. -/
theorem gain_ratio {A P0 D ms : ℝ} (hA : 0 < A) (hP0 : 0 < P0) (hD : 0 ≤ D) (hms : 0 < ms) :
    0 < gainCurve A P0 D ms ∧ gainCurve A P0 D (5 * ms) / gainCurve A P0 D ms =
      5 * (1 + D * ms / P0) / (1 + 5 * (D * ms / P0)) := by
  have h1 : 0 < P0 + D * ms := by positivity
  have h5 : 0 < P0 + D * (5 * ms) := by positivity
  refine ⟨div_pos (mul_pos hA hms) h1, ?_⟩
  simp only [gainCurve]
  field_simp

/-- (AO6) at the (AC7) field: the actual-catalogue pair as a condition on `ζ`,
ties at both ends and failure outside; and the common-binary range. -/
theorem ac7_zeta {Gh Gs ζ : ℝ} (hGs : 0 < Gs) (hζ : 0 ≤ ζ)
    (hR : Gh / Gs = 5 * (1 + ζ) / (1 + 5 * ζ)) :
    ((actual 1 4 5 (2 / 25) (21 / 50)).Pair Gh Gs 0 ↔ 19 / 125 < ζ ∧ ζ < 51 / 5) ∧
    ((binary 1 4 5 (2 / 25) (21 / 50)).Pair Gh Gs 0 ↔ 83 / 105 < ζ ∧ ζ < 51 / 5) ∧
    (ζ = 19 / 125 → (actual 1 4 5 (2 / 25) (21 / 50)).sB Gh Gs 0 =
      (actual 1 4 5 (2 / 25) (21 / 50)).sA Gs) ∧
    (ζ = 51 / 5 → (actual 1 4 5 (2 / 25) (21 / 50)).sC Gs 0 =
      (actual 1 4 5 (2 / 25) (21 / 50)).sD Gh 0) ∧
    (ζ < 19 / 125 → (actual 1 4 5 (2 / 25) (21 / 50)).sA Gs <
      (actual 1 4 5 (2 / 25) (21 / 50)).sB Gh Gs 0) ∧
    (51 / 5 < ζ → (actual 1 4 5 (2 / 25) (21 / 50)).sD Gh 0 <
      (actual 1 4 5 (2 / 25) (21 / 50)).sC Gs 0) := by
  obtain ⟨-, -, -, -, h11, h210, h211, h289, h310, h389, h301⟩ := ac7_values
  have hd : 0 < 1 + 5 * ζ := by linarith
  have hGh : Gh = Gs * (5 * (1 + ζ) / (1 + 5 * ζ)) := by
    rw [← hR]; field_simp
  have key1 : (actual 1 4 5 (2 / 25) (21 / 50)).sA Gs -
      (actual 1 4 5 (2 / 25) (21 / 50)).sB Gh Gs 0 =
      Gs * (125 * ζ - 19) / (126 * (1 + 5 * ζ)) := by
    simp only [actual, sA, sB, h11, h310, h389, h301, hGh]
    field_simp
    ring
  have key2 : (actual 1 4 5 (2 / 25) (21 / 50)).sD Gh 0 -
      (actual 1 4 5 (2 / 25) (21 / 50)).sC Gs 0 =
      Gs * (2 * (51 - 5 * ζ)) / (231 * (1 + 5 * ζ)) := by
    simp only [actual, sC, sD, h211, h210, hGh]
    field_simp
    ring
  have key3 : (binary 1 4 5 (2 / 25) (21 / 50)).sA Gs -
      (binary 1 4 5 (2 / 25) (21 / 50)).sB Gh Gs 0 =
      Gs * (105 * ζ - 83) / (231 * (1 + 5 * ζ)) := by
    simp only [binary, sA, sB, h11, h210, h289, hGh]
    field_simp
    ring
  have key4 : (binary 1 4 5 (2 / 25) (21 / 50)).sD Gh 0 -
      (binary 1 4 5 (2 / 25) (21 / 50)).sC Gs 0 =
      Gs * (2 * (51 - 5 * ζ)) / (231 * (1 + 5 * ζ)) := by
    simp only [binary, sC, sD, h211, h210, hGh]
    field_simp
    ring
  have pos_iff : ∀ c x : ℝ, 0 < c → (0 < Gs * x / (c * (1 + 5 * ζ)) ↔ 0 < x) := by
    intro c x hc
    rw [show Gs * x / (c * (1 + 5 * ζ)) = x * (Gs / (c * (1 + 5 * ζ))) by ring]
    exact mul_pos_iff_of_pos_right (by positivity)
  have neg_of : ∀ c x : ℝ, 0 < c → x < 0 → Gs * x / (c * (1 + 5 * ζ)) < 0 := by
    intro c x hc hx
    rw [show Gs * x / (c * (1 + 5 * ζ)) = x * (Gs / (c * (1 + 5 * ζ))) by ring]
    exact mul_neg_of_neg_of_pos hx (by positivity)
  refine ⟨?_, ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have e1 : (actual 1 4 5 (2 / 25) (21 / 50)).sB Gh Gs 0 <
        (actual 1 4 5 (2 / 25) (21 / 50)).sA Gs ↔ 19 / 125 < ζ := by
      rw [← sub_pos, key1, pos_iff _ _ (by norm_num)]
      constructor <;> intro h <;> linarith
    have e2 : (actual 1 4 5 (2 / 25) (21 / 50)).sC Gs 0 <
        (actual 1 4 5 (2 / 25) (21 / 50)).sD Gh 0 ↔ ζ < 51 / 5 := by
      rw [← sub_pos, key2, pos_iff _ _ (by norm_num)]
      constructor <;> intro h <;> linarith
    simp only [Pair]
    rw [e1, e2]
  · have e1 : (binary 1 4 5 (2 / 25) (21 / 50)).sB Gh Gs 0 <
        (binary 1 4 5 (2 / 25) (21 / 50)).sA Gs ↔ 83 / 105 < ζ := by
      rw [← sub_pos, key3, pos_iff _ _ (by norm_num)]
      constructor <;> intro h <;> linarith
    have e2 : (binary 1 4 5 (2 / 25) (21 / 50)).sC Gs 0 <
        (binary 1 4 5 (2 / 25) (21 / 50)).sD Gh 0 ↔ ζ < 51 / 5 := by
      rw [← sub_pos, key4, pos_iff _ _ (by norm_num)]
      constructor <;> intro h <;> linarith
    simp only [Pair]
    rw [e1, e2]
  · have := key1; rw [h] at this; norm_num at this; linarith
  · have := key2; rw [h] at this; norm_num at this; linarith
  · have := neg_of 126 _ (by norm_num) (show 125 * ζ - 19 < 0 by linarith)
    linarith [key1]
  · have := neg_of 231 _ (by norm_num) (show 2 * (51 - 5 * ζ) < 0 by linarith)
    linarith [key2]

end
end MindFormal.A730ValueChoice
