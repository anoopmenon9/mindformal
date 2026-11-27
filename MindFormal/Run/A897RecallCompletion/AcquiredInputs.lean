import MindFormal.Run.A897RecallCompletion.PreparationBounds
import MindFormal.Run.A881RecallReports.Pool
import MindFormal.Equations.A897RecallCompletion.PoolError

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Source-specific III-to-I adapter. The complete signed III coefficient,
later integral, original innovation and complete incoming row are retained.
The denominator error pays every other transformed content. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds A881RecallReports
open GivenCompleteHistory GivenHistoryDynamics
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def listRemainder (a : A) (i : Fin (N a)) (ω : Ω) (r : ℝ≥0) : ℝ :=
  (E.observed.member a).drift.residue (mindTrace (E.observed.path a r ω) i) +
    ∑ l, mindRelation (E.observed.path a r ω) i l * mindActivity (E.observed.path a r ω) l

def listRawInput (a : A) (i : Fin (N a)) (ω : Ω) (r : ℝ≥0) : ℝ :=
  (E.observed.member a).drift.drive (E.observed.input r ω a i)
    (E.observed.rawMode r ω a i) (mindValue (E.observed.path a r ω) i) +
      listRemainder E a i ω r

theorem native_raw_numerator (a : A) (i : Fin (N a)) (ω : Ω) (r : ℝ≥0) :
    nativeNumerator E a ω r i =
      (E.observed.member a).drift.transform.ψ (listRawInput E a i ω r) := by
  unfold nativeNumerator support assembledInputs listRawInput listRemainder rawInput
  rw [Real.toNNReal_coe]
  congr 1
  dsimp only
  ring

/-- The affine attended drive is required only at this actually visited
input/value/mode; its admitted continuation away from that range is free. -/
theorem native_affine_numerator (a : A) (i : Fin (N a)) (ω : Ω) (r : ℝ≥0)
    (b : Fin (n a)) (v : V a) (d₀ d₁ : ℝ)
    (htransform : (E.observed.member a).drift.transform.ψ (listRawInput E a i ω r) =
      max (listRawInput E a i ω r) 0)
    (hdrive : (E.observed.member a).drift.drive (E.observed.input r ω a i)
      (E.observed.rawMode r ω a i) (mindValue (E.observed.path a r ω) i) =
        d₀ + d₁ * |mindValue (E.observed.path a r ω) i b v|) :
    nativeNumerator E a ω r i =
      max (d₀ + d₁ * |mindValue (E.observed.path a r ω) i b v| + listRemainder E a i ω r) 0 := by
  rw [native_raw_numerator E a i ω r, htransform]
  unfold listRawInput
  rw [hdrive]

/-- Integrate the printed credit, then derive the complete target error.
No retained value, target comparison or desired V event is a premise. -/
theorem native_credit_pool (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (i : Fin (N a)) (b : Fin (n a)) (v : V a)
      (s t r : ℝ≥0), s ≤ t → t ≤ r → r ≤ 32 →
      (32 : ℝ≥0) ≤ (E.equations.window k).time ω →
      (∀ δ, (E.observed.member a).drift.response δ = δ) →
      ∀ rate p v₀ ev rv Bv bv d₀ d₁ rem eR S g dT : ℝ,
      0 ≤ d₁ →
      |mindValue (E.observed.path a s ω) i b v - v₀| ≤ ev →
      (∀ u ∈ Icc (s : ℝ) t, |valueForcing E a ω i b v u.toNNReal - rate * p| ≤ rv) →
      |∫ u in (t : ℝ)..r, writer E a ω u.toNNReal (.inr (.inr (.inl (i, b, v))))| ≤ Bv →
      |innovation E k a (.inr (.inr (.inl (i, b, v)))) ω r -
        innovation E k a (.inr (.inr (.inl (i, b, v)))) ω s| ≤ bv →
      let Acredit := rate * ((t : ℝ) - s)
      let Ev := ev + ((t : ℝ) - s) * rv + Bv + bv
      let K := d₁ * Acredit
      Ev ≤ v₀ + Acredit * p → 0 ≤ rem + K * p →
      |listRemainder E a i ω r - (rem - d₀ - d₁ * v₀)| ≤ eR →
      (E.observed.member a).drift.transform.ψ (listRawInput E a i ω r) =
        max (listRawInput E a i ω r) 0 →
      (E.observed.member a).drift.drive (E.observed.input r ω a i)
        (E.observed.rawMode r ω a i) (mindValue (E.observed.path a r ω) i) =
          d₀ + d₁ * |mindValue (E.observed.path a r ω) i b v| →
      g = (E.observed.member a).activity.g →
      ∀ Jcmp eJ : Fin (N a) → ℝ,
      (∀ l, 0 ≤ Jcmp l) → Jcmp i = rem + K * p →
      (E.observed.member a).activity.σ + ∑ l ∈ Finset.univ.erase i, Jcmp l = S →
      eJ i = d₁ * Ev + eR →
      (∀ l, l ≠ i → |nativeNumerator E a ω r l - Jcmp l| ≤ eJ l) →
      (1 / (E.observed.member a).activity.σ) * ∑ l, eJ l ≤ dT →
      |mindValue (E.observed.path a r ω) i b v - (v₀ + Acredit * p)| ≤ Ev ∧
        0 ≤ mindValue (E.observed.path a r ω) i b v ∧
        |nativeNumerator E a ω r i - (rem + K * p)| ≤ d₁ * Ev + eR ∧
        |targetPath E a i ω r - max ((rem + K * p) / (S + rem + K * p) - g) 0| ≤ dT := by
  filter_upwards [native_numeral_credit E floor]
    with ω hc k a i b v s t r hst htr hr hk identity rate p v₀ ev rv Bv bv d₀ d₁ rem eR S g dT hd
      hstart hcredit hlater hnoise
  dsimp only
  intro hpositive hinput hrem htransform hdrive hg Jcmp eJ hcmp hown hother hei hothers hprice
  have hv := hc k a 32 hk i b v identity s t r hst htr hr rate p v₀ ev rv Bv bv
    hstart hcredit hlater hnoise
  have hc' : |mindValue (E.observed.path a r ω) i b v - (v₀ + rate * ((t : ℝ) - s) * p)| ≤
      ev + ((t : ℝ) - s) * rv + Bv + bv := hv
  have hdv := credit_drive_error hd hc' hpositive hrem hinput
  have hnum := native_affine_numerator E a i ω r b v d₀ d₁ htransform hdrive
  have hi : |nativeNumerator E a ω r i - (rem + d₁ * (rate * ((t : ℝ) - s)) * p)| ≤
      d₁ * (ev + ((t : ℝ) - s) * rv + Bv + bv) + eR := by
    rw [hnum]
    simpa only [mul_assoc] using hdv.2
  refine ⟨hc', hdv.1, hi, ?_⟩
  have hall : ∀ l, |nativeNumerator E a ω r l - Jcmp l| ≤ eJ l := by
    intro l
    by_cases hli : l = i
    · subst l
      rwa [hown, hei]
    · exact hothers l hli
  have herr := list_full_pool_error (g := (E.observed.member a).activity.g)
    (nativeNumerator E a ω r) Jcmp i
    (E.observed.member a).activity.σ_pos (native_numerator_nonnegative E a ω r)
    hcmp hown hother
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _ ↦ hall l))
      (one_div_pos.mpr (E.observed.member a).activity.σ_pos).le).trans hprice)
  simpa only [targetPath, target, nativeNumerator, Real.toNNReal_coe, hg] using herr

end
end MindFormal.A897RecallCompletion
