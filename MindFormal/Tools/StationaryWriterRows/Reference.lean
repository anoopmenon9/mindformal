import MindFormal.Tools.StationaryWriterRows.Moments
import Mathlib.LinearAlgebra.Matrix.PosDef
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.StationaryWriterRows
noncomputable section
open MeasureTheory
open scoped BigOperators
variable {I : Type*} [Fintype I]

def bracket (β e xi : ℝ) (C x w : I → ℝ) (j : I) : ℝ :=
  (1 - β) * C j * (e - ∑ k, x k * w k) + β * xi * (C j - w j)

theorem positive_reference {β e xi : ℝ} (C x w : I → ℝ)
    (hβ : 0 < β) (hβ1 : β < 1) (hxi : 0 < xi)
    (hC : ∀ j, 0 ≤ C j) (hx : ∀ j, 0 ≤ x j)
    (hb : ∀ j, bracket β e xi C x w j = 0) :
    0 < β * xi + (1 - β) * (∑ k, C k * x k) ∧
      ∀ j, w j = C j * ((1 - β) * e + β * xi) /
        (β * xi + (1 - β) * (∑ k, C k * x k)) := by
  let S := ∑ k, C k * x k
  let P := ∑ k, x k * w k
  let a := (1 - β) * e + β * xi
  have hs : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hC k) (hx k)
  have hd : 0 < β * xi + (1 - β) * S :=
    add_pos_of_pos_of_nonneg (mul_pos hβ hxi) (mul_nonneg (by linarith) hs)
  have hj (j : I) : β * xi * w j = C j * (a - (1 - β) * P) := by
    have hh := hb j
    dsimp only [bracket] at hh
    dsimp only [a, P]
    linarith
  have hsum : β * xi * P = S * (a - (1 - β) * P) := by
    calc
      _ = ∑ j, x j * (β * xi * w j) := by
        dsimp only [P]; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      _ = ∑ j, x j * (C j * (a - (1 - β) * P)) := by simp_rw [hj]
      _ = _ := by
        dsimp only [S]; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
  have hp : (β * xi + (1 - β) * S) * P = S * a := by nlinarith [hsum]
  refine ⟨hd, fun j ↦ ?_⟩
  apply (eq_div_iff hd.ne').mpr
  apply mul_left_cancel₀ (mul_pos hβ hxi).ne'
  have hh := congrArg (fun z : ℝ ↦ (β * xi + (1 - β) * S) * z) (hj j)
  have hh' := congrArg (fun z : ℝ ↦ C j * (1 - β) * z) hp
  dsimp only [S, a] at *
  nlinarith [hh, hh']

theorem zero_reference {β e : ℝ} (C x w : I → ℝ) (hβ1 : β < 1) :
    (∀ j, bracket β e 0 C x w j = 0) ↔
      ∀ j, C j * (e - ∑ k, x k * w k) = 0 := by
  simp only [bracket, mul_zero, zero_mul, add_zero, mul_assoc]
  exact forall_congr' fun j ↦ mul_eq_zero_iff_left (show 1 - β ≠ 0 by linarith)

/-- Complete predictor normal equation. The receiver predictor is retained,
and its exact teaching identity makes the self coefficient solve every
presentation. Positive-definite Gram is used through its injectivity. -/
theorem regression_self [DecidableEq I] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : RowData Ω I) (i : I) (U X : ℝ) (_hX : X ≠ 0)
    (_hC : ∀ ω j, R.C ω j = R.x ω j)
    (he : ∀ ω, R.e ω = (U / X) * R.x ω i)
    (hG : (R.G μ).PosDef) :
    let w : I → ℝ := Pi.single (M := fun _ : I ↦ ℝ) i (U / X)
    (∀ ω, R.e ω - ∑ j, R.x ω j * w j = 0) ∧
      (R.G μ).mulVecLin w = R.f μ ∧
      (∀ v, (R.G μ).mulVecLin v = R.f μ ↔ v = w) := by
  classical
  dsimp only
  have hw (ω : Ω) : (∑ j, R.x ω j * Pi.single (M := fun _ : I ↦ ℝ) i (U / X) j) = R.e ω := by
    simp [Pi.single_apply, he, mul_comm]
  have hbal : (R.G μ).mulVecLin (Pi.single (M := fun _ : I ↦ ℝ) i (U / X)) = R.f μ := by
    ext j
    change (∑ k, R.G μ j k * Pi.single (M := fun _ : I ↦ ℝ) i (U / X) k) = R.f μ j
    dsimp only [RowData.G, RowData.f]
    simp [Pi.single_apply, he, integral_const_mul, mul_assoc, mul_comm, mul_left_comm]
  exact ⟨fun ω ↦ sub_eq_zero.mpr (hw ω).symm, hbal,
    fun v ↦ ⟨fun hv ↦ hG.mulVec_injective (hv.trans hbal.symm), fun hv ↦ hv ▸ hbal⟩⟩

/-- Four positive weighted cue/outcome atoms give a full-rank design with
constant, cue and outcome predictors. Amplitudes may be any nonzero scales. -/
theorem four_atom_rank (weight : Bool × Bool → ℝ)
    (hw : ∀ z, 0 < weight z) (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (v : Fin 3 → ℝ) :
    (∑ z : Bool × Bool, weight z *
      (a * v 0 + (if z.1 then b else 0) * v 1 +
        (if z.2 then c else 0) * v 2) ^ 2) = 0 ↔ v = 0 := by
  have hn (z : Bool × Bool) : 0 ≤ weight z *
      (a * v 0 + (if z.1 then b else 0) * v 1 +
        (if z.2 then c else 0) * v 2) ^ 2 := mul_nonneg (hw z).le (sq_nonneg _)
  constructor
  · intro he
    have hz : ∀ z : Bool × Bool,
        a * v 0 + (if z.1 then b else 0) * v 1 +
          (if z.2 then c else 0) * v 2 = 0 := by
      intro z
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ hn z)).mp he z (Finset.mem_univ z)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left (hw z).ne')
    have h0 : v 0 = 0 := by simpa [ha] using hz (false, false)
    have h1 : v 1 = 0 := by simpa [h0, hb] using hz (true, false)
    have h2 : v 2 = 0 := by simpa [h0, hc] using hz (false, true)
    ext j
    fin_cases j <;> assumption
  · rintro rfl
    simp

end
end MindFormal.StationaryWriterRows
