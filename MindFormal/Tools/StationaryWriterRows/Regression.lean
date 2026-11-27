import MindFormal.Tools.StationaryWriterRows.Reference
import Mathlib.Algebra.Order.Star.Real
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.StationaryWriterRows
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators

def cueDesign (a b c : ℝ) : Matrix (Bool × Bool) (Fin 3) ℝ :=
  fun z ↦ ![a, if z.1 then b else 0, if z.2 then c else 0]

/-- The four positive-probability cue/outcome atoms, with positive gain on
each atom, have a positive-definite complete context/cue/outcome Gram. The
weights are probability times gain; there is no unweighted sampling step. -/
theorem four_atom_gram (p gain : Bool × Bool → ℝ)
    (hp : ∀ z, 0 < p z) (hg : ∀ z, 0 < gain z)
    (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((cueDesign a b c)ᴴ * Matrix.diagonal (fun z ↦ p z * gain z) *
      cueDesign a b c).PosDef := by
  have hD : Function.Injective (cueDesign a b c).mulVec := by
    intro v w h
    have hh : (cueDesign a b c).mulVec (v - w) = 0 := by simp [Matrix.mulVec_sub, h]
    have hq : (∑ z : Bool × Bool, (p z * gain z) *
        (a * (v - w) 0 + (if z.1 then b else 0) * (v - w) 1 +
          (if z.2 then c else 0) * (v - w) 2) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      have hz := congrFun hh z
      have he : a * (v - w) 0 + (if z.1 then b else 0) * (v - w) 1 +
          (if z.2 then c else 0) * (v - w) 2 = 0 := by
        simpa [cueDesign, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc] using hz
      rw [he]
      ring
    exact sub_eq_zero.mp ((four_atom_rank (fun z ↦ p z * gain z)
      (fun z ↦ mul_pos (hp z) (hg z)) a b c ha hb hc (v - w)).mp hq)
  exact (Matrix.PosDef.diagonal (fun z ↦ mul_pos (hp z) (hg z))).conjTranspose_mul_mul_same hD

/-- The full-rank condition uses all four cue/outcome combinations, also
on an arbitrary probability space and with arbitrarily correlated cases. -/
theorem four_combinations_full_rank {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (cue outcome : Ω → Bool)
    (hfour : ∀ z : Bool × Bool, 0 < μ {ω | (cue ω, outcome ω) = z})
    (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (v : Fin 3 → ℝ) :
    (∀ᵐ ω ∂μ, a * v 0 + (if cue ω then b else 0) * v 1 +
      (if outcome ω then c else 0) * v 2 = 0) ↔ v = 0 := by
  constructor
  · intro he
    have hz (z : Bool × Bool) :
        a * v 0 + (if z.1 then b else 0) * v 1 + (if z.2 then c else 0) * v 2 = 0 := by
      by_contra hn
      have hsub : {ω | (cue ω, outcome ω) = z} ⊆
          {ω | ¬(a * v 0 + (if cue ω then b else 0) * v 1 +
            (if outcome ω then c else 0) * v 2 = 0)} := by
        intro ω hω
        have h1 : cue ω = z.1 := congrArg Prod.fst hω
        have h2 : outcome ω = z.2 := congrArg Prod.snd hω
        change ¬(_ = 0)
        rw [h1, h2]
        exact hn
      have hm := (measure_mono hsub).trans_eq (ae_iff.mp he)
      exact (not_lt_of_ge hm) (hfour z)
    apply (four_atom_rank (fun _ ↦ 1) (fun _ ↦ by norm_num) a b c ha hb hc v).mp
    simp only [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
  · rintro rfl
    exact Filter.Eventually.of_forall fun _ ↦ by simp

/-- The stipulated regression profile has the actual receiver as a
predictor. This is a separate coefficient comparison, with beta=0 only as
a boundary diagnostic, and makes no replacement of the native II process. -/
theorem indicator_regression {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (μ : Measure Ω) (R : RowData Ω I) (i : I) (outcome : Ω → Bool)
    (U X : ℝ) (hX : 0 < X) (_hM : ∀ ω, 0 < R.M ω)
    (hC : ∀ ω j, R.C ω j = R.x ω j)
    (hxi : ∀ ω, R.x ω i = X * (if outcome ω then 1 else 0))
    (hei : ∀ ω, R.e ω = U * (if outcome ω then 1 else 0))
    (hG : (R.G μ).PosDef) :
    let w : I → ℝ := Pi.single i (U / X)
    (∀ ω, R.e ω - ∑ j, R.x ω j * w j = 0) ∧
      (R.G μ).mulVecLin w = R.f μ ∧
      (∀ v, (R.G μ).mulVecLin v = R.f μ ↔ v = w) := by
  apply regression_self μ R i U X hX.ne' hC _ hG
  intro ω
  rw [hxi, hei]
  field_simp

end
end MindFormal.StationaryWriterRows
