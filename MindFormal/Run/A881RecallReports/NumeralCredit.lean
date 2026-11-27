import MindFormal.Run.GivenHistoryDynamics.Equations
import MindFormal.Run.A674GeneralNoise.Geometry
import MindFormal.Run.CompanionAttention.WriteBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory GivenHistoryDynamics CompanionAttention
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Direct signed III integration of the numeral credit. The error pays
the complete coefficient during credit, every later cross-credit/cancellation
term, and the original value innovation; no value is preset or clamped. -/
theorem native_numeral_credit (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i : Fin (N a)) (b : Fin (n a)) (v : V a),
      (∀ δ, (E.observed.member a).drift.response δ = δ) →
      ∀ s t r : ℝ≥0, s ≤ t → t ≤ r → r ≤ H →
      ∀ rate p v₀ ev rv Bv bv : ℝ,
      |mindValue (E.observed.path a s ω) i b v - v₀| ≤ ev →
      (∀ u ∈ Icc (s : ℝ) t, |valueForcing E a ω i b v u.toNNReal - rate * p| ≤ rv) →
      |∫ u in (t : ℝ)..r, writer E a ω u.toNNReal (.inr (.inr (.inl (i, b, v))))| ≤ Bv →
      |innovation E k a (.inr (.inr (.inl (i, b, v)))) ω r -
        innovation E k a (.inr (.inr (.inl (i, b, v)))) ω s| ≤ bv →
      |mindValue (E.observed.path a r ω) i b v - (v₀ + rate * ((t : ℝ) - s) * p)| ≤
        ev + ((t : ℝ) - s) * rv + Bv + bv := by
  filter_upwards [coordinate_increment E, coordinate_dynamics E,
    A674GeneralNoise.floor_only_push E floor]
    with ω hinc hdyn hp k a H hH i b v identity s t r hst htr hrH
      rate p v₀ ev rv Bv bv hstart hcredit hlater hn
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inr (.inl (i, b, v)))
  have hall := (hdyn k a H hH c).1
  have hi (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ H) :
      IntervalIntegrable (fun u : ℝ ↦ writer E a ω u.toNNReal c) volume s t :=
    hall.mono_set (by
      rw [uIcc_of_le (show (s : ℝ) ≤ t from hst), uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc s.coe_nonneg (show (t : ℝ) ≤ H from ht))
  have hit := hi s t hst (htr.trans hrH)
  have hgap := hi t r htr hrH
  have herr := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := (s : ℝ)) (b := (t : ℝ)) (f := fun u : ℝ ↦ writer E a ω u.toNNReal c - rate * p)
    (C := rv) (Filter.Eventually.of_forall fun u hu ↦ by
      rw [uIoc_of_le (show (s : ℝ) ≤ t from hst)] at hu
      rw [Real.norm_eq_abs, value_writer E a ω u.toNNReal i b v identity]
      exact hcredit u ⟨hu.1.le, hu.2⟩)
  rw [intervalIntegral.integral_sub hit intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))] at herr
  have heq := hinc k a H hH c s r (hst.trans htr) hrH
  rw [(hp a r).2.1 i b v, (hp a s).2.1 i b v, sub_self, add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals hit hgap] at heq
  change mindValue (E.observed.path a r ω) i b v - mindValue (E.observed.path a s ω) i b v = _ at heq
  exact abs_le.mpr ⟨by nlinarith [(abs_le.mp hstart).1, (abs_le.mp herr).1,
    (abs_le.mp hlater).1, (abs_le.mp hn).1],
    by nlinarith [(abs_le.mp hstart).2, (abs_le.mp herr).2, (abs_le.mp hlater).2, (abs_le.mp hn).2]⟩

/-- New list/position II acquisition from an allowed zero pair, followed
by the complete later signed writer and original-noise retention bill. -/
theorem native_new_pair (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0), H ≤ (E.equations.window k).time ω →
      ∀ (i j : Fin (N a)) (s t r : ℝ≥0), s ≤ t → t ≤ r → r ≤ H →
      ∀ aLo pLo pHi wHi error mLo bW F bR : ℝ,
      mindRelation (E.observed.path a s ω) i j = 0 →
      BindingEnclosure E a ω i j s t aLo pLo pHi wHi error mLo →
      |innovation E k a (.inl (i, j)) ω t - innovation E k a (.inl (i, j)) ω s| ≤ bW →
      (∀ u ∈ Icc (t : ℝ) r, |writer E a ω u.toNNReal (.inl (i, j))| ≤ F) →
      |innovation E k a (.inl (i, j)) ω r - innovation E k a (.inl (i, j)) ω t| ≤ bR →
      mLo * bindingMargin (E.observed.member a).β aLo pLo pHi wHi error * ((t : ℝ) - s) -
        bW - F * ((r : ℝ) - t) - bR ≤ mindRelation (E.observed.path a r ω) i j := by
  filter_upwards [native_binding E floor, native_retention E floor]
    with ω hb hr k a H hH i j s t r hst htr hrH aLo pLo pHi wHi error mLo bW F bR
      hzero hen hnoise hafter hn
  have hbind := hb k a H hH i j s t hst (htr.trans hrH) aLo pLo pHi wHi error mLo bW hen hnoise
  have hretain := hr k a H hH i j t r htr hrH F bR hafter hn
  rw [hzero] at hbind
  linarith [(abs_le.mp hretain).1]

end
end MindFormal.A881RecallReports
