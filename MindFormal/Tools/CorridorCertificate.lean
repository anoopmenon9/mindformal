import MindFormal.Tools.ContractionCertificate
set_option linter.style.header false

/-!
02.20: the checkable form of the corridor's noise term. The actual run's drift is read at its noisy
state, so the corridor charges the field's change over the noise's displacement: a Lipschitz bound
of a field of expressions from the sup norm into a weighted sup norm, on the weighted tube around a
piece's path, certified in rational arithmetic by the same slope enclosure the one-sided checker
uses.
-/

namespace MindFormal
open Set

universe u

namespace PieceData

variable {S P : Type u} (d : PieceData S P) [DecidableEq S] [DecidableEq P]

/-- 02.20: THE QUANTITY CERTIFIED FOR THE NOISE TERM, coordinate i's rate on the weighted box: its
weight times the sum over every state coordinate j of the largest magnitude of i's coefficient
on j. -/
def lipRate (Svars : List S) (F : S → RExpr (S ⊕ P)) (w : S → ℚ) (r : ℚ) (i : S) : ℚ :=
  w i * (Svars.map fun j ↦ imag ((F i).slope (d.wbox w r) (.inl j))).sum

/-- 02.20: THE LIPSCHITZ CHECKER, by rational arithmetic only: every weight positive, every field
coordinate defined on the weighted box, and every coordinate's rate at most K. -/
def lipCheck (Svars : List S) (F : S → RExpr (S ⊕ P)) (w : S → ℚ) (r K : ℚ) : Bool :=
  Svars.all fun i ↦ decide (0 < w i) && ((F i).bound (d.wbox w r)).ok &&
    decide (d.lipRate Svars F w r i ≤ K)

/-- 02.20: soundness of the Lipschitz checker. If it passes (with a list naming every state
variable), then at every time x of the piece, for parameters π within η of their polynomials and
any two states z, z′ within r of the path in the weighted norm, the field's change is at most K
times their distance: ‖W(F(z) − F(z′))‖ ≤ K‖z − z′‖, W the weights' map, ‖·‖ the sup norm. -/
theorem lipCheck_sound [Fintype S] [Finite P] {Svars : List S} {F : S → RExpr (S ⊕ P)}
    {w : S → ℚ} {r K : ℚ} (hS : ∀ v, v ∈ Svars) (hc : d.lipCheck Svars F w r K = true)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) d.h) {π : P → ℝ} (hπ : ∀ v, |π v - d.paramR x v| ≤ d.η)
    {z z' : S → ℝ} (hz : ‖weightMap w (z - d.pathR x)‖ ≤ r)
    (hz' : ‖weightMap w (z' - d.pathR x)‖ ≤ r) :
    ‖weightMap w (fieldR F π z - fieldR F π z')‖ ≤ K * ‖z - z'‖ := by
  have := Fintype.ofFinite P
  simp only [lipCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hw (i : S) : (0 : ℝ) < w i := by exact_mod_cast (hc i (hS i)).1.1
  set B := d.wbox w r with hB
  have inB (y : S → ℝ) (hy : ‖weightMap w (y - d.pathR x)‖ ≤ r) : RExpr.InBox B (Sum.elim y π) :=
    d.inWBox hx y π (fun v ↦ by push_cast; exact abs_sub_le_of_weightMap hy (hw v)) hπ
  have hcoef (i : S) := RExpr.slope_sound B (F i) (hc i (hS i)).1.2 (inB z hz) (inB z' hz')
  choose c hcb hce using hcoef
  set φ := ‖z - z'‖ with hφ
  have hφ0 : 0 ≤ φ := norm_nonneg _
  have hchange (i : S) : fieldR F π z i - fieldR F π z' i = ∑ j, c i (.inl j) * (z j - z' j) := by
    change (F i).eval (Sum.elim z π) - (F i).eval (Sum.elim z' π) = _
    rw [hce i, Fintype.sum_sum_type]
    simp
  have hrow (i : S) : |weightMap w (fieldR F π z - fieldR F π z') i| ≤ K * φ := by
    rw [weightMap_apply, Pi.sub_apply, hchange i, abs_mul, abs_of_pos (hw i)]
    have hnn (j : S) : (0 : ℝ) ≤ (imag ((F i).slope B (.inl j)) : ℝ) :=
      (abs_nonneg _).trans (abs_le_imag (hcb i (.inl j)))
    have hsum : |∑ j, c i (.inl j) * (z j - z' j)| ≤
        ∑ j, (imag ((F i).slope B (.inl j)) : ℝ) * φ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (abs_le_imag (hcb i (.inl j)))
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (z - z') j) (abs_nonneg _) (hnn j)
    have hlist : ∑ j, (imag ((F i).slope B (.inl j)) : ℝ) ≤
        ((Svars.map fun j ↦ imag ((F i).slope B (.inl j))).sum : ℚ) := by
      refine (sum_le_list_sum hS hnn).trans (le_of_eq ?_)
      simp only [Rat.cast_list_sum, List.map_map]
      rfl
    have hrate : ((d.lipRate Svars F w r i : ℚ) : ℝ) ≤ K := by exact_mod_cast (hc i (hS i)).2
    have hrate' : (w i : ℝ) * ((Svars.map fun j ↦ imag ((F i).slope B (.inl j))).sum : ℚ) ≤ K := by
      simpa [lipRate, hB] using hrate
    calc (w i : ℝ) * |∑ j, c i (.inl j) * (z j - z' j)|
        ≤ (w i : ℝ) * (∑ j, (imag ((F i).slope B (.inl j)) : ℝ) * φ) :=
          mul_le_mul_of_nonneg_left hsum (hw i).le
      _ = (w i : ℝ) * (∑ j, (imag ((F i).slope B (.inl j)) : ℝ)) * φ := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (w i : ℝ) * ((Svars.map fun j ↦ imag ((F i).slope B (.inl j))).sum : ℚ) * φ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlist (hw i).le) hφ0
      _ ≤ K * φ := mul_le_mul_of_nonneg_right hrate' hφ0
  rcases isEmpty_or_nonempty S with hS0 | ⟨⟨i0⟩⟩
  · have : weightMap w (fieldR F π z - fieldR F π z') = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]
    have : z - z' = 0 := Subsingleton.elim _ _
    rw [hφ, this, norm_zero, mul_zero]
  · have hnn : 0 ≤ K * φ := (abs_nonneg _).trans (hrow i0)
    exact (pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ by rw [Real.norm_eq_abs]; exact hrow i

end PieceData

end MindFormal
