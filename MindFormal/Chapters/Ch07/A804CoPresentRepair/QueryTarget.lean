import MindFormal.Chapters.Ch07.A804CoPresentRepair.Subclass
import MindFormal.Chapters.Ch07.A804CoPresentRepair.ReadScalar

set_option linter.style.header false

/-! (C7)'s held query target against its fixed point, and a congruence for the
reflected scalar dynamics. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {N n : ℕ} {T : Type*}

/-- The query target at a state whose links are within dW of G, against the
fixed point x* = T(x*, G): |T_i - x*_i| ≤ (Σ|G|/σ)‖x - x*‖ + N²X dW/σ. -/
theorem hom_query_target {d : MindDriftData (Fin N) n T Unit} {m : ℝ} (hd : HomSubclass d m)
    (uQ : Fin N → ℝ) (G : Fin N → Fin N → ℝ) (xs : Fin N → ℝ)
    (hxs : ∀ i, xs i = normalizedTarget d.activity.σ d.activity.g
      (fun j ↦ max (uQ j + ∑ k, G j k * xs k) 0) i)
    {X dW : ℝ} (hX : 0 ≤ X) (s : MindState (Fin N) n T Unit)
    (hx : ∀ j, 0 ≤ mindActivity s j ∧ mindActivity s j ≤ X)
    (hW : ∀ j k, |mindRelation s j k - G j k| ≤ dW) (i : Fin N) :
    |normalizedTarget d.activity.σ d.activity.g (assembledInputs d uQ 0 s) i - xs i| ≤
      (∑ j, ∑ k, |G j k|) / d.activity.σ * ‖fun k ↦ mindActivity s k - xs k‖ +
        N * N * X * dW / d.activity.σ := by
  have hσ := d.activity.σ_pos
  set D := ‖fun k ↦ mindActivity s k - xs k‖
  have hD0 : 0 ≤ D := norm_nonneg _
  have hcoord (k : Fin N) : |mindActivity s k - xs k| ≤ D :=
    norm_le_pi_norm (fun k ↦ mindActivity s k - xs k) k
  have hJ : ∀ j, 0 ≤ assembledInputs d uQ 0 s j := fun j ↦ by
    rw [hom_inputs hd]; exact le_max_right _ _
  have hJs : ∀ j, 0 ≤ max (uQ j + ∑ k, G j k * xs k) 0 := fun _ ↦ le_max_right _ _
  have hlip := normalizedTarget_lipschitz hσ _ _ hJ hJs i (g := d.activity.g)
  rw [← hxs i] at hlip
  have hrow (j : Fin N) : |assembledInputs d uQ 0 s j - max (uQ j + ∑ k, G j k * xs k) 0| ≤
      N * X * dW + (∑ k, |G j k|) * D := by
    rw [hom_inputs hd]
    refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    calc |∑ k, (mindRelation s j k * mindActivity s k - G j k * xs k)|
        ≤ ∑ k, |mindRelation s j k * mindActivity s k - G j k * xs k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, (X * dW + |G j k| * D) := by
          apply Finset.sum_le_sum; intro k _
          have h1 : mindRelation s j k * mindActivity s k - G j k * xs k =
              (mindRelation s j k - G j k) * mindActivity s k +
                G j k * (mindActivity s k - xs k) := by ring
          rw [h1]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg (hx k).1, mul_comm]
            exact mul_le_mul (hx k).2 (hW j k) (abs_nonneg _) hX
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord k) (abs_nonneg _)
      _ = N * X * dW + (∑ k, |G j k|) * D := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_mul]; ring
  calc _ ≤ (1 / d.activity.σ) * ∑ l, |assembledInputs d uQ 0 s l -
        max (uQ l + ∑ k, G l k * xs k) 0| := hlip
    _ ≤ (1 / d.activity.σ) * ∑ l, (N * X * dW + (∑ k, |G l k|) * D) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hrow l) (by positivity)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul]
        field_simp
        ring

/-- Reflected scalar dynamics depend on the drift only off the starting instant. -/
theorem scalarDynamics_congr {H : ℝ} (hH : 0 ≤ H) (x w : C(HorizonTime H, ℝ)) {f f' : ℝ → ℝ}
    (hx : ScalarDynamics hH x w f) (hff : ∀ s ∈ Ioc 0 H, f s = f' s) :
    ScalarDynamics hH x w f' := by
  obtain ⟨hint, ⟨k, hk0, hkm, hkf, heq⟩, hnn⟩ := hx
  have hint' : IntervalIntegrable f' volume 0 H := by
    apply hint.congr
    rw [uIoc_of_le hH]
    exact hff
  refine ⟨hint', ⟨k, hk0, hkm, hkf, fun t ↦ ?_⟩, hnn⟩
  rw [heq t]
  have hI : (∫ s in (0 : ℝ)..(t : ℝ), f s) = ∫ s in (0 : ℝ)..(t : ℝ), f' s := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le t.property.1] at hs
    exact hff s ⟨hs.1, hs.2.trans t.property.2⟩
  rw [hI]

end
end MindFormal.A798CoPresentRecruit
