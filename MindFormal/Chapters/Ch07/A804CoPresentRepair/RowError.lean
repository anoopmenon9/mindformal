import MindFormal.Chapters.Ch07Concepts.CoholdingRowError
import MindFormal.Run.CoholdingCertificate.RowEstimate
import MindFormal.Tools.ReceiptTiming.IntegralGronwall

set_option linter.style.header false

/-! (C4) at the subclass's free constants: the actual learned row i, written by
both II writers along any activity/trace history in the box, stays within
(E_0 + K_ref A_i + F_i + 3b) exp(A_i) of the constant-coholding (C1) row. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory ConceptPreparation CoholdingCertificate
open scoped BigOperators

variable {N : ℕ}

/-- Row i's complete II writer at activities x, traces r (c=r), row w, drive Ui
and constant gain m: m[(1-β) r_j (Ui - Σ w_l x_l) + β x_i (r_j - w_j)]. -/
def rowWriter (m β Ui : ℝ) (i : Fin N) (x r w : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ m * ((1 - β) * r j * (Ui - ∑ l, w l * x l) + β * x i * (r j - w j))

theorem rowWriter_continuous (m β Ui : ℝ) (i : Fin N) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      rowWriter m β Ui i p.1 p.2.1 p.2.2) := by
  apply continuous_pi; intro j; unfold rowWriter; fun_prop

theorem lift_inner (v w : Fin N → ℝ) :
    inner ℝ (euclideanLift v) (euclideanLift w) = ∑ l, v l * w l := by
  simp only [euclideanLift_apply, activityVector, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

theorem abs_sum_le_lift (v w : Fin N → ℝ) :
    |∑ l, v l * w l| ≤ ‖euclideanLift v‖ * ‖euclideanLift w‖ := by
  rw [← lift_inner]; exact abs_real_inner_le_norm _ _

theorem coord_le_lift (v : Fin N → ℝ) (i : Fin N) : |v i| ≤ ‖euclideanLift v‖ := by
  have h := PiLp.norm_apply_le (euclideanLift v) i
  simpa [euclideanLift_apply, activityVector] using h

theorem lift_box_norm {r : Fin N → ℝ} {X : ℝ} (hX : 0 ≤ X) (hr : ∀ j, 0 ≤ r j ∧ r j ≤ X) :
    ‖euclideanLift r‖ ≤ Real.sqrt N * X := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hX, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc ∑ j, ‖(euclideanLift r) j‖ ^ 2 ≤ ∑ _ : Fin N, X ^ 2 := by
        apply Finset.sum_le_sum; intro j _
        simp only [euclideanLift_apply, activityVector, Real.norm_eq_abs, sq_abs]
        exact pow_le_pow_left₀ (hr j).1 (hr j).2 2
    _ = _ := by simp

/-- The writer's forcing error against the held comparison at the actual row:
φ + κ‖w‖ with the printed coefficients. -/
theorem rowWriter_forcing_bound {m β Ui U X : ℝ} (hm : 0 ≤ m) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hX : 0 ≤ X) (hUi : |Ui| ≤ U) (i : Fin N) (a x r w : Fin N → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ X) (hr : ∀ j, 0 ≤ r j ∧ r j ≤ X) :
    ‖euclideanLift (rowWriter m β Ui i x r w) - heldVector m β Ui (a i) a w‖ ≤
      m * (((1 - β) * U + β * X) * ‖euclideanLift (r - a)‖ +
        β * ‖euclideanLift a‖ * ‖euclideanLift (x - a)‖) +
      m * (((1 - β) * Real.sqrt N * X + β) * ‖euclideanLift (x - a)‖ +
        (1 - β) * ‖euclideanLift a‖ * ‖euclideanLift (r - a)‖) * ‖euclideanLift w‖ := by
  set ζ := 1 - β with hζ
  have hζ0 : 0 ≤ ζ := by linarith
  set c1 := ζ * Ui + β * x i
  set c2 := β * (x i - a i)
  set c3 := ∑ l, (x l - a l) * w l
  set c4 := ∑ l, a l * w l
  have hdecomp : euclideanLift (rowWriter m β Ui i x r w) - heldVector m β Ui (a i) a w =
      m • (c1 • euclideanLift (r - a) + c2 • euclideanLift a -
        ζ • (c3 • euclideanLift r + c4 • euclideanLift (r - a)) - c2 • euclideanLift w) := by
    simp only [heldVector, ← map_smul, ← map_add, ← map_sub]
    congr 1
    funext j
    simp only [rowWriter, coholdLoss_apply, coholdSource, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, c1, c2, c3, c4, ζ]
    have h1 : ∑ l, w l * x l = ∑ l, (x l - a l) * w l + ∑ l, a l * w l := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h1]; ring
  have hxa := coord_le_lift (x - a) i
  simp only [Pi.sub_apply] at hxa
  have hc1 : |c1| ≤ ζ * U + β * X := by
    calc |c1| ≤ |ζ * Ui| + |β * x i| := abs_add_le _ _
      _ ≤ ζ * U + β * X := by
        rw [abs_mul, abs_mul, abs_of_nonneg hζ0, abs_of_nonneg hβ0, abs_of_nonneg (hx i).1]
        exact add_le_add (mul_le_mul_of_nonneg_left hUi hζ0)
          (mul_le_mul_of_nonneg_left (hx i).2 hβ0)
  have hc2 : |c2| ≤ β * ‖euclideanLift (x - a)‖ := by
    rw [abs_mul, abs_of_nonneg hβ0]; exact mul_le_mul_of_nonneg_left hxa hβ0
  have hc3 : |c3| ≤ ‖euclideanLift (x - a)‖ * ‖euclideanLift w‖ := by
    have := abs_sum_le_lift (x - a) w
    simpa only [Pi.sub_apply] using this
  have hc4 : |c4| ≤ ‖euclideanLift a‖ * ‖euclideanLift w‖ := abs_sum_le_lift a w
  have hrn := lift_box_norm hX hr
  rw [hdecomp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm]
  have hA := norm_nonneg (euclideanLift a)
  have hW := norm_nonneg (euclideanLift w)
  have hXA := norm_nonneg (euclideanLift (x - a))
  have hRA := norm_nonneg (euclideanLift (r - a))
  have hbound : ‖c1 • euclideanLift (r - a) + c2 • euclideanLift a -
      ζ • (c3 • euclideanLift r + c4 • euclideanLift (r - a)) - c2 • euclideanLift w‖ ≤
      (ζ * U + β * X) * ‖euclideanLift (r - a)‖ + β * ‖euclideanLift (x - a)‖ *
        ‖euclideanLift a‖ + ζ * ((‖euclideanLift (x - a)‖ * ‖euclideanLift w‖) *
          (Real.sqrt N * X) + (‖euclideanLift a‖ * ‖euclideanLift w‖) *
            ‖euclideanLift (r - a)‖) + β * ‖euclideanLift (x - a)‖ * ‖euclideanLift w‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hc1 hRA
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hc2 hA
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hζ0]
      apply mul_le_mul_of_nonneg_left _ hζ0
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hc3 hrn (norm_nonneg _) (by positivity)
      · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hc4 hRA
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hc2 hW
  calc m * ‖_‖ ≤ m * ((ζ * U + β * X) * ‖euclideanLift (r - a)‖ + β * ‖euclideanLift (x - a)‖ *
        ‖euclideanLift a‖ + ζ * ((‖euclideanLift (x - a)‖ * ‖euclideanLift w‖) *
          (Real.sqrt N * X) + (‖euclideanLift a‖ * ‖euclideanLift w‖) *
            ‖euclideanLift (r - a)‖) + β * ‖euclideanLift (x - a)‖ * ‖euclideanLift w‖) :=
        mul_le_mul_of_nonneg_left hbound hm
    _ = _ := by ring

/-- (C4)'s error equation at free β: the actual row minus the closed (C1) row has
the exact two-mode loss and the derived forcing error. -/
theorem row_error_equation (m β Ui : ℝ) (i : Fin N) (a w₀ : Fin N → ℝ) {H : ℝ}
    (x r w : ℝ → Fin N → ℝ) (ξ : ℝ → EuclideanSpace ℝ (Fin N))
    (hx : Continuous x) (hr : Continuous r) (hw : Continuous w)
    (hA : 0 < ∑ j, a j ^ 2) (hd : (1 - β) * ∑ j, a j ^ 2 + β * a i ≠ 0)
    (heq : ∀ t ∈ Icc 0 H, euclideanLift (w t) = euclideanLift (w 0) +
      (∫ u in (0 : ℝ)..t, euclideanLift (rowWriter m β Ui i (x u) (r u) (w u))) + ξ t) :
    ∀ t ∈ Icc 0 H, euclideanLift (w t - coholdRow m β Ui (a i) a w₀ t) =
      euclideanLift (w 0 - w₀) +
        (∫ u in (0 : ℝ)..t, (euclideanLift (rowWriter m β Ui i (x u) (r u) (w u)) -
            heldVector m β Ui (a i) a (w u)) -
          (m * ((1 - β) * (∑ j, a j ^ 2) + β * a i)) •
            (activitySpan a).starProjection
              (euclideanLift (w u - coholdRow m β Ui (a i) a w₀ u)) -
          (m * β * a i) • (activitySpan a)ᗮ.starProjection
            (euclideanLift (w u - coholdRow m β Ui (a i) a w₀ u))) + ξ t := by
  intro t ht
  have hG : Continuous (fun u ↦ euclideanLift (rowWriter m β Ui i (x u) (r u) (w u))) :=
    euclideanLift.continuous.comp ((rowWriter_continuous m β Ui i).comp
      (hx.prodMk (hr.prodMk hw)))
  have hactual : IntervalIntegrable
      (fun u ↦ euclideanLift (rowWriter m β Ui i (x u) (r u) (w u))) volume 0 t :=
    hG.intervalIntegrable 0 t
  have href : IntervalIntegrable (fun u ↦
      heldVector m β Ui (a i) a (coholdRow m β Ui (a i) a w₀ u)) volume 0 t :=
    ((heldVector_continuous m β Ui (a i) a).comp
      (coholdRow_continuous m β Ui (a i) a w₀)).intervalIntegrable 0 t
  have hi : (∫ u in (0 : ℝ)..t, euclideanLift (rowWriter m β Ui i (x u) (r u) (w u)) -
        heldVector m β Ui (a i) a (coholdRow m β Ui (a i) a w₀ u)) =
      (∫ u in (0 : ℝ)..t, euclideanLift (rowWriter m β Ui i (x u) (r u) (w u))) -
        ∫ u in (0 : ℝ)..t, heldVector m β Ui (a i) a (coholdRow m β Ui (a i) a w₀ u) :=
    intervalIntegral.integral_sub hactual href
  have hsplit (u : ℝ) : euclideanLift (rowWriter m β Ui i (x u) (r u) (w u)) -
      heldVector m β Ui (a i) a (coholdRow m β Ui (a i) a w₀ u) =
      (euclideanLift (rowWriter m β Ui i (x u) (r u) (w u)) -
          heldVector m β Ui (a i) a (w u)) -
        (m * ((1 - β) * (∑ j, a j ^ 2) + β * a i)) •
          (activitySpan a).starProjection
            (euclideanLift (w u - coholdRow m β Ui (a i) a w₀ u)) -
        (m * β * a i) • (activitySpan a)ᗮ.starProjection
          (euclideanLift (w u - coholdRow m β Ui (a i) a w₀ u)) := by
    have h := heldVector_difference_spectral m β Ui (a i) a (w u)
      (coholdRow m β Ui (a i) a w₀ u)
    rw [show euclideanLift (rowWriter m β Ui i (x u) (r u) (w u)) -
        heldVector m β Ui (a i) a (coholdRow m β Ui (a i) a w₀ u) =
      (euclideanLift (rowWriter m β Ui i (x u) (r u) (w u)) -
          heldVector m β Ui (a i) a (w u)) +
        (heldVector m β Ui (a i) a (w u) -
          heldVector m β Ui (a i) a (coholdRow m β Ui (a i) a w₀ u)) by abel, h]
    module
  simp_rw [← hsplit]
  rw [map_sub, map_sub, heq t ht, coholdVector_integral m β Ui (a i) a w₀ hA hd t, hi]
  abel

/-- (C4) at free constants: Gronwall over the two-mode estimate. -/
theorem row_error_gronwall {m β Ui U X Kref b H : ℝ} (hm : 0 ≤ m) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hX : 0 ≤ X) (hUi : |Ui| ≤ U) (hH : 0 ≤ H) (i : Fin N)
    (a w₀ : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) (hA : 0 < ∑ j, a j ^ 2)
    (x r w : ℝ → Fin N → ℝ) (ξ : ℝ → EuclideanSpace ℝ (Fin N))
    (hx : Continuous x) (hr : Continuous r) (hw : Continuous w) (hξ : Continuous ξ)
    (hbox : ∀ t ∈ Icc 0 H, ∀ j, (0 ≤ x t j ∧ x t j ≤ X) ∧ (0 ≤ r t j ∧ r t j ≤ X))
    (hb : ∀ t ∈ Icc 0 H, ‖ξ t‖ ≤ b)
    (href : ∀ t ∈ Icc 0 H, ‖euclideanLift (coholdRow m β Ui (a i) a w₀ t)‖ ≤ Kref)
    (heq : ∀ t ∈ Icc 0 H, euclideanLift (w t) = euclideanLift (w 0) +
      (∫ u in (0 : ℝ)..t, euclideanLift (rowWriter m β Ui i (x u) (r u) (w u))) + ξ t) :
    let κ := fun u ↦ m * (((1 - β) * Real.sqrt N * X + β) * ‖euclideanLift (x u - a)‖ +
      (1 - β) * ‖euclideanLift a‖ * ‖euclideanLift (r u - a)‖)
    let φ := fun u ↦ m * (((1 - β) * U + β * X) * ‖euclideanLift (r u - a)‖ +
      β * ‖euclideanLift a‖ * ‖euclideanLift (x u - a)‖)
    ‖euclideanLift (w H - coholdRow m β Ui (a i) a w₀ H)‖ ≤
      (‖euclideanLift (w 0 - w₀)‖ + Kref * (∫ u in (0 : ℝ)..H, κ u) +
        (∫ u in (0 : ℝ)..H, φ u) + 3 * b) * Real.exp (∫ u in (0 : ℝ)..H, κ u) := by
  intro κ φ
  have hζ0 : 0 ≤ 1 - β := by linarith
  have hd : (1 - β) * ∑ j, a j ^ 2 + β * a i ≠ 0 :=
    (add_pos_of_pos_of_nonneg (mul_pos (by linarith) hA) (mul_nonneg hβ0 (ha i))).ne'
  let e := fun t ↦ euclideanLift (w t - coholdRow m β Ui (a i) a w₀ t)
  let F := fun u ↦ euclideanLift (rowWriter m β Ui i (x u) (r u) (w u)) -
    heldVector m β Ui (a i) a (w u)
  have he : Continuous e := euclideanLift.continuous.comp
    (hw.sub (coholdRow_continuous m β Ui (a i) a w₀))
  have hF : Continuous F := (euclideanLift.continuous.comp ((rowWriter_continuous m β Ui i).comp
    (hx.prodMk (hr.prodMk hw)))).sub ((heldVector_continuous m β Ui (a i) a).comp hw)
  have hκc : Continuous κ := by
    have h1 : Continuous fun u ↦ ‖euclideanLift (x u - a)‖ :=
      (euclideanLift.continuous.comp (hx.sub continuous_const)).norm
    have h2 : Continuous fun u ↦ ‖euclideanLift (r u - a)‖ :=
      (euclideanLift.continuous.comp (hr.sub continuous_const)).norm
    exact continuous_const.mul ((continuous_const.mul h1).add (continuous_const.mul h2))
  have hφc : Continuous φ := by
    have h1 : Continuous fun u ↦ ‖euclideanLift (x u - a)‖ :=
      (euclideanLift.continuous.comp (hx.sub continuous_const)).norm
    have h2 : Continuous fun u ↦ ‖euclideanLift (r u - a)‖ :=
      (euclideanLift.continuous.comp (hr.sub continuous_const)).norm
    exact continuous_const.mul ((continuous_const.mul h2).add (continuous_const.mul h1))
  have hκ0 : ∀ u, 0 ≤ κ u := fun u ↦ by positivity
  have hφ0 : ∀ u, 0 ≤ φ u := fun u ↦ by
    have hU0 : 0 ≤ U := (abs_nonneg _).trans hUi
    positivity
  have herr := row_error_equation m β Ui i a w₀ x r w ξ hx hr hw hA hd heq
  have hF_le (u : ℝ) (hu : u ∈ Icc 0 H) : ‖F u‖ ≤ φ u + κ u * (‖e u‖ + Kref) := by
    have hfb := rowWriter_forcing_bound hm hβ0 hβ1.le hX hUi i a (x u) (r u) (w u)
      (fun j ↦ (hbox u hu j).1) (fun j ↦ (hbox u hu j).2)
    have hwn : ‖euclideanLift (w u)‖ ≤ ‖e u‖ + Kref := by
      have : euclideanLift (w u) = e u + euclideanLift (coholdRow m β Ui (a i) a w₀ u) := by
        simp only [e, map_sub, sub_add_cancel]
      rw [this]; exact (norm_add_le _ _).trans (add_le_add le_rfl (href u hu))
    calc ‖F u‖ ≤ φ u + κ u * ‖euclideanLift (w u)‖ := hfb
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hwn (hκ0 u))
  set Acst := ‖euclideanLift (w 0 - w₀)‖ + Kref * (∫ u in (0 : ℝ)..H, κ u) +
    (∫ u in (0 : ℝ)..H, φ u) + 3 * b with hAcst
  have hKref : 0 ≤ Kref := (norm_nonneg _).trans (href 0 ⟨le_rfl, hH⟩)
  have hstep : ∀ t ∈ Icc 0 H, ‖e t‖ ≤ Acst + ∫ s in (0 : ℝ)..t, κ s * ‖e s‖ := by
    intro t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 H := Icc_subset_Icc le_rfl ht.2
    have hbound := two_mode_row_estimate (activitySpan a) ht.1 e ξ F
      (fun _ ↦ m * ((1 - β) * (∑ j, a j ^ 2) + β * a i)) (fun _ ↦ m * β * a i)
      (euclideanLift (w 0 - w₀)) he hξ hF continuous_const continuous_const
      (fun _ _ ↦ mul_nonneg hm (add_nonneg (mul_nonneg hζ0 (le_of_lt hA))
        (mul_nonneg hβ0 (ha i)))) (fun _ _ ↦ mul_nonneg (mul_nonneg hm hβ0) (ha i))
      (fun s hs ↦ hb s (hsub hs)) (fun s hs ↦ herr s (hsub hs))
    have hcA : Continuous (fun u ↦ φ u + κ u * Kref) := hφc.add (hκc.mul continuous_const)
    have hcB : Continuous (fun u ↦ κ u * ‖e u‖) := hκc.mul he.norm
    have hint : (∫ u in (0 : ℝ)..t, ‖F u‖) ≤
        (∫ u in (0 : ℝ)..t, (φ u + κ u * Kref)) + ∫ u in (0 : ℝ)..t, κ u * ‖e u‖ := by
      rw [← intervalIntegral.integral_add (hcA.intervalIntegrable _ _)
        (hcB.intervalIntegrable _ _)]
      apply intervalIntegral.integral_mono_on ht.1 (hF.norm.intervalIntegrable _ _)
        ((hcA.add hcB).intervalIntegrable _ _)
      intro u hu
      refine (hF_le u (hsub hu)).trans (le_of_eq ?_)
      simp only [Pi.add_apply]; ring
    have hmono : (∫ u in (0 : ℝ)..t, (φ u + κ u * Kref)) ≤
        (∫ u in (0 : ℝ)..H, φ u) + Kref * (∫ u in (0 : ℝ)..H, κ u) := by
      have hcA : Continuous (fun u ↦ φ u + κ u * Kref) := hφc.add (hκc.mul continuous_const)
      have h1 : (∫ u in (0 : ℝ)..t, (φ u + κ u * Kref)) ≤
          ∫ u in (0 : ℝ)..H, (φ u + κ u * Kref) :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall fun u ↦ add_nonneg (hφ0 u) (mul_nonneg (hκ0 u) hKref))
          (hcA.intervalIntegrable _ _)
      have h2 : (∫ u in (0 : ℝ)..H, (φ u + κ u * Kref)) =
          (∫ u in (0 : ℝ)..H, φ u) + Kref * (∫ u in (0 : ℝ)..H, κ u) := by
        have hcK : Continuous (fun u ↦ κ u * Kref) := hκc.mul continuous_const
        rw [intervalIntegral.integral_add (hφc.intervalIntegrable _ _)
          (hcK.intervalIntegrable _ _), intervalIntegral.integral_mul_const, mul_comm]
      linarith
    have he0 : e 0 = euclideanLift (w 0 - w₀) := by
      simp only [e, coholdRow_zero]
    change ‖e t‖ ≤ ‖euclideanLift (w 0 - w₀)‖ + (∫ u in (0 : ℝ)..t, ‖F u‖) + 3 * b at hbound
    rw [hAcst]
    linarith
  have hg := ReceiptTiming.integral_gronwall hH κ (fun t ↦ ‖e t‖) hκc he.norm
    (fun t _ ↦ hκ0 t) hstep H ⟨hH, le_rfl⟩
  exact hg

end
end MindFormal.A798CoPresentRecruit
