import MindFormal.Equations.A881AcquiredRoutes.FormationPlan
import MindFormal.Equations.TargetLipschitz
set_option linter.style.header false

/-! Full II and full-pool constants for R5. Values remain in the native
state; the homogeneous drive and constant gain make these bounds independent
of their realized values. The bank norm is the induced maximum row sum. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set
open scoped BigOperators

variable {N n : ℕ} {T : Type*}

def queryWriterBound (β X E K : ℝ) : ℝ :=
  (1 - β) * X * (E + N * K * X) + β * X * (X + K)

theorem FormationPlan.relation_drift_bound (F : FormationPlan N n T)
    (s : MindState (Fin N) n T Unit) (u q : Fin N → ℝ)
    {X E K : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hx : ∀ i, |mindActivity s i| ≤ X)
    (hr : ∀ i, |mindTrace s i ()| ≤ X)
    (hW : ∀ i j, |mindRelation s i j| ≤ K)
    (he : ∀ i, |u i + F.d * q i| ≤ E) (i j : Fin N) :
    |assembledDrift F.data u q s (.inl (i, j))| ≤
      F.m * queryWriterBound (N := N) F.β X E K := by
  have hz := (sub_pos.mpr F.beta_lt_one).le
  have hp : |∑ l, mindRelation s i l * mindActivity s l| ≤ N * K * X := by
    calc
      _ ≤ ∑ l, |mindRelation s i l * mindActivity s l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, K * X := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        exact mul_le_mul (hW i l) (hx l) (abs_nonneg _) hK
      _ = _ := by simp; ring
  have hd : |u i + F.d * q i - ∑ l, mindRelation s i l * mindActivity s l| ≤
      E + N * K * X := (abs_sub _ _).trans (add_le_add (he i) hp)
  have hc : |mindTrace s j () - mindRelation s i j| ≤ X + K :=
    (abs_sub _ _).trans (add_le_add (hr j) (hW i j))
  simp only [assembledDrift, FormationPlan.data, formationData, Sum.elim_inl]
  rw [abs_mul, abs_of_pos F.gain_positive]
  have hb : |(1 - F.β) * mindTrace s j () *
      (u i + F.d * q i - ∑ l, mindRelation s i l * mindActivity s l) +
      F.β * mindActivity s i * (mindTrace s j () - mindRelation s i j)| ≤
      queryWriterBound (N := N) F.β X E K := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_of_nonneg hz, abs_of_pos F.beta_positive, queryWriterBound]
    exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left (hr j) hz) hd (abs_nonneg _)
        (mul_nonneg hz hX))
      (mul_le_mul (mul_le_mul_of_nonneg_left (hx i) F.beta_positive.le) hc
        (abs_nonneg _) (mul_nonneg F.beta_positive.le hX))
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hb F.gain_positive.le

def rowSumNorm (G : Fin N → Fin N → ℝ) : ℝ := ‖fun i => ∑ j, |G i j|‖

theorem row_sum_le (G : Fin N → Fin N → ℝ) (i : Fin N) :
    ∑ j, |G i j| ≤ rowSumNorm G := by
  exact (le_abs_self _).trans (norm_le_pi_norm (fun i => ∑ j, |G i j|) i)

def queryTarget (σ g : ℝ) (G : Fin N → Fin N → ℝ)
    (e x : Fin N → ℝ) (i : Fin N) : ℝ :=
  normalizedTarget σ g (fun j => max (e j + ∑ k, G j k * x k) 0) i

theorem queryTarget_raw_bound {σ g D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (r r' : Fin N → ℝ) (hr : ∀ i, |r i - r' i| ≤ D) (i : Fin N) :
    |normalizedTarget σ g (fun j => max (r j) 0) i -
      normalizedTarget σ g (fun j => max (r' j) 0) i| ≤ (N + 1) * D / σ := by
  have hh := normalizedTarget_lipschitz (g := g) hσ
    (fun j => max (r j) 0) (fun j => max (r' j) 0)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) i
  have hs : ∑ j, |max (r j) 0 - max (r' j) 0| ≤ N * D := by
    calc
      _ ≤ ∑ _ : Fin N, D := Finset.sum_le_sum fun j _ =>
        (abs_max_sub_max_le_abs _ _ 0).trans (hr j)
      _ = _ := by simp
  have hm := mul_le_mul_of_nonneg_left hs (one_div_nonneg.mpr hσ.le)
  calc
    _ ≤ (1 / σ) * (N * D) := hh.trans hm
    _ ≤ (N + 1) * D / σ := by
      calc
        _ = (N * D) / σ := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) hσ.le

theorem queryTarget_contraction {σ g δ : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (G : Fin N → Fin N → ℝ) (e x y : Fin N → ℝ)
    (hxy : ∀ j, |x j - y j| ≤ δ) (i : Fin N) :
    |queryTarget σ g G e x i - queryTarget σ g G e y i| ≤
      ((N + 1) * rowSumNorm G / σ) * δ := by
  have hr (j : Fin N) : |(e j + ∑ k, G j k * x k) -
      (e j + ∑ k, G j k * y k)| ≤ rowSumNorm G * δ := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k, |G j k * x k - G j k * y k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |G j k| * |x k - y k| := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← mul_sub, abs_mul]
      _ ≤ ∑ k, |G j k| * δ := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hxy k) (abs_nonneg _)
      _ = (∑ k, |G j k|) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ rowSumNorm G * δ := mul_le_mul_of_nonneg_right (row_sum_le G j) hδ
  have hh := queryTarget_raw_bound (g := g) hσ
    (mul_nonneg (norm_nonneg _) hδ) _ _ hr i
  calc
    _ ≤ (N + 1) * (rowSumNorm G * δ) / σ := hh
    _ = _ := by ring

theorem queryTarget_bank_error {σ g X dW : ℝ} (hσ : 0 < σ)
    (hX : 0 ≤ X) (hdW : 0 ≤ dW)
    (W G : Fin N → Fin N → ℝ) (e x : Fin N → ℝ)
    (hW : ∀ i j, |W i j - G i j| ≤ dW) (hx : ∀ i, |x i| ≤ X) (i : Fin N) :
    |queryTarget σ g W e x i - queryTarget σ g G e x i| ≤
      (N + 1) * N * X * dW / σ := by
  have hr (j : Fin N) : |(e j + ∑ k, W j k * x k) -
      (e j + ∑ k, G j k * x k)| ≤ N * X * dW := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k, |W j k * x k - G j k * x k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |W j k - G j k| * |x k| := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← sub_mul, abs_mul]
      _ ≤ ∑ _ : Fin N, dW * X := Finset.sum_le_sum fun k _ =>
        mul_le_mul (hW j k) (hx k) (abs_nonneg _) hdW
      _ = _ := by simp; ring
  have hh := queryTarget_raw_bound (g := g) hσ (by positivity : 0 ≤ (N : ℝ) * X * dW)
    _ _ hr i
  calc
    _ ≤ (N + 1) * (N * X * dW) / σ := hh
    _ = _ := by ring

end
end MindFormal.A881AcquiredRoutes
