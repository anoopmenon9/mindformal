import MindFormal.Example.PageReductions.QueryMargin
set_option linter.style.header false

/-! Full relation and target bounds in the old query, with both writers. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set
open scoped BigOperators
variable {N : ℕ}

def loss (P : Flat.Parameters N) (X : ℝ) : ℝ := (1-P.β)*N*X^2+P.β*X

def force (P : Flat.Parameters N) (U X K : ℝ) : ℝ :=
  X*((1-P.β)*U+P.β*X)+loss P X*K

/-- The source's F_Q and F_C, without an extraneous attention increment. -/
theorem quiet_drift (P : Flat.Parameters N) (hsat : P.saturated = false)
    (z : MindState (Fin N) 1 Unit Unit) (u : Fin N → ℝ) {U X K : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hr : ∀ i, mindTrace z i () ≤ X) (hW : ∀ i j, |mindRelation z i j| ≤ K)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ U) (i j : Fin N) :
    |assembledDrift (canonicalPresenceData (Flat.mind P).drift) u 0 z (.inl (i,j))| ≤
      P.gain*force P U X K := by
  have hβ := P.β_pos.le
  have hε : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hX : 0 ≤ X := (hz.1 i).trans (hx i)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hW i j)
  have hpred := Flat.prediction_bound z (fun k ↦ by
    rw [abs_of_nonneg (hz.1 k)]; exact hx k) i (hW i)
  have hp : |(1-P.β)*mindTrace z j ()*
      (u i-∑ l, mindRelation z i l*mindActivity z l)| ≤ (1-P.β)*X*(U+N*K*X) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg (hz.2 j ())]
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hr j) hε)
      ((abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (hu i).1]; exact (hu i).2)
        hpred)) (abs_nonneg _) (mul_nonneg hε hX)
  have hb : |P.β*mindActivity z i*(mindTrace z j ()-mindRelation z i j)| ≤
      P.β*X*(X+K) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg (hz.1 i)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hx i) hβ)
      ((abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (hz.2 j ())]; exact hr j)
        (hW i j))) (abs_nonneg _) (mul_nonneg hβ hX)
  change |((1-P.β)*(Flat.mind P).drift.presence (mindTrace z j)*
    (u i+P.focus*0-∑ l, mindRelation z i l*mindActivity z l)+
    P.β*mindActivity z i*((Flat.mind P).drift.presence (mindTrace z j)-
      mindRelation z i j))*P.gain| ≤ _
  simp only [Flat.mind, hsat, mul_zero, add_zero]
  rw [abs_mul, abs_of_pos P.gain_pos]
  apply (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hp hb))
    P.gain_pos.le).trans_eq
  unfold force loss
  ring

/-- Relation approximation enters the original full pool through all N² entries. -/
theorem coefficient_error (P : Flat.Parameters N) (hres : P.residue = 0)
    (z : MindState (Fin N) 1 Unit Unit) (G : Fin N → Fin N → ℝ) (p : Fin N)
    {X D : ℝ} (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hW : ∀ i j, |mindRelation z i j - G i j| ≤ D) (i : Fin N) :
    |normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData (Flat.mind P).drift)
        (fun j ↦ if j = p then P.activity.σ else 0) 0 z) i-
      field P.activity.σ P.activity.g G p (mindActivity z) i| ≤
        (N+1)*N*X*D/P.activity.σ := by
  let A := assembledInputs (canonicalPresenceData (Flat.mind P).drift)
    (fun j ↦ if j = p then P.activity.σ else 0) 0 z
  let B := raw P.activity.σ G p (mindActivity z)
  have hX : 0 ≤ X := (hz.1 i).trans (hx i)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hW i i)
  have hp (j : Fin N) : |A j-B j| ≤ N*X*D := by
    apply (abs_max_sub_max_le_abs _ _ 0).trans
    change |(if j = p then P.activity.σ else 0)+P.focus*0+
      P.residue*mindTrace z j ()+(∑ k, mindRelation z j k*mindActivity z k)-
      ((if j = p then P.activity.σ else 0)+∑ k, G j k*mindActivity z k)| ≤ _
    simp only [hres, mul_zero, zero_mul, add_zero, add_sub_add_left_eq_sub]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k, |mindRelation z j k*mindActivity z k-G j k*mindActivity z k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, D*X := Finset.sum_le_sum fun k _ ↦ by
        rw [← sub_mul, abs_mul, abs_of_nonneg (hz.1 k)]
        exact mul_le_mul (hW j k) (hx k) (hz.1 k) hD
      _ = _ := by simp; ring
  have he := normalizedTarget_lipschitz (g := P.activity.g) P.activity.σ_pos A B
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) i
  have hs : (∑ j, |A j-B j|) ≤ N*(N*X*D) := by
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hp j)
  have hσ := P.activity.σ_pos
  apply he.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  calc
    _ = (N/P.activity.σ)*(N*X*D) := by ring
    _ ≤ ((N+1)/P.activity.σ)*(N*X*D) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hσ.le) (by positivity)
    _ = _ := by ring

/-- The original absent-content eta, now attached to the constructed fixed point. -/
theorem fixed_point_margin {σ g M : ℝ} (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1)
    (hM : 0 ≤ M) (G : Fin N → Fin N → ℝ) (p : Fin N)
    (hG : ∀ i j, 0 ≤ G i j) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) :
    ∃ x : Fin N → ℝ, field σ g G p x = x ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1-g) ∧
      (∀ y, field σ g G p y = y → y = x) ∧
      ∀ q, q ≠ p → |x q-max (G q p/(4*σ)-g) 0| ≤
        (rate N σ M)^2/(1-rate N σ M)+M*g/σ+N*M^2/σ^2 := by
  obtain ⟨x, hx, hxb, hu, he⟩ := fixed_point hσ hg hg1 hM G p hrow hL
  refine ⟨x,hx,hxb,hu,fun q hq ↦ ?_⟩
  have hi : |x q-field σ g G p (field σ g G p 0) q| ≤
      (rate N σ M)^2/(1-rate N σ M) := by
    have hn := norm_le_pi_norm (x-field σ g G p (field σ g G p 0)) q
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hn
    exact hn.trans he
  have hs := second_iterate hσ hg.le hM G p q hq hG hrow
  exact (abs_sub_le _ (field σ g G p (field σ g G p 0) q) _).trans (by linarith)

end
end MindFormal.PageReductions.Query
