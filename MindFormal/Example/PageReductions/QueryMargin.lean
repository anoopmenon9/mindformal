import MindFormal.Example.PageReductions.QueryMap
set_option linter.style.header false

/-! The original TR1 absent-content expansion, including its pool bill. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set
open scoped BigOperators
variable {N : ℕ}

theorem field_zero {σ g : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g)
    (G : Fin N → Fin N → ℝ) (p : Fin N) :
    field σ g G p 0 = fun i ↦ if i = p then max (1/2-g) 0 else 0 := by
  have hr : raw σ G p (0 : Fin N → ℝ) = fun i ↦ if i = p then σ else 0 := by
    ext i
    simp only [raw, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    split_ifs <;> simp [max_eq_left hσ.le]
  ext i
  simp only [field, hr, normalizedTarget, pool]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hi : i = p
  · simp only [hi, ite_true]
    congr 2
    field_simp
    ring
  · simp [hi, max_eq_right (neg_nonpos.mpr hg)]

theorem share_error {σ g M S c k : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 ≤ M)
    (hS : 0 ≤ S) (hSN : S ≤ N * M) (hc : 0 ≤ c) (hcM : c ≤ M)
    (hk : 0 ≤ k) (hkhalf : k ≤ 1 / 2) (hkg : 1 / 2 - g ≤ k) :
    |c*k/(2*σ+k*S)-c/(4*σ)| ≤ M*g/σ+N*M^2/σ^2 := by
  let P := 2*σ+k*S
  have hP : 0 < P := by dsimp [P]; positivity
  have hPσ : σ ≤ P := by dsimp [P]; nlinarith [mul_nonneg hk hS]
  have hP2 : 2*σ ≤ P := by dsimp [P]; nlinarith [mul_nonneg hk hS]
  have htop : c*k/P ≤ c/(4*σ) := by
    rw [div_le_div_iff₀ hP (by positivity)]
    have hck := mul_le_mul_of_nonneg_left hkhalf hc
    have hcp := mul_le_mul_of_nonneg_left hP2 hc
    nlinarith [mul_le_mul_of_nonneg_left hck hσ.le]
  have hfirst : c/(4*σ)-c*k/(2*σ) ≤ M*g/σ := by
    apply (le_div_iff₀ hσ).mpr
    have he : (c/(4*σ)-c*k/(2*σ))*σ = c/4-c*k/2 := by field_simp
    rw [he]
    have hck := mul_le_mul_of_nonneg_left hkg hc
    have hcg := mul_le_mul_of_nonneg_right hcM hg
    nlinarith [mul_nonneg hc hg]
  have ha : c*k/(2*σ) ≤ M/σ := by
    rw [div_le_div_iff₀ (by positivity) hσ]
    have hck := mul_le_mul_of_nonneg_left hkhalf hc
    nlinarith [mul_nonneg hσ.le hc, mul_le_mul_of_nonneg_left hcM hσ.le]
  have hb : (P-2*σ)/P ≤ S/σ := by
    calc
      _ ≤ S/P := div_le_div_of_nonneg_right (by dsimp [P]; nlinarith) hP.le
      _ ≤ S/σ := div_le_div_of_nonneg_left hS hσ hPσ
  have hsecond : c*k/(2*σ)-c*k/P ≤ N*M^2/σ^2 := by
    calc
      _ = (c*k/(2*σ))*((P-2*σ)/P) := by field_simp
      _ ≤ (M/σ)*(S/σ) := mul_le_mul ha hb (div_nonneg (sub_nonneg.mpr hP2) hP.le)
        (div_nonneg hM hσ.le)
      _ ≤ (M/σ)*((N*M)/σ) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hSN hσ.le) (div_nonneg hM hσ.le)
      _ = _ := by ring
  change |c*k/P-c/(4*σ)| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr htop)]
  linarith

theorem second_iterate {σ g M : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g)
    (hM : 0 ≤ M) (G : Fin N → Fin N → ℝ) (p q : Fin N) (hqp : q ≠ p)
    (hG : ∀ i j, 0 ≤ G i j) (hrow : ∀ i, ∑ j, |G i j| ≤ M) :
    |field σ g G p (field σ g G p 0) q-max (G q p/(4*σ)-g) 0| ≤
      M*g/σ+N*M^2/σ^2 := by
  let k := max (1/2-g) 0
  have hk : 0 ≤ k := le_max_right _ _
  have hkhalf : k ≤ 1/2 := max_le (by linarith) (by norm_num)
  have hkg : 1/2-g ≤ k := le_max_left _ _
  have hc (i j : Fin N) : G i j ≤ M := by
    have hs := Finset.single_le_sum (s := Finset.univ) (fun j _ ↦ abs_nonneg (G i j))
      (Finset.mem_univ j)
    rw [abs_of_nonneg (hG i j)] at hs
    exact hs.trans (hrow i)
  have hraw : raw σ G p (field σ g G p 0) =
      fun i ↦ (if i = p then σ else 0)+G i p*k := by
    rw [field_zero hσ hg]
    ext i
    simp only [raw, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact max_eq_left (add_nonneg (by split_ifs <;> positivity) (mul_nonneg (hG i p) hk))
  have hpool : pool σ (raw σ G p (field σ g G p 0)) = 2*σ+k*∑ i, G i p := by
    rw [hraw]
    simp only [pool, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_mul]
    ring
  have hq : field σ g G p (field σ g G p 0) q =
      max (G q p*k/(2*σ+k*∑ i, G i p)-g) 0 := by
    change max (raw σ G p (field σ g G p 0) q /
      pool σ (raw σ G p (field σ g G p 0)) - g) 0 = _
    rw [hpool, hraw]
    simp [hqp]
  rw [hq]
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  rw [sub_sub_sub_cancel_right]
  exact share_error hσ hg hM (Finset.sum_nonneg fun i _ ↦ hG i p)
    (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hc i p))
    (hG q p) (hc q p) hk hkhalf hkg

end
end MindFormal.PageReductions.Query
