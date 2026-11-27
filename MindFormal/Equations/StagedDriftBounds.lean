import MindFormal.Equations.AssembledDrift
set_option linter.style.header false

/-!
02.12: explicit second-stage drift bounds for constant additive amplitudes.
They use bounds on primitive evaluated coefficients on the activity/trace/input
region, exactly as the paper's second stage does. They are coefficient estimates,
not an assumption or construction of a path remaining in that region.
-/

namespace MindFormal
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Λ]

omit [Fintype C] [Fintype T] in
/-- 02.12, constant-amplitude second-stage coefficient estimate. With
finite traces, bounds X,R and nonnegative D,L on activity magnitude, trace magnitude,
each presence derivative component and each trace rate, the actual D4 presence
rate has magnitude at most card(Lambda)*D*L*(X+R). Every trace component is
retained; no presence-rate conclusion is assumed. -/
theorem assembledPresenceRate_bound (d : MindDriftData C n T Λ)
    (s : MindState C n T Λ) (i : C) {X R D L : ℝ}
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hx : |mindActivity s i| ≤ X) (hr : ∀ l, |mindTrace s i l| ≤ R)
    (hd : ∀ l, |d.presenceDerivative (mindTrace s i) l| ≤ D)
    (hl : ∀ l, |d.rate l| ≤ L) :
    |assembledPresenceRate d s i| ≤ Fintype.card Λ * D * L * (X + R) := by
  calc
    _ ≤ ∑ l, |d.presenceDerivative (mindTrace s i) l *
        d.rate l * (mindActivity s i - mindTrace s i l)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Λ, D * L * (X + R) := Finset.sum_le_sum fun l _ ↦ by
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (hd l) (hl l) (abs_nonneg _) hD)
        ((abs_sub _ _).trans (add_le_add hx (hr l))) (abs_nonneg _) (mul_nonneg hD hL)
    _ = _ := by simp; ring

/-- 02.12, constant-amplitude second-stage coefficient estimate. For
finite indices and beta in [0,1], take nonnegative bounds X,P,D for activity,
presence and the drive's linear-growth factor, and a real gain bound M. With
|drive_i|<=D*(1+norm(s)), every complete II component is bounded by
M*(P*(D+card(C)*X)+X*(P+1))*(1+norm(s)). Both the prediction and binding
writers and all prediction columns remain; the learned state is unbounded. -/
theorem assembledRelation_growth (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) {X P D M : ℝ}
    (hX : 0 ≤ X) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (hb0 : 0 ≤ d.β) (hb1 : d.β ≤ 1)
    (hx : ∀ l, |mindActivity s l| ≤ X)
    (hp : |d.presence (mindTrace s j)| ≤ P)
    (hd : |d.drive (u i) (q i) (mindValue s i)| ≤ D * (1 + ‖s‖))
    (hm : |d.gain (fun a b ↦ |assembledResidual d u s a b|)| ≤ M) :
    |assembledDrift d u q s (.inl (i, j))| ≤
      M * (P * (D + Fintype.card C * X) + X * (P + 1)) * (1 + ‖s‖) := by
  have hn := norm_nonneg s
  have hw : |mindRelation s i j| ≤ ‖s‖ := norm_le_pi_norm s (.inl (i, j))
  have hpred := assembledPrediction_bound s hx i
  have he : |d.drive (u i) (q i) (mindValue s i) -
      ∑ l, mindRelation s i l * mindActivity s l| ≤
        (D + Fintype.card C * X) * (1 + ‖s‖) := by
    apply (abs_sub _ _).trans
    apply (add_le_add hd hpred).trans
    have hc : 0 ≤ (Fintype.card C : ℝ) * X := by positivity
    nlinarith
  have hdiff : |d.presence (mindTrace s j) - mindRelation s i j| ≤
      (P + 1) * (1 + ‖s‖) := by
    apply ((abs_sub _ _).trans (add_le_add hp hw)).trans
    nlinarith [mul_nonneg hP hn]
  have hfirst : |(1 - d.β) * d.presence (mindTrace s j) *
      (d.drive (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l * mindActivity s l)| ≤
      P * (D + Fintype.card C * X) * (1 + ‖s‖) := by
    simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hb1)]
    have hc : (1 - d.β) * |d.presence (mindTrace s j)| ≤ P := by
      calc
        _ ≤ 1 * P := mul_le_mul (by linarith) hp (abs_nonneg _) (by norm_num)
        _ = P := one_mul _
    exact (mul_le_mul hc he (abs_nonneg _) hP).trans_eq (by ring)
  have hsecond : |d.β * mindActivity s i *
      (d.presence (mindTrace s j) - mindRelation s i j)| ≤
      X * (P + 1) * (1 + ‖s‖) := by
    simp only [abs_mul, abs_of_nonneg hb0]
    have hc : d.β * |mindActivity s i| ≤ X := by
      simpa only [one_mul] using mul_le_mul hb1 (hx i) (abs_nonneg _) (by norm_num)
    exact (mul_le_mul hc hdiff (abs_nonneg _) hX).trans_eq (by ring)
  change |(_ + _) * d.gain _| ≤ _
  rw [abs_mul]
  apply (mul_le_mul ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) hm
    (abs_nonneg _) (by positivity)).trans_eq
  ring

/-- 02.12, constant-amplitude second-stage coefficient estimate. For
finite indices, nonnegative A,P,Q,U,E,K bound delivery, presence, presence rate,
reciprocal horizons, learning rates and the response's C1 linear-growth factor.
The full III component is bounded by
P*E*K*(1+A+card(C)*(Q+P*U))*(1+norm(s)). The residual is computed from every
contributor; no value-drift growth conclusion is assumed. -/
theorem assembledValue_growth (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (a : T) (b : Fin n)
    {A P Q U E K : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hU : 0 ≤ U) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hrew : ∀ b, |d.reward u b| ≤ A)
    (hp : ∀ j, |d.presence (mindTrace s j)| ≤ P)
    (hc : ∀ j, |assembledPresenceRate d s j| ≤ Q)
    (hu : |(d.τ a)⁻¹| ≤ U) (heta : |d.η b| ≤ E)
    (hk : ∀ z, |d.response z b| ≤ K * (1 + ‖z‖)) :
    |assembledDrift d u q s (.inr (.inr (.inl (i, b, a))))| ≤
      P * E * K * (1 + A + Fintype.card C * (Q + P * U)) * (1 + ‖s‖) := by
  have hn := norm_nonneg s
  have hdelta : ‖assembledResidual d u s a‖ ≤
      A + Fintype.card C * (Q + P * U) * ‖s‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    exact fun c ↦ assembledResidual_bound d u s a c hP hQ hU (hrew c) hp hc hu
  have hr := (hk (assembledResidual d u s a)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdelta) hK)
  change |d.presence (mindTrace s i) * d.η b * d.response _ b| ≤ _
  simp only [abs_mul]
  apply (mul_le_mul (mul_le_mul (hp i) heta (abs_nonneg _) hP) hr
    (abs_nonneg _) (mul_nonneg hP hE)).trans
  have hrest : 1 + A + Fintype.card C * (Q + P * U) * ‖s‖ ≤
      (1 + A + Fintype.card C * (Q + P * U)) * (1 + ‖s‖) := by
    have hh : 0 ≤ (Fintype.card C : ℝ) * (Q + P * U) := by positivity
    nlinarith [mul_nonneg hA hn]
  have hz := mul_le_mul_of_nonneg_left hrest (by positivity : 0 ≤ P * E * K)
  convert hz using 1 <;> ring

end
end MindFormal
