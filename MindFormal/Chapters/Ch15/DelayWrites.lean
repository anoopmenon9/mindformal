import MindFormal.Chapters.Ch15.OwnershipAccounting
import MindFormal.Chapters.Ch15.LinearContrast
import MindFormal.Tools.DampedHistory
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The signed rate in (2.1), retaining every kind and horizon separately. -/
def sharedCredit (G : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, ell a b * G.data.η b *
    G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b

/-- The complete III writer factors through one shared, read - oriented
surprise, while retaining every kind and its unequal learning rate. -/
theorem ownership_write_shared (G : PhysicalGlobalData N n T Λ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    ownershipWrite G ell i j H =
      ∫ s in (0 : ℝ)..H, (G.p s i - G.p s j) * sharedCredit G ell s := by
  have hi (a : T) (b : Fin n) : IntervalIntegrable (fun s ↦
      (G.p s i - G.p s j) * (ell a b * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b))
      volume 0 H := by
    have h := ((physicalGlobal_drift_coordinate_integrable G
      (.inr (.inr (.inl (i,b,a)))) (le_refl 0) hH).sub
      (physicalGlobal_drift_coordinate_integrable G
        (.inr (.inr (.inl (j,b,a)))) (le_refl 0) hH)).const_mul (ell a b)
    convert h using 1
    funext s
    simp only [valueDrift_eq]
    dsimp [PhysicalGlobalData.p, PhysicalGlobalData.r]
    ring
  unfold ownershipWrite sharedCredit
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (f := fun a s ↦ ∑ b,
      (G.p s i - G.p s j) * (ell a b * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b))
    (fun a _ ↦ (IntervalIntegrable.sum Finset.univ (fun b _ ↦ hi a b)).congr
      (fun _ _ ↦ by simp only [Finset.sum_apply]))]
  apply Finset.sum_congr rfl
  intro a _
  rw [intervalIntegral.integral_finsetSum (fun b _ ↦ hi a b)]
  apply Finset.sum_congr rfl
  intro b _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp [PhysicalGlobalData.p, PhysicalGlobalData.r]
  ring

/-- The factored writer is integrable on each original complete history. -/
theorem shared_writer_integrable (G : PhysicalGlobalData N n T Λ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable (fun s ↦ (G.p s i - G.p s j) * sharedCredit G ell s) volume 0 H := by
  have hi (a : T) (b : Fin n) := ((physicalGlobal_drift_coordinate_integrable G
    (.inr (.inr (.inl (i,b,a)))) (le_refl 0) hH).sub
    (physicalGlobal_drift_coordinate_integrable G
      (.inr (.inr (.inl (j,b,a)))) (le_refl 0) hH)).const_mul (ell a b)
  convert IntervalIntegrable.sum Finset.univ (fun a _ ↦
    IntervalIntegrable.sum Finset.univ (fun b _ ↦ hi a b)) using 1
  funext s
  simp only [valueDrift_eq, sharedCredit, Finset.mul_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp [PhysicalGlobalData.p, PhysicalGlobalData.r]
  ring

/-- (2.1)--(2.3) on the two original continuations. The full changed exposure,
entering contrast, activity score and correlated innovations all survive. -/
theorem paired_surprise_credit (G F : PhysicalGlobalData N n T Λ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    ownershipScore G ell i j H - ownershipScore F ell i j H =
      ((G.x H i - G.x H j) - (F.x H i - F.x H j)) +
      (enteringContrast G ell i j - enteringContrast F ell i j) +
      (∫ s in (0 : ℝ)..H,
        (F.p s i - F.p s j) * (sharedCredit G ell s - sharedCredit F ell s) +
          sharedCredit G ell s * ((G.p s i - G.p s j) - (F.p s i - F.p s j))) +
      (ownershipNoise G ell i j H - ownershipNoise F ell i j H) := by
  rw [paired_ownership_accounting G F ell i j hH,
    ownership_write_shared G ell i j hH, ownership_write_shared F ell i j hH,
    ← intervalIntegral.integral_sub (shared_writer_integrable G ell i j hH)
      (shared_writer_integrable F ell i j hH)]
  congr 2
  apply intervalIntegral.integral_congr
  intro s _
  dsimp
  ring

/-- (2.3) before integration. Neither changed exposure nor changed surprise is dropped. -/
theorem paired_credit_decomposition (C0 C1 K0 K1 : ℝ) :
    C1 * K1 - C0 * K0 = C0 * (K1 - K0) + K1 * (C1 - C0) := by ring

/-- Credit below the awareness bar is still III's ordinary write. Positive
trace presence and a nonzero response, rather than awareness, give its sign. -/
theorem below_awareness_credit (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin n) (a : T)
    (t bar : ℝ) (below : G.x t i < bar) (presence : 0 < G.p t i) (eta : 0 < G.data.η b)
    (signal : 0 < G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b) :
    G.x t i < bar ∧ 0 < assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i,b,a)))) := by
  refine ⟨below, ?_⟩
  rw [valueDrift_eq]
  change 0 < G.p t i * G.data.η b * _
  exact mul_pos (mul_pos presence eta) signal

/-- Equal presences cancel only the direct writer; the original innovations
are retained in the exact accounting, without an equality - of - noise premise. -/
theorem equal_presence_credit (G : PhysicalGlobalData N n T Λ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (hH : 0 ≤ H)
    (same : ∀ t ∈ Icc (0 : ℝ) H, G.p t i = G.p t j) :
    ownershipWrite G ell i j H = 0 ∧
    ownershipScore G ell i j H = G.x H i - G.x H j + enteringContrast G ell i j +
      ownershipNoise G ell i j H := by
  have hw : ownershipWrite G ell i j H = 0 := by
    unfold ownershipWrite
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    rw [show (∫ t in (0 : ℝ)..H, (G.data.presence (mindTrace (G.state t) i) -
        G.data.presence (mindTrace (G.state t) j)) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b) = 0 from ?_]
    · simp
    calc
      _ = ∫ _ in (0 : ℝ)..H, (0 : ℝ) := ?_
      _ = 0 := by simp
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hH] at ht
    change (G.p t i - G.p t j) * _ * _ = 0
    rw [same t ht, sub_self, zero_mul, zero_mul]
  refine ⟨hw, ?_⟩
  rw [ownership_score_accounting G ell i j hH, hw, add_zero]

/-- D4's complete moving - activity trace solution on the original history. -/
theorem moving_trace_solution (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    {H : ℝ} (hH : 0 ≤ H) (hr : 0 < G.data.rate l) :
    G.r H i l = expConv (G.data.rate l) (G.r 0 i l) (fun t ↦ G.x t i) H := by
  have hc : Continuous (fun t ↦ G.r t i l) := by
    change Continuous (fun t ↦ G.state t (.inr (.inr (.inr (i,l)))))
    exact (continuous_apply _).comp G.state.continuous
  have hx : Continuous (fun t ↦ G.x t i) := by
    change Continuous (fun t ↦ G.state t (.inr (.inl i)))
    exact (continuous_apply _).comp G.state.continuous
  have hi := damped_history hr hH (fun t ↦ G.r t i l) (fun _ ↦ 0) (fun t ↦ G.x t i)
    hc.continuousOn continuousOn_const rfl (hx.intervalIntegrable 0 H) (fun s t hs hst _ ↦ ?_)
  · simpa only [sub_zero, add_zero] using hi
  · have he := physicalGlobal_increment G (.inr (.inr (.inr (i,l)))) rfl hs hst
    rw [show G.driver t.toNNReal (.inr (.inr (.inr (i,l)))) = 0 from
      G.driver_trace t.toNNReal i l, show G.driver s.toNNReal (.inr (.inr (.inr (i,l)))) = 0
        from G.driver_trace s.toNNReal i l] at he
    simpa only [assembledDrift, Sum.elim_inr, PhysicalGlobalData.r, PhysicalGlobalData.x,
      mindTrace, mindActivity,
      sub_zero, add_zero] using he

/-- (2.4) for every entering trace and the complete nonlinear activity input. -/
theorem trace_difference_formula (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (l : Λ)
    {H : ℝ} (hH : 0 ≤ H) (hr : 0 < G.data.rate l) :
    G.r H i l - G.r H j l =
      (G.r 0 i l - G.r 0 j l) * Real.exp (-G.data.rate l * H) +
        G.data.rate l * ∫ s in (0 : ℝ)..H,
          Real.exp (-G.data.rate l * (H - s)) * (G.x s i - G.x s j) := by
  rw [moving_trace_solution G i l hH hr, moving_trace_solution G j l hH hr,
    expConv_eq, expConv_eq]
  have hxi : Continuous (fun s ↦ Real.exp (-G.data.rate l * (H - s)) * G.x s i) := by
    apply Continuous.mul (by fun_prop)
    exact (continuous_apply (.inr (.inl i))).comp G.state.continuous
  have hxj : Continuous (fun s ↦ Real.exp (-G.data.rate l * (H - s)) * G.x s j) := by
    apply Continuous.mul (by fun_prop)
    exact (continuous_apply (.inr (.inl j))).comp G.state.continuous
  rw [show (∫ s in (0 : ℝ)..H,
      Real.exp (-G.data.rate l * (H - s)) * (G.x s i - G.x s j)) =
      (∫ s in (0 : ℝ)..H, Real.exp (-G.data.rate l * (H - s)) * G.x s i) -
      (∫ s in (0 : ℝ)..H, Real.exp (-G.data.rate l * (H - s)) * G.x s j) from by
    have heq : (fun s ↦ Real.exp (-G.data.rate l * (H - s)) * (G.x s i - G.x s j)) =
        (fun s ↦ Real.exp (-G.data.rate l * (H - s)) * G.x s i -
          Real.exp (-G.data.rate l * (H - s)) * G.x s j) := by funext s; ring
    rw [heq]
    exact intervalIntegral.integral_sub (hxi.intervalIntegrable 0 H) (hxj.intervalIntegrable 0 H)]
  ring

/-- The two nonzero entering weighted trace modes in (2.6). -/
def delayContribution (U V fast slow duration delay : ℝ) : ℝ :=
  (U * (1 - Real.exp (-fast * duration)) / fast) * Real.exp (-fast * delay) -
    (V * (1 - Real.exp (-slow * duration)) / slow) * Real.exp (-slow * delay)

def crossoverDelay (A B fast slow : ℝ) : ℝ := Real.log (A / B) / (fast - slow)

/-- The unique finite - duration delay crossover, retaining both decay rates.
The same test also covers ratios at most one, without claiming a positive crossing. -/
theorem delay_crossover {A B fast slow : ℝ} (ha : 0 < A) (hb : 0 < B) (hf : slow < fast)
    (t : ℝ) :
    (0 < A * Real.exp (-fast * t) - B * Real.exp (-slow * t) ↔
      t < crossoverDelay A B fast slow) ∧
    (A * Real.exp (-fast * t) - B * Real.exp (-slow * t) = 0 ↔
      t = crossoverDelay A B fast slow) ∧
    (A * Real.exp (-fast * t) - B * Real.exp (-slow * t) < 0 ↔
      crossoverDelay A B fast slow < t) ∧
    (0 < crossoverDelay A B fast slow ↔ B < A) := by
  have hd : 0 < fast - slow := sub_pos.mpr hf
  have hlog : Real.log (A / B) = Real.log A - Real.log B := Real.log_div ha.ne' hb.ne'
  have haexp : A * Real.exp (-fast * t) = Real.exp (Real.log A - fast * t) := by
    rw [show Real.log A - fast * t = Real.log A + (-fast * t) by ring,
      Real.exp_add, Real.exp_log ha]
  have hbexp : B * Real.exp (-slow * t) = Real.exp (Real.log B - slow * t) := by
    rw [show Real.log B - slow * t = Real.log B + (-slow * t) by ring,
      Real.exp_add, Real.exp_log hb]
  rw [haexp, hbexp]
  unfold crossoverDelay
  rw [hlog]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_pos, Real.exp_lt_exp, lt_div_iff₀ hd]
    constructor <;> intro h <;> nlinarith
  · rw [sub_eq_zero, Real.exp_injective.eq_iff, eq_div_iff hd.ne']
    constructor <;> intro h <;> nlinarith
  · rw [sub_neg, Real.exp_lt_exp, div_lt_iff₀ hd]
    constructor <;> intro h <;> nlinarith
  · rw [div_pos_iff_of_pos_right hd, sub_pos, Real.log_lt_log_iff hb ha]

/-- (2.7)'s complete pointwise paired drift bill. Its integral and all later
writes are charged in (2.8); the exposure response is never omitted. -/
theorem paired_write_error {C0 C1 leading K0 K1 zeta dC dK dDelta boundK : ℝ}
    (hc : |C0 - leading| ≤ dC) (hk : |(K1 - K0) - zeta| ≤ dK)
    (he : |C1 - C0| ≤ dDelta) (hb : |K1| ≤ boundK) :
    |(C1 * K1 - C0 * K0) - zeta * leading| ≤
      |zeta| * dC + dK * (|leading| + dC) + boundK * dDelta := by
  have hC : |C0| ≤ |leading| + dC := by
    have h := abs_sub_le C0 leading 0
    simp only [sub_zero] at h
    linarith
  have hdC : 0 ≤ dC := (abs_nonneg _).trans hc
  have hdK : 0 ≤ dK := (abs_nonneg _).trans hk
  have hdelta : 0 ≤ dDelta := (abs_nonneg _).trans he
  have hparts : (C1 * K1 - C0 * K0) - zeta * leading =
      zeta * (C0 - leading) + ((K1 - K0) - zeta) * C0 + K1 * (C1 - C0) := by ring
  rw [hparts]
  calc
    _ ≤ |zeta * (C0 - leading)| + |((K1 - K0) - zeta) * C0| + |K1 * (C1 - C0)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
        (mul_le_mul hk hC (abs_nonneg _) hdK))
        (mul_le_mul hb he (abs_nonneg _) ((abs_nonneg _).trans hb))

/-- Awareness is not a gate on III: with positive trace presence and learning
rate the original coordinate writer has exactly the shared response's sign. -/
theorem below_awareness_signed_credit (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin n) (a : T) (t bar : ℝ) (below : G.x t i < bar)
    (presence : 0 < G.p t i) (eta : 0 < G.data.η b) :
    G.x t i < bar ∧
    (0 < assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i,b,a)))) ↔
        0 < G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b) ∧
    (assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i,b,a)))) < 0 ↔
        G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b < 0) ∧
    (assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i,b,a)))) = 0 ↔
        G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b = 0) := by
  refine ⟨below, ?_⟩
  simp only [valueDrift_eq]
  change (0 < G.p t i * G.data.η b * _ ↔ _) ∧
    (G.p t i * G.data.η b * _ < 0 ↔ _) ∧ (G.p t i * G.data.η b * _ = 0 ↔ _)
  have hp := mul_pos presence eta
  exact ⟨mul_pos_iff_of_pos_left hp,
    by
      constructor
      · intro h
        by_contra hn
        exact (not_lt_of_ge (mul_nonneg hp.le (le_of_not_gt hn))) h
      · exact mul_neg_of_pos_of_neg hp,
    by simp [mul_eq_zero, hp.ne']⟩

end
end MindFormal.Transactions
