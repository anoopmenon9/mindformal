import MindFormal.Example.A705SupportChoices.FiveMind
import MindFormal.Example.A705SupportChoices.FiveBands
import MindFormal.Run.CountableContinuationRepair.SharpPath

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9: the drift of a five-mind member written out, the target band of a phase, and
the trace barriers (first order with a constant activity bound, second order with the
activity's own exponential mixture). -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory CountableContinuationRepair FiveBands
open scoped NNReal BigOperators

theorem share_le_of {a a' b b' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 0 < b') (hbb : b' ≤ b) :
    a / (a + b) ≤ a' / (a' + b') := by
  have hp : 0 < a + b := add_pos_of_nonneg_of_pos ha (hb.trans_le hbb)
  have hp' : 0 < a' + b' := add_pos_of_nonneg_of_pos (ha.trans haa) hb
  rw [div_le_div_iff₀ hp hp']
  nlinarith [mul_le_mul haa hbb hb.le (ha.trans haa)]

/-- The normalized target of three contents between the rectangle's share bounds. -/
theorem target3_bounds {σ g : ℝ} (hσ : 0 < σ) (J lo hi : Fin 3 → ℝ) (hlo : ∀ i, 0 ≤ lo i)
    (hJ : ∀ i, lo i ≤ J i ∧ J i ≤ hi i) (i : Fin 3) :
    max (lo i / (σ + lo i + (hi 0 + hi 1 + hi 2 - hi i)) - g) 0 ≤ normalizedTarget σ g J i ∧
      normalizedTarget σ g J i ≤ max (hi i / (σ + hi i + (lo 0 + lo 1 + lo 2 - lo i)) - g) 0 := by
  obtain ⟨a0, b0⟩ := hJ 0
  obtain ⟨a1, b1⟩ := hJ 1
  obtain ⟨a2, b2⟩ := hJ 2
  have l0 := hlo 0
  have l1 := hlo 1
  have l2 := hlo 2
  have hR : (lo 0 + lo 1 + lo 2 - lo i) ≤ (J 0 + J 1 + J 2 - J i) ∧
      (J 0 + J 1 + J 2 - J i) ≤ (hi 0 + hi 1 + hi 2 - hi i) ∧ 0 ≤ lo 0 + lo 1 + lo 2 - lo i := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    all_goals refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hJi := hJ i
  have hloi := hlo i
  have hpool : pool σ J = J i + (σ + (J 0 + J 1 + J 2 - J i)) := by
    unfold pool; rw [Fin.sum_univ_three]; ring
  unfold normalizedTarget
  rw [hpool]
  have e1 : σ + lo i + (hi 0 + hi 1 + hi 2 - hi i) = lo i + (σ + (hi 0 + hi 1 + hi 2 - hi i)) := by ring
  have e2 : σ + hi i + (lo 0 + lo 1 + lo 2 - lo i) = hi i + (σ + (lo 0 + lo 1 + lo 2 - lo i)) := by ring
  rw [e1, e2]
  constructor
  · apply max_le_max _ le_rfl
    apply sub_le_sub_right
    exact share_le_of hloi hJi.1 (by linarith [hR.2.2]) (by linarith [hR.2.1])
  · apply max_le_max _ le_rfl
    apply sub_le_sub_right
    exact share_le_of (hloi.trans hJi.1) hJi.2 (by linarith [hR.2.2]) (by linarith [hR.1])

/-- The trace coordinate's drift. -/
theorem five_trace_drift (u q : Fin 3 → ℝ) (s : MindState (Fin 3) 2 Unit Unit) (i : Fin 3) :
    assembledDrift fiveDrift u q s (.inr (.inr (.inr (i, ())))) =
      20 * (mindActivity s i - mindTrace s i ()) := by
  simp only [assembledDrift, Sum.elim_inr]
  rw [five_rate]

/-- III's compared-kind drift, with linear presence, identity response and the scalar
delivery of the primary port: `η₀ r_i (4000 u₂ + Σ_j (20(x_j - r_j) - r_j) v_j)`. -/
theorem five_value_drift (u q : Fin 3 → ℝ) (s : MindState (Fin 3) 2 Unit Unit)
    (hs : ∀ i, 0 ≤ mindTrace s i ()) (i : Fin 3) :
    assembledDrift fiveDrift u q s (.inr (.inr (.inl (i, 0, ())))) =
      (eta0 : ℝ) * mindTrace s i () * (4000 * u 2 + ∑ j, (20 * (mindActivity s j - mindTrace s j ()) -
        mindTrace s j ()) * mindValue s j 0 ()) := by
  have hres : assembledResidual fiveDrift u s () = fun b ↦ fiveDrift.reward u b +
      ∑ j, (20 * (mindActivity s j - mindTrace s j ()) - mindTrace s j ()) * mindValue s j b () := by
    funext b
    unfold assembledResidual
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold assembledPresenceRate
    rw [five_presence, five_tau]
    have hr : (0 : Unit → ℝ) ≤ fun l ↦ mindTrace s j l := fun l ↦ by cases l; exact hs j
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [five_presenceDerivative _ hr, five_rate]
    ring
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
  rw [five_presence, five_eta0, five_response, hres]
  simp only [five_reward0]
  ring

/-- On a state with links within `Wmax`, activities in `[0,1]`, received input the phase's
and binary focus, every target lies in the phase's rational band. -/
theorem five_target_band (P : Phase) (hP : ∀ i, 0 ≤ P.u i) (u q : Fin 3 → ℝ)
    (s : MindState (Fin 3) 2 Unit Unit) (hu : ∀ i, u i = P.u i) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (hW : ∀ i j, |mindRelation s i j| ≤ Wmax) (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 1)
    (i : Fin 3) :
    (P.Tl i : ℝ) ≤ normalizedTarget fiveDrift.activity.σ fiveDrift.activity.g
        (assembledInputs fiveDrift u q s) i ∧
      normalizedTarget fiveDrift.activity.σ fiveDrift.activity.g
        (assembledInputs fiveDrift u q s) i ≤ P.Th i := by
  have hpred (k : Fin 3) : |∑ l, mindRelation s k l * mindActivity s l| ≤ (Phase.Pw : ℝ) := by
    have hPw : ((Phase.Pw : ℚ) : ℝ) = 3 * Wmax := by simp [Phase.Pw]
    rw [hPw]
    calc |∑ l, mindRelation s k l * mindActivity s l| ≤ ∑ l, |mindRelation s k l * mindActivity s l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin 3, (Wmax : ℝ) := by
          apply Finset.sum_le_sum; intro l _
          rw [abs_mul, abs_of_nonneg (hx l).1]
          have := hW k l
          nlinarith [(hx l).2, (hx l).1, abs_nonneg (mindRelation s k l)]
      _ = 3 * Wmax := by simp
  have hJ (k : Fin 3) : ((P.pl k : ℚ) : ℝ) ≤ assembledInputs fiveDrift u q s k ∧
      assembledInputs fiveDrift u q s k ≤ ((P.ph k : ℚ) : ℝ) := by
    have hd := fiveDrive_bounds (u := u k) (q := q k) (by rw [hu]; exact_mod_cast hP k) (hq k)
      (mindValue s k)
    have hp := abs_le.mp (hpred k)
    unfold assembledInputs rawInput
    simp only [five_psi, five_residue, add_zero, five_drive, Phase.pl, Phase.ph, Phase.el, Phase.eh,
      Rat.cast_max, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_zero, Rat.cast_one]
    simp only [hu k] at hd ⊢
    have hεV : ((epV : ℚ) : ℝ) = 1 / 10 ^ 9 := by simp [epV]
    have hεP : ((epP : ℚ) : ℝ) = 1 / 10 ^ 9 := by simp [epP]
    rw [hεV, hεP]
    push_cast
    constructor
    · exact max_le_max (by linarith [hd.1, hp.1]) le_rfl
    · exact max_le_max (by linarith [hd.2, hp.2]) le_rfl
  have hpl0 (k : Fin 3) : (0 : ℝ) ≤ ((P.pl k : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ P.pl k := le_max_right _ _
    exact_mod_cast this
  have h := target3_bounds (σ := fiveDrift.activity.σ) (g := fiveDrift.activity.g)
    (by rw [five_sigma]; norm_num) (assembledInputs fiveDrift u q s)
    (fun k ↦ ((P.pl k : ℚ) : ℝ)) (fun k ↦ ((P.ph k : ℚ) : ℝ)) hpl0 hJ i
  rw [five_sigma, five_g] at h ⊢
  have eT : ((P.Tl i : ℚ) : ℝ) = max (((P.pl i : ℚ) : ℝ) / (1 + P.pl i +
      (P.ph 0 + P.ph 1 + P.ph 2 - P.ph i)) - 1 / 10) 0 := by
    simp only [Phase.Tl, sgQ, gQ]; push_cast; ring_nf
  have eH : ((P.Th i : ℚ) : ℝ) = max (((P.ph i : ℚ) : ℝ) / (1 + P.ph i +
      (P.pl 0 + P.pl 1 + P.pl 2 - P.pl i)) - 1 / 10) 0 := by
    simp only [Phase.Th, sgQ, gQ]; push_cast; ring_nf
  rw [eT, eH]
  exact h

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- D4's trace of one content stays at most `X` while its own activity does. -/
theorem trace_upper_of (G : SharpPath N n T Λ) {a t X : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (i : Fin N) (l : Λ) (hr0 : mindTrace (G.state a) i l ≤ X)
    (hx : ∀ s ∈ Icc a t, mindActivity (G.state s) i ≤ X) :
    mindTrace (G.state t) i l ≤ X := by
  have hw := barrier_upper_le (b := 0) ht (fun s ↦ mindTrace (G.state s) i l - X)
    (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inr (i, l)))))
    (fun _ ↦ 0) (fun _ ↦ 0)
    (((continuous_apply _).comp G.state.continuous).sub continuous_const).continuousOn
    (G.drift_integrable _ ha ht) intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a' ha' _ ↦ by
      have hinc := G.increment (.inr (.inr (.inr (i, l)))) rfl (ha.trans ha'.1) ha'.2
      have hd0 (u : ℝ) : G.driver u.toNNReal (.inr (.inr (.inr (i, l)))) = 0 :=
        G.driver_trace u.toNNReal i l
      rw [hd0, hd0] at hinc
      change mindTrace (G.state t) i l - mindTrace (G.state a') i l = _ at hinc
      simp only [sub_zero, add_zero] at hinc ⊢
      linarith)
    (fun s hs hpos ↦ by
      simp only [assembledDrift, Sum.elim_inr]
      have := hx s hs
      have hr := G.rate_nonneg l
      change 0 < mindTrace (G.state s) i l - X at hpos
      nlinarith)
    (sub_nonpos.mpr hr0)
  simp only [intervalIntegral.integral_zero, mul_zero, add_zero] at hw
  linarith

/-- D4's trace of one content stays at least `X` while its own activity does. -/
theorem trace_lower_of (G : SharpPath N n T Λ) {a t X : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (i : Fin N) (l : Λ) (hr0 : X ≤ mindTrace (G.state a) i l)
    (hx : ∀ s ∈ Icc a t, X ≤ mindActivity (G.state s) i) :
    X ≤ mindTrace (G.state t) i l := by
  have hw := barrier_upper_le (b := 0) ht (fun s ↦ X - mindTrace (G.state s) i l)
    (fun s ↦ -assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inr (i, l)))))
    (fun _ ↦ 0) (fun _ ↦ 0)
    (continuous_const.sub ((continuous_apply _).comp G.state.continuous)).continuousOn
    (G.drift_integrable _ ha ht).neg intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a' ha' _ ↦ by
      have hinc := G.increment (.inr (.inr (.inr (i, l)))) rfl (ha.trans ha'.1) ha'.2
      have hd0 (u : ℝ) : G.driver u.toNNReal (.inr (.inr (.inr (i, l)))) = 0 :=
        G.driver_trace u.toNNReal i l
      rw [hd0, hd0] at hinc
      change mindTrace (G.state t) i l - mindTrace (G.state a') i l = _ at hinc
      simp only [sub_zero, add_zero, intervalIntegral.integral_neg] at hinc ⊢
      linarith)
    (fun s hs hpos ↦ by
      simp only [assembledDrift, Sum.elim_inr]
      have := hx s hs
      have hr := G.rate_nonneg l
      change 0 < X - mindTrace (G.state s) i l at hpos
      change -(G.data.rate l * (mindActivity (G.state s) i - mindTrace (G.state s) i l)) ≤ 0
      nlinarith)
    (sub_nonpos.mpr hr0)
  simp only [intervalIntegral.integral_zero, mul_zero, add_zero] at hw
  linarith

/-- The trace increment: `r(t) - r(s) = ∫ λ(x - r)` (traces carry no innovation). -/
theorem trace_increment (G : SharpPath N n T Λ) (i : Fin N) (l : Λ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    mindTrace (G.state t) i l - mindTrace (G.state s) i l =
      ∫ w in s..t, G.data.rate l * (mindActivity (G.state w) i - mindTrace (G.state w) i l) := by
  have hinc := G.increment (.inr (.inr (.inr (i, l)))) rfl hs hst
  have hd0 (u : ℝ) : G.driver u.toNNReal (.inr (.inr (.inr (i, l)))) = 0 :=
    G.driver_trace u.toNNReal i l
  rw [hd0, hd0, sub_self, add_zero] at hinc
  exact hinc

/-- A trace has its D4 derivative at every positive time. -/
theorem trace_hasDerivAt (G : SharpPath N n T Λ) (i : Fin N) (l : Λ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun w ↦ mindTrace (G.state w) i l)
      (G.data.rate l * (mindActivity (G.state t) i - mindTrace (G.state t) i l)) t := by
  have hc : Continuous fun w ↦ G.data.rate l * (mindActivity (G.state w) i - mindTrace (G.state w) i l) :=
    continuous_const.mul (((continuous_apply _).comp G.state.continuous).sub
      ((continuous_apply _).comp G.state.continuous))
  have hF : HasDerivAt (fun w ↦ ∫ z in (0 : ℝ)..w, G.data.rate l *
      (mindActivity (G.state z) i - mindTrace (G.state z) i l))
      (G.data.rate l * (mindActivity (G.state t) i - mindTrace (G.state t) i l)) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have heq : (fun w ↦ mindTrace (G.state w) i l) =ᶠ[nhds t]
      fun w ↦ mindTrace (G.state 0) i l + ∫ z in (0 : ℝ)..w, G.data.rate l *
        (mindActivity (G.state z) i - mindTrace (G.state z) i l) := by
    filter_upwards [lt_mem_nhds ht] with w hw
    have := trace_increment G i l le_rfl hw.le
    linarith
  exact (hF.const_add _).congr_of_eventuallyEq heq

end
end MindFormal.A705SupportChoices
