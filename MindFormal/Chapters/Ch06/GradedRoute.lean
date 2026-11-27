import MindFormal.Chapters.Ch06.ClauseProofs
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
11.14 (SF1, SF6, ¶1-¶2): a graded route along the continuing-learning reference. Each next member
needs its above-need target for the passage time from its activity at its step's start; an
already reached member is retained exactly while its SF1 convolution stays at or above need; and
under native balanced attention rounds the retention test is the two trough tests: the last
initial-wait activity and the periodic trough.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators

/-- SF1: the held-target curve from y toward T is never below the smaller of y and T. -/
theorem curve_ge_min_target {ν T y τ : ℝ} (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    min y T ≤ referenceActivity ν T y τ := by
  unfold referenceActivity
  have h1 : Real.exp (-ν * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h0 := Real.exp_pos (-ν * τ)
  rcases le_total y T with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- SF1: before τ', the held-target curve is never below the smaller of its start and its value
at τ'. -/
theorem curve_ge_min_end {ν T y τ τ' : ℝ} (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hττ : τ ≤ τ') :
    min y (referenceActivity ν T y τ') ≤ referenceActivity ν T y τ := by
  unfold referenceActivity
  have h1 : Real.exp (-ν * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : Real.exp (-ν * τ') ≤ Real.exp (-ν * τ) := Real.exp_le_exp.mpr (by nlinarith)
  have h0 := Real.exp_pos (-ν * τ')
  rcases le_total y T with h | h
  · rw [min_le_iff]; left; nlinarith
  · rw [min_le_iff]; right; nlinarith

/-- SF1 (the round test): one round, a pulse of length ρ toward T_att followed by the gap of
length P-ρ toward T_off, moves a trough y to the periodic trough plus (y-trough)e^{-νP}, the
periodic trough being T_off+(T_att-T_off)(e^{νρ}-1)/(e^{νP}-1). -/
theorem round_trough_step {ν ρ P Toff Tatt y : ℝ} (hP : 0 < ν * P) :
    referenceActivity ν Toff (referenceActivity ν Tatt y ρ) (P - ρ) =
      (Toff + (Tatt - Toff) * (Real.exp (ν * ρ) - 1) / (Real.exp (ν * P) - 1)) +
        (y - (Toff + (Tatt - Toff) * (Real.exp (ν * ρ) - 1) / (Real.exp (ν * P) - 1))) *
          Real.exp (-ν * P) := by
  unfold referenceActivity
  have hB : 1 < Real.exp (ν * P) := Real.one_lt_exp_iff.mpr hP
  have hB0 : Real.exp (ν * P) - 1 ≠ 0 := by linarith
  have e1 : Real.exp (-ν * (P - ρ)) = Real.exp (ν * ρ) * Real.exp (-ν * P) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-ν * ρ) * Real.exp (ν * ρ) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp (-ν * P) * Real.exp (ν * P) = 1 := by rw [← Real.exp_add]; simp
  rw [e1]
  set A := Real.exp (ν * ρ)
  set B := Real.exp (ν * P)
  set C := Real.exp (-ν * P)
  set a := Real.exp (-ν * ρ)
  have hCB : C = 1 / B := by rw [eq_div_iff (by positivity)]; linarith [e3]
  have haA : a = 1 / A := by rw [eq_div_iff (by positivity)]; linarith [e2]
  have hA0 : A ≠ 0 := (Real.exp_pos _).ne'
  rw [hCB, haA]
  field_simp
  ring

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] {d : MindDriftData (Fin N) n T Λ}
  {H : ℝ≥0}

/-- SF1 (¶1): a time after the first pulse start falls in exactly one round
[q0+kP,q0+(k+1)P). -/
theorem round_index {q0 P s : ℝ} (hP : 0 < P) (hs : q0 ≤ s) :
    ∃ k : ℕ, q0 + k * P ≤ s ∧ s < q0 + (k + 1) * P := by
  refine ⟨⌊(s - q0) / P⌋₊, ?_, ?_⟩
  · have := Nat.floor_le (div_nonneg (sub_nonneg.mpr hs) hP.le)
    have := (le_div_iff₀ hP).mp this
    linarith
  · have := Nat.lt_floor_add_one ((s - q0) / P)
    have := (div_lt_iff₀ hP).mp this
    linarith

/-- 11.14 (SF1, ¶1): the round test with lower envelopes. Along a verified continuing reference,
a member at or above need at the rounds' start p, whose complete target is at least T_off
throughout and at least T_att≥T_off on each of its attention pulses (q0+kP,q0+kP+ρ],
0<ρ≤P, stays at or above need throughout [p,H] when its last initial-wait activity
T_off+(x(p)-T_off)e^{-ν(q0-p)} and the periodic trough T_off+(T_att-T_off)(e^{νρ}-1)/(e^{νP}-1)
are at or above need; and every trough x(q0+kP) is at least the periodic trough plus the
first trough's excess decayed by e^{-νkP}. -/
theorem round_retention (R : LearningReference d H) (i : Fin N)
    {p q0 P ρ Toff Tatt need : ℝ} (hp : 0 ≤ p) (hq0 : p ≤ q0) (hρ : 0 < ρ) (hρP : ρ ≤ P)
    (hTT : Toff ≤ Tatt)
    (off : ∀ s ∈ Ioc p (H : ℝ), Toff ≤ R.target i s)
    (att : ∀ k : ℕ, ∀ s ∈ Ioc (q0 + k * P) (q0 + k * P + ρ), s ≤ H → Tatt ≤ R.target i s)
    (hstart : need ≤ R.path.IccExtend H.coe_nonneg p (.inr (.inl i)))
    (wait : need ≤ referenceActivity d.activity.ν Toff
      (R.path.IccExtend H.coe_nonneg p (.inr (.inl i))) (q0 - p))
    (trough : need ≤ Toff + (Tatt - Toff) * (Real.exp (d.activity.ν * ρ) - 1) /
      (Real.exp (d.activity.ν * P) - 1)) :
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s (.inr (.inl i))
    let tr := Toff + (Tatt - Toff) * (Real.exp (d.activity.ν * ρ) - 1) /
      (Real.exp (d.activity.ν * P) - 1)
    let y0 := referenceActivity d.activity.ν Toff (x p) (q0 - p)
    (∀ k : ℕ, q0 + k * P ≤ H → tr + (y0 - tr) * Real.exp (-d.activity.ν * P) ^ k ≤ x (q0 + k * P)) ∧
    ∀ s ∈ Icc p (H : ℝ), need ≤ x s := by
  intro x tr y0
  set ν := d.activity.ν with hνdef
  have hν : 0 < ν := d.activity.ν_pos
  have hP : 0 < P := lt_of_lt_of_le hρ hρP
  have hνP : 0 < ν * P := mul_pos hν hP
  set r := Real.exp (-ν * P) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  set y := fun k : ℕ ↦ tr + (y0 - tr) * r ^ k with hy
  have htrT : tr ≤ Tatt := by
    have hA : 1 ≤ Real.exp (ν * ρ) := Real.one_le_exp (by positivity)
    have hAB : Real.exp (ν * ρ) ≤ Real.exp (ν * P) := Real.exp_le_exp.mpr (by nlinarith)
    have hB : 1 < Real.exp (ν * P) := Real.one_lt_exp_iff.mpr hνP
    have hw : (Real.exp (ν * ρ) - 1) / (Real.exp (ν * P) - 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have hw0 : 0 ≤ (Real.exp (ν * ρ) - 1) / (Real.exp (ν * P) - 1) :=
      div_nonneg (by linarith) (by linarith)
    change Toff + (Tatt - Toff) * (Real.exp (ν * ρ) - 1) / (Real.exp (ν * P) - 1) ≤ Tatt
    rw [mul_div_assoc]
    nlinarith
  have hyneed : ∀ k, need ≤ y k := by
    intro k
    have hrk : r ^ k ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hrk0 : 0 ≤ r ^ k := pow_nonneg hr0.le k
    change need ≤ tr + (y0 - tr) * r ^ k
    rcases le_total tr y0 with h | h
    · nlinarith
    · nlinarith
  have hystep : ∀ k, referenceActivity ν Toff (referenceActivity ν Tatt (y k) ρ) (P - ρ) =
      y (k + 1) := by
    intro k
    rw [round_trough_step hνP]
    change _ = tr + (y0 - tr) * r ^ (k + 1)
    change tr + (tr + (y0 - tr) * r ^ k - tr) * r = _
    rw [pow_succ]
    ring
  have bound (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H)
      (hc : ∀ s ∈ Ioc a b, c ≤ R.target i s) : referenceActivity ν c (x a) (b - a) ≤ x b :=
    (learningReference_activity_bounds R i ha hab hb).1 hc
  have cycle : ∀ k : ℕ, q0 + k * P ≤ H → y k ≤ x (q0 + k * P) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [Nat.cast_zero, zero_mul, add_zero] at hk ⊢
      have := bound p q0 Toff hp hq0 hk (fun s hs ↦ off s ⟨hs.1, hs.2.trans hk⟩)
      change tr + (y0 - tr) * r ^ 0 ≤ x q0
      simpa using this
    | succ k ih =>
      intro hk
      have ha : q0 + k * P ≤ H := by push_cast at hk; nlinarith
      set a := q0 + k * P with hadef
      have ha0 : 0 ≤ a := hp.trans (hq0.trans (le_add_of_nonneg_right (by positivity)))
      have hkP : a + P ≤ H := by push_cast at hk; linarith
      have hm : a + ρ ≤ H := by linarith
      have hq0a : q0 ≤ a := le_add_of_nonneg_right (by positivity)
      have hxa := ih ha
      have h1 := bound a (a + ρ) Tatt ha0 (by linarith) hm
        (fun s hs ↦ att k s hs (hs.2.trans hm))
      have h2 := bound (a + ρ) (a + P) Toff (by linarith) (by linarith) hkP
        (fun s hs ↦ off s ⟨by linarith [hs.1], hs.2.trans hkP⟩)
      have h1' : referenceActivity ν Tatt (y k) ρ ≤ x (a + ρ) := by
        refine le_trans (referenceActivity_start_mono hxa) ?_
        simpa using h1
      have h2' := le_trans (referenceActivity_start_mono h1') (by simpa using h2)
      rw [hystep k] at h2'
      have heq : q0 + ((k + 1 : ℕ) : ℝ) * P = a + P := by push_cast; ring
      rw [heq]
      convert h2' using 2
  refine ⟨fun k hk ↦ cycle k hk, fun s hs ↦ ?_⟩
  rcases le_or_gt s q0 with hsq | hsq
  · have h := bound p s Toff hp hs.1 hs.2 (fun u hu ↦ off u ⟨hu.1, hu.2.trans hs.2⟩)
    have hmin := curve_ge_min_end (T := Toff) (y := x p) hν.le (sub_nonneg.mpr hs.1)
      (sub_le_sub_right hsq p)
    exact le_trans (le_min hstart wait) (hmin.trans h)
  · obtain ⟨k, hk1, hk2⟩ := round_index hP hsq.le
    set a := q0 + k * P with hadef
    have hq0a : q0 ≤ a := le_add_of_nonneg_right (by positivity)
    have ha0 : 0 ≤ a := hp.trans (hq0.trans hq0a)
    have haH : a ≤ H := hk1.trans hs.2
    have hxa : need ≤ x a := (hyneed k).trans (cycle k haH)
    rcases le_or_gt s (a + ρ) with hsm | hsm
    · have h := bound a s Tatt ha0 hk1 hs.2 (fun u hu ↦ att k u ⟨hu.1, hu.2.trans hsm⟩
        (hu.2.trans hs.2))
      exact le_trans (le_min hxa (trough.trans htrT)) ((curve_ge_min_target hν.le
        (sub_nonneg.mpr hk1)).trans h)
    · have hmH : a + ρ ≤ H := hsm.le.trans hs.2
      have h1 := bound a (a + ρ) Tatt ha0 (by linarith) hmH
        (fun u hu ↦ att k u hu (hu.2.trans hmH))
      simp only [add_sub_cancel_left] at h1
      have hxm : need ≤ x (a + ρ) :=
        le_trans (le_min hxa (trough.trans htrT)) ((curve_ge_min_target hν.le hρ.le).trans h1)
      have h2 := bound (a + ρ) s Toff (by linarith) hsm.le hs.2
        (fun u hu ↦ off u ⟨by linarith [hu.1], hu.2.trans hs.2⟩)
      have hmin := curve_ge_min_end (T := Toff) (y := x (a + ρ)) hν.le
        (sub_nonneg.mpr hsm.le) (show s - (a + ρ) ≤ P - ρ by linarith)
      have hnext : need ≤ referenceActivity ν Toff (x (a + ρ)) (P - ρ) := by
        have h1' : referenceActivity ν Tatt (y k) ρ ≤ x (a + ρ) :=
          le_trans (referenceActivity_start_mono (cycle k haH)) h1
        have := referenceActivity_start_mono (ν := ν) (c := Toff) (t := P - ρ) h1'
        rw [hystep k] at this
        exact (hyneed (k + 1)).trans this
      exact le_trans (le_min hxm hnext) (hmin.trans h2)

/-- 11.14 (SF1, ¶1): the round test with upper envelopes. If the member's complete target is at
most T_off outside its attention pulses (q0+kP,q0+kP+ρ] and at most T_att≥T_off on them,
0<ρ≤P, every trough x(q0+kP) is at most the periodic trough plus the first trough's excess
decayed by e^{-νkP}: a strict periodic-trough deficit, or a first-trough deficit, obstructs
continued holding. -/
theorem round_troughs_upper (R : LearningReference d H) (i : Fin N)
    {p q0 P ρ Toff Tatt : ℝ} (hp : 0 ≤ p) (hq0 : p ≤ q0) (hρ : 0 < ρ) (hρP : ρ ≤ P)
    (offU : ∀ s ∈ Ioc p (H : ℝ), (∀ k : ℕ, s ∉ Ioc (q0 + k * P) (q0 + k * P + ρ)) →
      R.target i s ≤ Toff)
    (attU : ∀ k : ℕ, ∀ s ∈ Ioc (q0 + k * P) (q0 + k * P + ρ), s ≤ H → R.target i s ≤ Tatt) :
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s (.inr (.inl i))
    let tr := Toff + (Tatt - Toff) * (Real.exp (d.activity.ν * ρ) - 1) /
      (Real.exp (d.activity.ν * P) - 1)
    let y0 := referenceActivity d.activity.ν Toff (x p) (q0 - p)
    ∀ k : ℕ, q0 + k * P ≤ H →
      x (q0 + k * P) ≤ tr + (y0 - tr) * Real.exp (-d.activity.ν * P) ^ k := by
  intro x tr y0
  set ν := d.activity.ν with hνdef
  have hν : 0 < ν := d.activity.ν_pos
  have hP : 0 < P := lt_of_lt_of_le hρ hρP
  have hνP : 0 < ν * P := mul_pos hν hP
  set r := Real.exp (-ν * P) with hr
  set y := fun k : ℕ ↦ tr + (y0 - tr) * r ^ k with hy
  have hystep : ∀ k, referenceActivity ν Toff (referenceActivity ν Tatt (y k) ρ) (P - ρ) =
      y (k + 1) := by
    intro k
    rw [round_trough_step hνP]
    change tr + (tr + (y0 - tr) * r ^ k - tr) * r = tr + (y0 - tr) * r ^ (k + 1)
    rw [pow_succ]
    ring
  have bound (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H)
      (hc : ∀ s ∈ Ioc a b, R.target i s ≤ c) : x b ≤ referenceActivity ν c (x a) (b - a) :=
    (learningReference_activity_bounds R i ha hab hb).2 hc
  -- the gap after a pulse and before the next one meets no pulse
  have gap (k : ℕ) (s : ℝ) (hs1 : q0 + k * P + ρ < s) (hs2 : s ≤ q0 + (k + 1) * P) (k' : ℕ) :
      s ∉ Ioc (q0 + k' * P) (q0 + k' * P + ρ) := by
    rintro ⟨h1, h2⟩
    rcases le_or_gt k' k with hk | hk
    · have : (k' : ℝ) * P ≤ k * P := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hP.le
      linarith
    · have : ((k + 1 : ℕ) : ℝ) * P ≤ k' * P :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hP.le
      push_cast at this
      linarith
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] at hk ⊢
    have := bound p q0 Toff hp hq0 hk (fun s hs ↦ offU s ⟨hs.1, hs.2.trans hk⟩ (fun k' hk' ↦ by
      have : q0 ≤ q0 + k' * P := le_add_of_nonneg_right (by positivity)
      linarith [hk'.1, hs.2]))
    change x q0 ≤ tr + (y0 - tr)
    linarith
  | succ k ih =>
    intro hk
    have ha : q0 + k * P ≤ H := by push_cast at hk; nlinarith
    set a := q0 + k * P with hadef
    have hq0a : q0 ≤ a := le_add_of_nonneg_right (by positivity)
    have ha0 : 0 ≤ a := hp.trans (hq0.trans hq0a)
    have hkP : a + P ≤ H := by push_cast at hk; linarith
    have hm : a + ρ ≤ H := by linarith
    have hxa := ih ha
    have h1 := bound a (a + ρ) Tatt ha0 (by linarith) hm (fun s hs ↦ attU k s hs (hs.2.trans hm))
    simp only [add_sub_cancel_left] at h1
    have h1' : x (a + ρ) ≤ referenceActivity ν Tatt (y k) ρ :=
      h1.trans (referenceActivity_start_mono hxa)
    have h2 := bound (a + ρ) (a + P) Toff (by linarith) (by linarith) hkP
      (fun s hs ↦ offU s ⟨by linarith [hs.1], hs.2.trans hkP⟩
        (gap k s hs.1 (by linarith [hs.2])))
    have h2' := h2.trans
      (referenceActivity_start_mono (ν := ν) (c := Toff) (t := a + P - (a + ρ)) h1')
    rw [show a + P - (a + ρ) = P - ρ by ring, hystep k] at h2'
    have heq : q0 + ((k + 1 : ℕ) : ℝ) * P = a + P := by push_cast; ring
    rw [heq]
    exact h2'

/-- 11.14 (SF1, SF6, graded route): along a verified continuing reference, a next member whose
complete target is at least T>need over its step (t0,t1] reaches need by t1 when the step lasts
at least SF6's passage time from its activity at t0, and with the target held at T over the step
it reaches need by t1 exactly then (the necessary duration); and an already reached member is
retained over [t0,t1] exactly when its SF1 convolution from t0 stays at or above need there. -/
theorem graded_step (R : LearningReference d H) (i : Fin N) {t0 t1 Tst need : ℝ}
    (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ H) :
    let ν := d.activity.ν
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s (.inr (.inl i))
    ((∀ s ∈ Ioc t0 t1, Tst ≤ R.target i s) → x t0 < need → need < Tst →
      passageTime ν Tst (x t0) need ≤ t1 - t0 → need ≤ x t1) ∧
    ((∀ s ∈ Ioc t0 t1, R.target i s = Tst) → x t0 < need → need < Tst →
      (need ≤ x t1 ↔ passageTime ν Tst (x t0) need ≤ t1 - t0)) ∧
    ((∀ s ∈ Icc t0 t1, need ≤ x s) ↔ ∀ s ∈ Icc t0 t1,
      need ≤ Real.exp (-ν * (s - t0)) * x t0 +
        ν * ∫ u in t0..s, Real.exp (-ν * (s - u)) * R.target i u) := by
  intro ν x
  have hν : 0 < ν := d.activity.ν_pos
  refine ⟨fun hT hs hn hp ↦ ?_, fun hT hs hn ↦ ?_, ?_⟩
  · have hb := (learningReference_activity_bounds R i h0 h01 h1).1 hT
    exact ((qualification_iff hν hs hn).mpr hp).trans hb
  · have hx := learningReference_activity_const R i h0 h01 h1 hT
    change need ≤ R.path.IccExtend H.coe_nonneg t1 (.inr (.inl i)) ↔ _
    rw [hx]
    exact qualification_iff hν hs hn
  · constructor
    · intro h s hs
      rw [← learningReference_activity_shift R i h0 hs.1 (hs.2.trans h1)]
      exact h s hs
    · intro h s hs
      have := h s hs
      rw [← learningReference_activity_shift R i h0 hs.1 (hs.2.trans h1)] at this
      exact this

end
end MindFormal
