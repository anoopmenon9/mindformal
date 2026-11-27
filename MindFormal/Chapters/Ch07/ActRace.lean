import MindFormal.Chapters.Ch07.CouplingReads
import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Chapters.Ch08.MediumRace
import MindFormal.Chapters.Ch08.ValueTransfer
import MindFormal.Chapters.Ch08.ValueWriter
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
12.30's act-curve tools: the share and activity differences between two complete references
(RC10.3), a continuous state's value at an eligible instant (paragraph 4's obstruction), the
first qualification of a monotone score and its uniform threshold cohort (RC10.5)–(RC10.6), the
held-query crossing cases (RC10.12), the target floor of a link-supplied act (paragraph 7), the
point balance's residual, its closest correcting row and the row coefficient's partials (RC10.18),
the first-time window (RC10.21), the threshold-cohort band (RC10.22) and the residual allowance
(paragraph 10). Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology

/-- 12.30 (RC10.3): the pre-rectification share difference between two complete states, S/(S+G), has
numerator G₁ΔS−S₁ΔG over (S₁+G₁)(S₂+G₂). -/
theorem pool_share_difference {S1 S2 G1 G2 : ℝ} (h1 : S1 + G1 ≠ 0) (h2 : S2 + G2 ≠ 0) :
    S2 / (S2 + G2) - S1 / (S1 + G1) =
      (G1 * (S2 - S1) - S1 * (G2 - G1)) / ((S1 + G1) * (S2 + G2)) := by
  field_simp
  ring

/-- 12.30 (RC10.3): two activity paths solving I against their own targets differ at d by
e^{−νd}Δx(0)+ν∫_0^de^{−ν(d−w)}Δ𝒯(w)dw. -/
theorem activity_difference {ν d : ℝ} (hd : 0 ≤ d) (x1 x2 T1 T2 : ℝ → ℝ)
    (hT1 : IntervalIntegrable T1 volume 0 d) (hT2 : IntervalIntegrable T2 volume 0 d)
    (hx1 : ContinuousOn x1 (Icc 0 d)) (hx2 : ContinuousOn x2 (Icc 0 d))
    (he1 : ∀ s ∈ Icc 0 d, x1 s = x1 0 + ∫ w in (0:ℝ)..s, ν * (T1 w - x1 w))
    (he2 : ∀ s ∈ Icc 0 d, x2 s = x2 0 + ∫ w in (0:ℝ)..s, ν * (T2 w - x2 w)) :
    x2 d - x1 d = Real.exp (-ν * d) * (x2 0 - x1 0) +
      ν * ∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) * (T2 w - T1 w) := by
  rw [trace_retention hd T1 x1 hT1 hx1 he1, trace_retention hd T2 x2 hT2 hx2 he2]
  have i1 : IntervalIntegrable (fun w ↦ Real.exp (-ν * (d - w)) * T1 w) volume 0 d :=
    hT1.continuousOn_mul (by fun_prop)
  have i2 : IntervalIntegrable (fun w ↦ Real.exp (-ν * (d - w)) * T2 w) volume 0 d :=
    hT2.continuousOn_mul (by fun_prop)
  have : (∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) * (T2 w - T1 w)) =
      (∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) * T2 w) -
        ∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) * T1 w := by
    rw [← intervalIntegral.integral_sub i2 i1]
    exact intervalIntegral.integral_congr fun w _ ↦ by ring
  rw [this]
  ring

/-- 12.30 paragraph 4: two continuous paths that agree before t > 0 agree at t: a pulse or reminder
starting at t changes the drift, not the state, hence not any read of it at t. -/
theorem agree_at_instant {E : Type*} [TopologicalSpace E] [T2Space E] {t : ℝ} (ht : 0 < t)
    (f g : ℝ → E) (hf : Continuous f) (hg : Continuous g) (h : ∀ s ∈ Ico 0 t, f s = g s) :
    f t = g t := by
  have hcl : t ∈ closure (Ico 0 t) := by
    rw [closure_Ico ht.ne]; exact ⟨ht.le, le_rfl⟩
  have hEq : EqOn f g (Ico 0 t) := fun s hs ↦ h s hs
  exact hEq.closure hf hg hcl

/-- 12.30 (RC10.5): a score nondecreasing on [d,H] qualifies somewhere in [d,H] exactly when it
qualifies at H. -/
theorem monotone_first_qualification {d H ω : ℝ} (hdH : d ≤ H) (O : ℝ → ℝ)
    (hO : MonotoneOn O (Icc d H)) :
    (∃ t ∈ Icc d H, ω ≤ O t) ↔ ω ≤ O H :=
  ⟨fun ⟨_, ht, h⟩ ↦ h.trans (hO ht ⟨hdH, le_rfl⟩ ht.2), fun h ↦ ⟨H, ⟨hdH, le_rfl⟩, h⟩⟩

/-- 12.30 (RC10.6): thresholds uniform on [ω_lo,ω_hi] are at most c with probability
[(c−ω_lo)/(ω_hi−ω_lo)]_{[0,1]}. -/
theorem uniform_cohort {lo hi c : ℝ} (h : lo < hi) :
    volume.real (Icc lo hi ∩ Iic c) / (hi - lo) = max 0 (min 1 ((c - lo) / (hi - lo))) := by
  have hpos : 0 < hi - lo := by linarith
  have hset : Icc lo hi ∩ Iic c = Icc lo (min hi c) := by
    ext y; simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]; tauto
  rw [hset, Real.volume_real_Icc]
  rcases le_total c lo with h1 | h1
  · have : min hi c - lo ≤ 0 := by have := min_le_right hi c; linarith
    rw [max_eq_right this, zero_div]
    have : (c - lo) / (hi - lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    rw [max_eq_left (le_trans (min_le_right _ _) this)]
  rcases le_total c hi with h2 | h2
  · rw [min_eq_right h2, max_eq_left (by linarith)]
    have h3 : (c - lo) / (hi - lo) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    rw [min_eq_right h3, max_eq_right (div_nonneg (by linarith) hpos.le)]
  · rw [min_eq_left h2, max_eq_left (by linarith), div_self hpos.ne']
    have h3 : 1 ≤ (c - lo) / (hi - lo) := (one_le_div hpos).mpr (by linarith)
    rw [min_eq_left h3, max_eq_right zero_le_one]

/-- 12.30 (RC10.12): the held-query activity x(t)=𝒯+(x⁰−𝒯)e^{−νt} from x⁰ ≤ 𝒯 is nondecreasing; if
x(d_a)<χ<𝒯 it first reaches χ at L=ν^{−1}log[(𝒯−x⁰)/(𝒯−χ)]>d_a; if χ ≥ 𝒯 and x(d_a)<χ it never does.
-/
theorem latency_cases {ν Tg x0 χ da : ℝ} (hν : 0 < ν) (hx : x0 ≤ Tg) (hda : 0 ≤ da) :
    let x := fun t ↦ Tg + (x0 - Tg) * Real.exp (-ν * t)
    Monotone x ∧
    (x da < χ → χ < Tg →
      x ((1 / ν) * Real.log ((Tg - x0) / (Tg - χ))) = χ ∧
      da < (1 / ν) * Real.log ((Tg - x0) / (Tg - χ)) ∧
      ∀ t, t < (1 / ν) * Real.log ((Tg - x0) / (Tg - χ)) → x t < χ) ∧
    (Tg ≤ χ → x da < χ → ∀ t, x t < χ) := by
  intro x
  have hmono : Monotone x := fun a b hab ↦ by
    have : Real.exp (-ν * b) ≤ Real.exp (-ν * a) := Real.exp_le_exp.mpr (by nlinarith)
    simp only [x]; nlinarith
  refine ⟨hmono, fun hd hχ ↦ ?_, fun hT hd t ↦ ?_⟩
  · have hx0 : x0 < χ := by
      have := hmono (show (0:ℝ) ≤ da from hda); simp only [x, mul_zero, Real.exp_zero] at this
      linarith
    set L := (1 / ν) * Real.log ((Tg - x0) / (Tg - χ))
    have hpos : 0 < (Tg - x0) / (Tg - χ) := div_pos (by linarith) (by linarith)
    have hxL : x L = χ := by
      simp only [x, L]
      rw [show -ν * (1 / ν * Real.log ((Tg - x0) / (Tg - χ))) =
        -Real.log ((Tg - x0) / (Tg - χ)) by field_simp, Real.exp_neg, Real.exp_log hpos]
      have : Tg - χ ≠ 0 := by linarith
      have : Tg - x0 ≠ 0 := by linarith
      field_simp
      ring
    have hstrict : StrictMono x := fun a b hab ↦ by
      have : Real.exp (-ν * b) < Real.exp (-ν * a) := Real.exp_lt_exp.mpr (by nlinarith)
      have hc : x0 - Tg < 0 := by linarith
      simp only [x]; nlinarith
    refine ⟨hxL, ?_, fun t ht ↦ hxL ▸ hstrict ht⟩
    by_contra hc; push Not at hc
    have := hmono hc
    rw [hxL] at this; linarith
  · rcases eq_or_lt_of_le hx with h | h
    · simp only [x, h, sub_self, zero_mul, add_zero] at hd ⊢; exact hd
    · have : 0 < Real.exp (-ν * t) := Real.exp_pos _
      have : (x0 - Tg) * Real.exp (-ν * t) < 0 := mul_neg_of_neg_of_pos (by linarith) this
      simp only [x]; linarith

/-- 12.30 paragraph 7: for 0<h<1−g and a positive other load G, the rectified share target
[ψ/(ψ+G)−g]_+ is at least h exactly when ψ ≥ (g+h)G/(1−g−h). -/
theorem target_floor_iff {ψ G g h : ℝ} (hψ : 0 ≤ ψ) (hG : 0 < G) (hh : 0 < h)
    (hgh : 0 < 1 - g - h) :
    h ≤ max (ψ / (ψ + G) - g) 0 ↔ (g + h) / (1 - g - h) * G ≤ ψ := by
  have hP : 0 < ψ + G := by linarith
  rw [le_max_iff, or_iff_left (by linarith), le_sub_iff_add_le, le_div_iff₀ hP,
    div_mul_eq_mul_div, div_le_iff₀ hgh]
  constructor <;> intro h1 <;> nlinarith

/-- 12.30 (RC10.18): at the active point balance the retained prediction error is
e−𝒮K=βx(e−𝒮)/[(1−β)𝒮+βx], K=[(1−β)e+βx]/[(1−β)𝒮+βx]; it vanishes exactly when e=𝒮; and the
coefficient K has partials (1−β)/D in e, −(1−β)[(1−β)e+βx]/D² in 𝒮, x(𝒮−e)/D² in β and
β(1−β)(𝒮−e)/D² in x, D=(1−β)𝒮+βx. -/
theorem row_root_residual {β x S e : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) (hS : 0 ≤ S) :
    let D := (1 - β) * S + β * x
    e - S * (((1 - β) * e + β * x) / D) = β * x * (e - S) / D ∧
    (e - S * (((1 - β) * e + β * x) / D) = 0 ↔ e = S) ∧
    HasDerivAt (fun e ↦ ((1 - β) * e + β * x) / D) ((1 - β) / D) e ∧
    HasDerivAt (fun S ↦ ((1 - β) * e + β * x) / ((1 - β) * S + β * x))
      (-((1 - β) * ((1 - β) * e + β * x)) / D ^ 2) S ∧
    HasDerivAt (fun β ↦ ((1 - β) * e + β * x) / ((1 - β) * S + β * x)) (x * (S - e) / D ^ 2) β ∧
    HasDerivAt (fun x ↦ ((1 - β) * e + β * x) / ((1 - β) * S + β * x))
      (β * (1 - β) * (S - e) / D ^ 2) x := by
  intro D
  have hD : 0 < D := by
    have : 0 ≤ (1 - β) * S := mul_nonneg (by linarith) hS
    have : 0 < β * x := mul_pos hβ0 hx
    simp only [D]; linarith
  have h1 : e - S * (((1 - β) * e + β * x) / D) = β * x * (e - S) / D := by
    field_simp; simp only [D]; ring
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, div_eq_zero_iff, or_iff_left hD.ne', mul_eq_zero, or_iff_right (by positivity),
      sub_eq_zero]
  · have := ((((hasDerivAt_id e).const_mul (1 - β)).add_const (β * x)).div_const D)
    exact this.congr_deriv (by ring)
  · have hq := (hasDerivAt_const S ((1 - β) * e + β * x)).div
      (((hasDerivAt_id S).const_mul (1 - β)).add_const (β * x)) hD.ne'
    exact hq.congr_deriv (by simp only [id, D]; ring)
  · have hn : HasDerivAt (fun β ↦ (1 - β) * e + β * x) (x - e) β := by
      have := ((hasDerivAt_id β).const_sub 1).mul_const e |>.add ((hasDerivAt_id β).mul_const x)
      exact this.congr_deriv (by ring)
    have hd : HasDerivAt (fun β ↦ (1 - β) * S + β * x) (x - S) β := by
      have := ((hasDerivAt_id β).const_sub 1).mul_const S |>.add ((hasDerivAt_id β).mul_const x)
      exact this.congr_deriv (by ring)
    exact (hn.div hd hD.ne').congr_deriv (by simp only [D]; ring)
  · have hn : HasDerivAt (fun x ↦ (1 - β) * e + β * x) β x := by
      simpa using ((hasDerivAt_id x).const_mul β).const_add ((1 - β) * e)
    have hd : HasDerivAt (fun x ↦ (1 - β) * S + β * x) β x := by
      simpa using ((hasDerivAt_id x).const_mul β).const_add ((1 - β) * S)
    exact (hn.div hd hD.ne').congr_deriv (by simp only [D]; ring)

/-- 12.30 (RC10.18): with prediction error E=e−W*·x of a row W* and x ≠ 0, the row W*+Ex/‖x‖²
predicts e exactly, removing squared loss E², and every row W' predicting e is at least as far from
W* as it is. -/
theorem closest_row {k : ℕ} (W x : Fin k → ℝ) (e : ℝ) (hx : 0 < ∑ l, x l ^ 2) :
    let E := e - ∑ l, W l * x l
    let Wc := fun l ↦ W l + E * x l / ∑ m, x m ^ 2
    ∑ l, Wc l * x l = e ∧ (e - ∑ l, W l * x l) ^ 2 - (e - ∑ l, Wc l * x l) ^ 2 = E ^ 2 ∧
    ∀ W' : Fin k → ℝ, ∑ l, W' l * x l = e →
      ∑ l, (Wc l - W l) ^ 2 ≤ ∑ l, (W' l - W l) ^ 2 := by
  intro E Wc
  have h2 : ∑ l, (E * x l / ∑ m, x m ^ 2) * x l = E := by
    rw [show (∑ l, (E * x l / ∑ m, x m ^ 2) * x l) = E / (∑ m, x m ^ 2) * ∑ l, x l ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring]
    field_simp
  have hsum : ∑ l, Wc l * x l = e := by
    simp only [Wc, add_mul, Finset.sum_add_distrib, h2]; simp only [E]; ring
  refine ⟨hsum, by rw [hsum]; simp only [E]; ring, fun W' hW' ↦ ?_⟩
  have hdiff : ∑ l, (W' l - W l) * x l = E := by
    simp only [sub_mul, Finset.sum_sub_distrib, hW', E]
  have lhs : ∑ l, (Wc l - W l) ^ 2 = E ^ 2 / ∑ m, x m ^ 2 := by
    simp only [Wc, add_sub_cancel_left]
    rw [show (∑ l, (E * x l / ∑ m, x m ^ 2) ^ 2) =
        E ^ 2 / (∑ m, x m ^ 2) ^ 2 * ∑ l, x l ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring]
    field_simp
  rw [lhs, div_le_iff₀ hx]
  have cs2 : (∑ l, (W' l - W l) * x l) ^ 2 ≤ (∑ l, (W' l - W l) ^ 2) * ∑ l, x l ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hdiff] at cs2
  linarith

/-- 12.30 paragraph 10: a residual e−Σ_jW_jx_j moves by at most the drive error plus
Σ_j[(|W̄_j|+|x̄_j|)E+E²] when every W_j and x_j is within E of its reference. -/
theorem residual_allowance {k : ℕ} (W Wb x xb : Fin k → ℝ) {e eb Ee E : ℝ}
    (he : |e - eb| ≤ Ee) (hW : ∀ j, |W j - Wb j| ≤ E) (hx : ∀ j, |x j - xb j| ≤ E) :
    |(e - ∑ j, W j * x j) - (eb - ∑ j, Wb j * xb j)| ≤
      Ee + ∑ j, ((|Wb j| + |xb j|) * E + E ^ 2) := by
  have hj : ∀ j, |W j * x j - Wb j * xb j| ≤ (|Wb j| + |xb j|) * E + E ^ 2 := by
    intro j
    have e1 : W j * x j - Wb j * xb j =
        Wb j * (x j - xb j) + xb j * (W j - Wb j) + (W j - Wb j) * (x j - xb j) := by ring
    rw [e1]
    have a1 : |Wb j * (x j - xb j)| ≤ |Wb j| * E := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    have a2 : |xb j * (W j - Wb j)| ≤ |xb j| * E := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hW j) (abs_nonneg _)
    have a3 : |(W j - Wb j) * (x j - xb j)| ≤ E ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (hW j) (hx j) (abs_nonneg _) ((abs_nonneg _).trans (hW j))
    calc _ ≤ |Wb j * (x j - xb j) + xb j * (W j - Wb j)| + |(W j - Wb j) * (x j - xb j)| :=
          abs_add_le _ _
      _ ≤ |Wb j * (x j - xb j)| + |xb j * (W j - Wb j)| + |(W j - Wb j) * (x j - xb j)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  have hs : |∑ j, W j * x j - ∑ j, Wb j * xb j| ≤ ∑ j, ((|Wb j| + |xb j|) * E + E ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hj j)
  rw [show (e - ∑ j, W j * x j) - (eb - ∑ j, Wb j * xb j) =
    (e - eb) - (∑ j, W j * x j - ∑ j, Wb j * xb j) by ring]
  exact (abs_sub _ _).trans (add_le_add he hs)

/-- 12.30 (RC10.21): a score differentiable on [L,U] with slope at least m>0 and reaching ω at t₀ is
below ω−ε before t₋=t₀−ε/m and at least ω+ε at t₊=t₀+ε/m, when [t₋,t₊] ⊆ [L,U]. -/
theorem first_time_window {L U t0 m ε ω : ℝ} (O O' : ℝ → ℝ) (hm : 0 < m) (hε : 0 ≤ ε)
    (hd : ∀ t ∈ Icc L U, HasDerivAt O (O' t) t) (hslope : ∀ t ∈ Icc L U, m ≤ O' t)
    (h0 : O t0 = ω) (hlo : L ≤ t0 - ε / m) (hhi : t0 + ε / m ≤ U) :
    (∀ t ∈ Icc L U, t < t0 - ε / m → O t < ω - ε) ∧ ω + ε ≤ O (t0 + ε / m) := by
  have hεm : 0 ≤ ε / m := div_nonneg hε hm.le
  have mvt : ∀ a b, a ∈ Icc L U → b ∈ Icc L U → a ≤ b → m * (b - a) ≤ O b - O a := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ Icc L U := Icc_subset_Icc ha.1 hb.2
    have := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
      (fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hd t (hsub (interior_subset ht))).deriv]; exact hslope t (hsub (interior_subset ht)))
      a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
    linarith
  have ht0 : t0 ∈ Icc L U := ⟨by linarith, by linarith⟩
  refine ⟨fun t ht htl ↦ ?_, ?_⟩
  · have := mvt t t0 ht ht0 (by linarith)
    have : m * (t0 - t) > ε := by
      have : t0 - t > ε / m := by linarith
      calc m * (t0 - t) > m * (ε / m) := mul_lt_mul_of_pos_left this hm
        _ = ε := by field_simp
    linarith
  · have := mvt t0 (t0 + ε / m) ht0 ⟨by linarith, hhi⟩ (by linarith)
    have e : m * (t0 + ε / m - t0) = ε := by field_simp; ring
    linarith

/-- 12.30 paragraph 7: an activity path solving I whose target stays at least h on [0,t], from x(0)
≥ h, stays at least h. -/
theorem activity_floor {ν t h : ℝ} (hν : 0 < ν) (x Tg : ℝ → ℝ)
    (hT : IntervalIntegrable Tg volume 0 t) (hx : ContinuousOn x (Icc 0 t))
    (heq : ∀ s ∈ Icc 0 t, x s = x 0 + ∫ w in (0:ℝ)..s, ν * (Tg w - x w))
    (hTh : ∀ w ∈ Icc 0 t, h ≤ Tg w) (hx0 : h ≤ x 0) : ∀ s ∈ Icc 0 t, h ≤ x s := by
  intro s hs
  have hTs : IntervalIntegrable Tg volume 0 s :=
    hT.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
                    exact Icc_subset_Icc le_rfl hs.2)
  rw [trace_retention hs.1 Tg x hTs (hx.mono (Icc_subset_Icc le_rfl hs.2))
    (fun r hr ↦ heq r ⟨hr.1, hr.2.trans hs.2⟩)]
  have hk : IntervalIntegrable (fun w ↦ Real.exp (-ν * (s - w))) volume 0 s :=
    (by fun_prop : Continuous fun w ↦ Real.exp (-ν * (s - w))).intervalIntegrable _ _
  have hlo : (∫ w in (0:ℝ)..s, Real.exp (-ν * (s - w)) * h) ≤
      ∫ w in (0:ℝ)..s, Real.exp (-ν * (s - w)) * Tg w :=
    intervalIntegral.integral_mono_on hs.1 (hk.mul_const _) (hTs.continuousOn_mul (by fun_prop))
      fun w hw ↦ mul_le_mul_of_nonneg_left (hTh w ⟨hw.1, hw.2.trans hs.2⟩) (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const, integral_exp_decay hν.ne'] at hlo
  have he := (Real.exp_pos (-ν * s)).le
  have h1 : ν * ((1 - Real.exp (-ν * s)) / ν * h) = h * (1 - Real.exp (-ν * s)) := by field_simp
  have h3 := mul_le_mul_of_nonneg_left hlo hν.le
  rw [h1] at h3
  have h2 : h * Real.exp (-ν * s) ≤ x 0 * Real.exp (-ν * s) := mul_le_mul_of_nonneg_right hx0 he
  nlinarith

/-- 12.30 (RC10.10): with δ(t)=z⁰e^{−γt} on each element and horizon, the clock
Z(t)=m₀t+Σ(m/γ)log[(1+|z⁰|)/(1+|z⁰|e^{−γt})] has Z'=m₀+Σm|δ|/(1+|δ|)=M(|δ|). -/
theorem practice_clock {ι : Type*} [Fintype ι] (m0 : ℝ) (m γ z0 : ι → ℝ) (hγ : ∀ k, 0 < γ k)
    (t : ℝ) :
    HasDerivAt (fun t ↦ m0 * t + ∑ k, m k / γ k *
        Real.log ((1 + |z0 k|) / (1 + |z0 k| * Real.exp (-γ k * t))))
      (m0 + ∑ k, m k * (|z0 k * Real.exp (-γ k * t)| /
        (1 + |z0 k * Real.exp (-γ k * t)|))) t := by
  have hk : ∀ k, HasDerivAt (fun t ↦ m k / γ k *
      Real.log ((1 + |z0 k|) / (1 + |z0 k| * Real.exp (-γ k * t))))
      (m k * (|z0 k * Real.exp (-γ k * t)| / (1 + |z0 k * Real.exp (-γ k * t)|))) t := by
    intro k
    have he : HasDerivAt (fun t ↦ Real.exp (-γ k * t)) (-γ k * Real.exp (-γ k * t)) t := by
      have := ((hasDerivAt_id t).const_mul (-γ k)).exp
      exact this.congr_deriv (by simp only [id]; ring)
    have hden : HasDerivAt (fun t ↦ 1 + |z0 k| * Real.exp (-γ k * t))
        (|z0 k| * (-γ k * Real.exp (-γ k * t))) t := (he.const_mul _).const_add 1
    have hpos : ∀ t, 0 < 1 + |z0 k| * Real.exp (-γ k * t) := fun t ↦ by positivity
    have hq := (hasDerivAt_const t (1 + |z0 k|)).div hden (hpos t).ne'
    have hne : (1 + |z0 k|) / (1 + |z0 k| * Real.exp (-γ k * t)) ≠ 0 :=
      (div_pos (by positivity) (hpos t)).ne'
    have hl := (hq.log hne).const_mul (m k / γ k)
    have hγk := (hγ k).ne'
    have habs : |z0 k * Real.exp (-γ k * t)| = |z0 k| * Real.exp (-γ k * t) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [habs]
    exact hl.congr_deriv (by
      have := hpos t
      have : (0:ℝ) < 1 + |z0 k| := by positivity
      simp only [Pi.div_apply]
      field_simp
      ring)
  have hs := HasDerivAt.sum (u := Finset.univ) (fun k _ ↦ hk k)
  have := ((hasDerivAt_id t).const_mul m0).add hs
  convert this using 1
  · funext t; simp [Finset.sum_apply]
  · simp

/-- 12.30 (RC10.11): with held presence 𝔭, activity 𝔵 (𝒮=𝔭^T𝔵>0), receiver drive 𝔢_i and clock Z,
the row W(t)=e^{−β𝔵_iZ}𝖰W₀+e^{−dZ}𝖯W₀+(b/d)(1−e^{−dZ})𝔭, 𝖯W₀=𝔭(𝔵^TW₀)/𝒮, 𝖰=Id−𝖯, d=β𝔵_i+(1−β)𝒮,
b=(1−β)𝔢_i+β𝔵_i, starts at W₀ when Z(0)=0 and solves the held II row equation
Ẇ_j=Z'[b𝔭_j−(1−β)𝔭_j(𝔵^TW)−β𝔵_iW_j]: substitution verifies the forcing and both damping rates. -/
theorem held_row_solution {k : ℕ} (p x W0 : Fin k → ℝ) {β xi ei : ℝ} (Z : ℝ → ℝ) {Z' t : ℝ}
    (hS : 0 < ∑ l, p l * x l) (hd : 0 < β * xi + (1 - β) * ∑ l, p l * x l)
    (hZ : HasDerivAt Z Z' t) :
    let S := ∑ l, p l * x l
    let d := β * xi + (1 - β) * S
    let bW := (1 - β) * ei + β * xi
    let PW := fun j ↦ p j * (∑ l, x l * W0 l) / S
    let W := fun t j ↦ Real.exp (-(β * xi) * Z t) * (W0 j - PW j) +
      Real.exp (-d * Z t) * PW j + bW / d * (1 - Real.exp (-d * Z t)) * p j
    (Z 0 = 0 → W 0 = W0) ∧
    ∀ j, HasDerivAt (fun t ↦ W t j)
      (Z' * (bW * p j - ((1 - β) * p j * ∑ l, x l * W t l + β * xi * W t j))) t := by
  intro S d bW PW W
  have hS0 : S ≠ 0 := hS.ne'
  have hd0 : d ≠ 0 := hd.ne'
  have hxQ : ∑ l, x l * (W0 l - PW l) = 0 := by
    simp only [PW, mul_sub, Finset.sum_sub_distrib]
    rw [show (∑ l, x l * (p l * (∑ m, x m * W0 m) / S)) =
      (∑ l, p l * x l) * (∑ m, x m * W0 m) / S by
        rw [Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun l _ ↦ by ring]
    field_simp
    ring
  have hxP : ∑ l, x l * PW l = ∑ l, x l * W0 l := by
    simp only [PW]
    rw [show (∑ l, x l * (p l * (∑ m, x m * W0 m) / S)) =
      (∑ l, p l * x l) * (∑ m, x m * W0 m) / S by
        rw [Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun l _ ↦ by ring]
    field_simp
    rw [mul_comm]
  have hxp : ∑ l, x l * p l = S := Finset.sum_congr rfl fun l _ ↦ by ring
  have hxW : ∀ t, ∑ l, x l * W t l = Real.exp (-d * Z t) * ∑ l, x l * W0 l +
      bW / d * (1 - Real.exp (-d * Z t)) * S := by
    intro t
    simp only [W, mul_add, Finset.sum_add_distrib]
    have e1 : ∑ l, x l * (Real.exp (-(β * xi) * Z t) * (W0 l - PW l)) =
        Real.exp (-(β * xi) * Z t) * ∑ l, x l * (W0 l - PW l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have e2 : ∑ l, x l * (Real.exp (-d * Z t) * PW l) = Real.exp (-d * Z t) * ∑ l, x l * PW l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have e3 : ∑ l, x l * (bW / d * (1 - Real.exp (-d * Z t)) * p l) =
        bW / d * (1 - Real.exp (-d * Z t)) * ∑ l, x l * p l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [e1, e2, e3, hxQ, hxP, hxp]; ring
  refine ⟨fun h0 ↦ ?_, fun j ↦ ?_⟩
  · funext j; simp only [W, h0, mul_zero, Real.exp_zero, one_mul, sub_self]
    ring
  · have h1 : HasDerivAt (fun t ↦ Real.exp (-(β * xi) * Z t))
        (Real.exp (-(β * xi) * Z t) * (-(β * xi) * Z')) t := (hZ.const_mul _).exp
    have h2 : HasDerivAt (fun t ↦ Real.exp (-d * Z t)) (Real.exp (-d * Z t) * (-d * Z')) t :=
      (hZ.const_mul _).exp
    have hW := ((h1.mul_const (W0 j - PW j)).add (h2.mul_const (PW j))).add
      (((h2.const_sub 1).const_mul (bW / d)).mul_const (p j))
    refine hW.congr_deriv ?_
    rw [hxW t]
    simp only [W, PW]
    field_simp
    ring

/-- The clamp [a]_{[0,1]} moves by at most a shift δ ≥ 0 of its argument. -/
theorem clamp_shift (a δ : ℝ) (hδ : 0 ≤ δ) :
    max 0 (min 1 (a + δ)) ≤ max 0 (min 1 a) + δ ∧ max 0 (min 1 a) - δ ≤ max 0 (min 1 (a - δ)) := by
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- 12.30 (RC10.6): thresholds uniform on [ω_lo,ω_hi] average the indicator of ω ≤ y to
[(y−ω_lo)/(ω_hi−ω_lo)]_{[0,1]}. -/
theorem uniform_indicator_average {lo hi y : ℝ} (h : lo < hi) :
    IntervalIntegrable (fun ω ↦ if ω ≤ y then (1:ℝ) else 0) volume lo hi ∧
    (∫ ω in lo..hi, if ω ≤ y then (1:ℝ) else 0) =
      (hi - lo) * max 0 (min 1 ((y - lo) / (hi - lo))) := by
  have hpos : 0 < hi - lo := by linarith
  have hfun : (fun ω ↦ if ω ≤ y then (1:ℝ) else 0) = (Iic y).indicator (fun _ ↦ 1) := by
    funext ω; simp [Set.indicator, mem_Iic]
  rw [hfun]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr
    ((((continuous_const (y := (1:ℝ))).integrableOn_Icc (a := lo) (b := hi)).mono_set
      Ioc_subset_Icc_self).indicator measurableSet_Iic), ?_⟩
  rw [intervalIntegral.integral_of_le h.le, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
  have hset : Iic y ∩ Ioc lo hi = Ioc lo (min hi y) := by
    ext ω; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
  have hc := uniform_cohort (c := y) h
  have hset2 : Icc lo hi ∩ Iic y = Icc lo (min hi y) := by
    ext ω; simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]; tauto
  rw [hset2, Real.volume_real_Icc] at hc
  rw [hset, Real.volume_real_Ioc, ← hc]
  field_simp

/-- 12.30 (RC10.22): if, for every threshold ω of a uniform cohort on [ω_lo,ω_hi], the act
probability p(ω) is at least the reference indicator of ω ≤ Ō−ε_O less ε and at most that of ω ≤
Ō+ε_O plus ε, the cohort average is within ε_O/(ω_hi−ω_lo)+ε of the reference cohort probability
[(Ō−ω_lo)/(ω_hi−ω_lo)]_{[0,1]}. -/
theorem cohort_band {lo hi c e ε : ℝ} (h : lo < hi) (he : 0 ≤ e) (p : ℝ → ℝ)
    (hp : IntervalIntegrable p volume lo hi)
    (hlow : ∀ ω ∈ Icc lo hi, (if ω ≤ c - e then (1:ℝ) else 0) - ε ≤ p ω)
    (hup : ∀ ω ∈ Icc lo hi, p ω ≤ (if ω ≤ c + e then (1:ℝ) else 0) + ε) :
    |(∫ ω in lo..hi, p ω) / (hi - lo) - max 0 (min 1 ((c - lo) / (hi - lo)))| ≤
      e / (hi - lo) + ε := by
  have hpos : 0 < hi - lo := by linarith
  obtain ⟨i1, e1⟩ := uniform_indicator_average (y := c - e) h
  obtain ⟨i2, e2⟩ := uniform_indicator_average (y := c + e) h
  have hlo := intervalIntegral.integral_mono_on h.le (i1.sub intervalIntegrable_const) hp hlow
  have hhi := intervalIntegral.integral_mono_on h.le hp (i2.add intervalIntegrable_const) hup
  rw [intervalIntegral.integral_sub i1 intervalIntegrable_const, e1,
    intervalIntegral.integral_const, smul_eq_mul] at hlo
  rw [intervalIntegral.integral_add i2 intervalIntegrable_const, e2,
    intervalIntegral.integral_const, smul_eq_mul] at hhi
  have hδ : 0 ≤ e / (hi - lo) := div_nonneg he hpos.le
  have s1 : (c + e - lo) / (hi - lo) = (c - lo) / (hi - lo) + e / (hi - lo) := by ring
  have s2 : (c - e - lo) / (hi - lo) = (c - lo) / (hi - lo) - e / (hi - lo) := by ring
  obtain ⟨c1, c2⟩ := clamp_shift ((c - lo) / (hi - lo)) _ hδ
  rw [s1] at hhi; rw [s2] at hlo
  have m1 := mul_le_mul_of_nonneg_left c1 hpos.le
  have m2 := mul_le_mul_of_nonneg_left c2 hpos.le
  have q1 : max 0 (min 1 ((c - lo) / (hi - lo))) - e / (hi - lo) - ε ≤
      (∫ ω in lo..hi, p ω) / (hi - lo) := by
    rw [le_div_iff₀ hpos]; nlinarith
  have q2 : (∫ ω in lo..hi, p ω) / (hi - lo) ≤
      max 0 (min 1 ((c - lo) / (hi - lo))) + e / (hi - lo) + ε := by
    rw [div_le_iff₀ hpos]; nlinarith
  rw [abs_le]; constructor <;> linarith

/-! ### The output score's derivative (RC10.8) -/

section scoreDerivative

variable {N n : ℕ} {T Λ : Type*}

/-- 12.30 (RC10.8): content i's output coordinates (x_i, v_i) as a continuous linear map of the
state. -/
def outputCoords (i : Fin N) : MindState (Fin N) n T Λ →L[ℝ] ℝ × (Fin n → T → ℝ) :=
  (ContinuousLinearMap.proj (.inr (.inl i))).prod
    (ContinuousLinearMap.pi fun b ↦ ContinuousLinearMap.pi fun a ↦
      ContinuousLinearMap.proj (.inr (.inr (.inl (i, b, a)))))

theorem outputCoords_apply (i : Fin N) (s : MindState (Fin N) n T Λ) :
    outputCoords i s = (mindActivity s i, fun b a ↦ mindValue s i b a) := rfl

/-- 12.30 (RC10.8): a continuous linear functional of an activity–value pair, written by its
partials: its value at (x,w) is x times its activity partial plus each w_{bτ} times its value
partial. -/
theorem clm_pair_expand [Fintype T] [hd : ∀ (b b' : Fin n) (a a' : T), Decidable (b' = b ∧ a' = a)]
    (D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ) (x : ℝ) (w : Fin n → T → ℝ) :
    D (x, w) = x * D (1, 0) +
      ∑ b, ∑ a, w b a * D (0, fun b' a' ↦ if b' = b ∧ a' = a then 1 else 0) := by
  have hw : ((x, w) : ℝ × (Fin n → T → ℝ)) = x • ((1 : ℝ), (0 : Fin n → T → ℝ)) +
      ∑ b, ∑ a, w b a • ((0 : ℝ), fun b' a' ↦ if b' = b ∧ a' = a then (1 : ℝ) else 0) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · funext b' a'
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_zero, zero_add,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single b' (fun b _ hb ↦ Finset.sum_eq_zero fun a _ ↦
        ite_eq_right fun h ↦ hb h.1.symm) (by simp)]
      rw [Finset.sum_eq_single a' (fun a _ ha ↦ ite_eq_right fun h ↦ ha h.2.symm) (by simp)]
      simp
  rw [hw, map_add, map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul]

end scoreDerivative

/-! ### V's choice with and without the readout votes, and the habit count (RC10.15) -/

/-- 12.30 (RC10.15): V's choice of i from scores O at an eligible instant (i an output that
qualifies, every qualifying output's score at most i's, equal scores resolved by the label order)
is exactly the row "O_i ≥ ω and O_i ≥ O_j for every rival output j, with the declared tie order". -/
theorem v_choice_iff_row {N : ℕ} (outputs : Fin N → Bool) (ω : ℝ) (O : Fin N → ℝ) (i : Fin N)
    (hi : outputs i = true) :
    (outputs i = true ∧ ω ≤ O i ∧
        ∀ j, outputs j = true → ω ≤ O j → O j ≤ O i ∧ (O j = O i → i ≤ j)) ↔
      (ω ≤ O i ∧ ∀ j, outputs j = true → j ≠ i → O j ≤ O i ∧ (O j = O i → i < j)) := by
  constructor
  · rintro ⟨-, hq, hmax⟩
    refine ⟨hq, fun j hj hji ↦ ?_⟩
    by_cases hqj : ω ≤ O j
    · obtain ⟨h1, h2⟩ := hmax j hj hqj
      exact ⟨h1, fun he ↦ lt_of_le_of_ne (h2 he) (Ne.symm hji)⟩
    · have : O j < O i := by linarith [not_le.mp hqj]
      exact ⟨this.le, fun he ↦ absurd he this.ne⟩
  · rintro ⟨hq, hrow⟩
    refine ⟨hi, hq, fun j hj _ ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; exact ⟨le_rfl, fun _ ↦ le_rfl⟩
    · obtain ⟨h1, h2⟩ := hrow j hj hji
      exact ⟨h1, fun he ↦ (h2 he).le⟩

/-- 12.30 (RC10.15), the actual race: at the event (t,l) of a native search whose guard at t is the
output score minus threshold for an output (−1 otherwise) and whose ranking score at t is
O=O⁰+V^read, the recorded label is i exactly when V's choice from O at t is i. -/
theorem native_label_iff_choice {N : ℕ} {guard score : ℝ → Fin N → ℝ} {release H : ℝ}
    (search : NativeSearch guard score release H) (outputs : Fin N → Bool) (ω : ℝ) {t : ℝ}
    {l : Fin N} (he : search.event = some (t, l))
    (hg : ∀ j, guard t j = if outputs j then score t j - ω else -1) (i : Fin N) :
    l = i ↔ (outputs i = true ∧ ω ≤ score t i ∧
      ∀ j, outputs j = true → ω ≤ score t j → score t j ≤ score t i ∧
        (score t j = score t i → i ≤ j)) := by
  have hq : ∀ j, 0 ≤ guard t j ↔ outputs j = true ∧ ω ≤ score t j := by
    intro j
    rw [hg j]
    cases outputs j <;> simp
  have hl := (hq l).mp (search.attained t l he).2.2
  constructor
  · rintro rfl
    exact ⟨hl.1, hl.2, fun j hj hqj ↦ ⟨search.maximal t l he j ((hq j).mpr ⟨hj, hqj⟩),
      search.priority t l he j ((hq j).mpr ⟨hj, hqj⟩)⟩⟩
  · rintro ⟨hi, hqi, hmax⟩
    have h1 := (hmax l hl.1 hl.2).1
    have h2 := search.maximal t l he i ((hq i).mpr ⟨hi, hqi⟩)
    have heq : score t l = score t i := le_antisymm h1 h2
    exact le_antisymm (search.priority t l he i ((hq i).mpr ⟨hi, hqi⟩) heq.symm)
      ((hmax l hl.1 hl.2).2 heq)

/-- 12.30 paragraph 7, the habit count by V: on a native schedule with pause θ, if slot k₀ releases
at d_a ≤ H and at every time d_a+mθ ≤ H label i qualifies and strictly outscores every other
qualifying label, then slot k₀+m acts on i at d_a+mθ for every m ≤ ⌊(H−d_a)/θ⌋ and records nothing
after: from slot k₀ there are exactly 1+⌊(H−d_a)/θ⌋ acts, all on i. -/
theorem native_habit_count {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H θ : ℝ}
    (S : NativeSchedule guard score H θ) (k0 : ℕ) (i : Fin N) {da : ℝ}
    (hda : S.release k0 = da) (hdH : da ≤ H)
    (strict : ∀ m : ℕ, da + m * θ ≤ H → 0 ≤ guard (da + m * θ) i ∧
      ∀ j, j ≠ i → 0 ≤ guard (da + m * θ) j → score (da + m * θ) j < score (da + m * θ) i) :
    (∀ m : ℕ, m ≤ ⌊(H - da) / θ⌋₊ → (S.search (k0 + m)).event = some (da + m * θ, i)) ∧
    (∀ m : ℕ, ⌊(H - da) / θ⌋₊ < m → (S.search (k0 + m)).event = none) ∧
    ∀ K : ℕ, ⌊(H - da) / θ⌋₊ ≤ K →
      ((Finset.range (K + 1)).filter fun m ↦ (S.search (k0 + m)).event ≠ none).card =
        ⌊(H - da) / θ⌋₊ + 1 := by
  have hθ := S.positive_pause
  set F := ⌊(H - da) / θ⌋₊ with hF
  have hle : ∀ m : ℕ, (da + m * θ ≤ H ↔ m ≤ F) := by
    intro m
    rw [hF, Nat.le_floor_iff (div_nonneg (by linarith) hθ.le), le_div_iff₀ hθ]
    constructor <;> intro h <;> linarith
  -- a slot released at d_a+mθ ≤ H acts on i there (V's immediate branch)
  have step : ∀ m : ℕ, m ≤ F → S.release (k0 + m) = da + m * θ →
      (S.search (k0 + m)).event = some (da + m * θ, i) := by
    intro m hmF hr
    have hrH : S.release (k0 + m) ≤ H := by rw [hr]; exact (hle m).mpr hmF
    obtain ⟨hq, hs⟩ := strict m ((hle m).mpr hmF)
    rw [← hr]
    refine (native_release_iff (S.search (k0 + m)) hrH i).mpr ⟨by rw [hr]; exact hq,
      fun j hj ↦ ?_, fun j hj he ↦ ?_⟩
    · by_cases hji : j = i
      · rw [hji]
      · rw [hr] at hj ⊢; exact (hs j hji hj).le
    · by_cases hji : j = i
      · rw [hji]
      · rw [hr] at hj he; exact absurd he (hs j hji hj).ne
  -- the releases through slot F+1, by induction on the refractory rule
  have hrel : ∀ m : ℕ, m ≤ F + 1 → S.release (k0 + m) = da + m * θ := by
    intro m
    induction m with
    | zero => intro _; simp [hda]
    | succ m ih =>
      intro hm
      have he := step m (by omega) (ih (by omega))
      rw [show k0 + (m + 1) = k0 + m + 1 by omega, S.next_release _ _ _ he]
      push_cast; ring
  have hact : ∀ m : ℕ, m ≤ F → (S.search (k0 + m)).event = some (da + m * θ, i) :=
    fun m hmF ↦ step m hmF (hrel m (by omega))
  -- the slot after F releases beyond H, so it and every later slot record nothing
  have hnone1 : (S.search (k0 + (F + 1))).event = none := by
    cases he : (S.search (k0 + (F + 1))).event with
    | none => rfl
    | some p =>
      have ha := (S.search (k0 + (F + 1))).attained p.1 p.2 he
      have hr := hrel (F + 1) le_rfl
      have : ¬ (da + ((F + 1 : ℕ) : ℝ) * θ ≤ H) := fun h ↦ by
        have := (hle (F + 1)).mp h; omega
      exact absurd (hr ▸ ha.1.trans ha.2.1) this
  have hnone : ∀ m : ℕ, F < m → (S.search (k0 + m)).event = none := by
    intro m hm
    obtain ⟨d, rfl⟩ : ∃ d, m = F + 1 + d := ⟨m - (F + 1), by omega⟩
    induction d with
    | zero => simpa using hnone1
    | succ d ih =>
      rw [show k0 + (F + 1 + (d + 1)) = k0 + (F + 1 + d) + 1 by omega]
      exact S.terminal _ (ih (by omega))
  refine ⟨hact, hnone, fun K hK ↦ ?_⟩
  have hset : ((Finset.range (K + 1)).filter fun m ↦ (S.search (k0 + m)).event ≠ none) =
      Finset.range (F + 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, hne⟩
      by_contra hlt
      exact hne (hnone m (by omega))
    · intro hm
      exact ⟨by omega, by rw [hact m (by omega)]; exact Option.some_ne_none _⟩
  rw [hset, Finset.card_range]

/-! ### The dominance window on the run (RC10.20)–(RC10.21) -/

section dominance

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 12.30 (RC10.20): the reference score margins of the dominance window [L,U], with the computed
score error E of the run: from the lower end `phase` of the next release's bracket until L every
output's upper score Ō_j+E is below threshold; on [L,U] the winner's lower score Ō_i−E exceeds every
rival output's upper score Ō_j+E (rivals may qualify); and Ō_i(U)−E is at least threshold. -/
structure LearningDominanceMargins (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    (L U : ℝ) where
  phase : ℝ
  phase_nonneg : 0 ≤ phase
  lower_nonneg : 0 ≤ L
  ordered : L ≤ U
  within : U ≤ C.horizon
  output : C.data.reads.outputs i = true
  winner : C.data.reads.actionBar ≤ C.score z i U - C.error
  before : ∀ j, C.data.reads.outputs j = true → ∀ t ∈ Ico phase L,
    C.score z j t + C.error < C.data.reads.actionBar
  dominance : ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ t ∈ Icc L U,
    C.score z j t + C.error < C.score z i t - C.error

/-- The actual output guard of the run: the output score minus threshold for an output, −1 else. -/
theorem learningRun_action_guard (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (j : Fin N) (t : ℝ) :
    C.data.reads.guards false ((C.data.toPhysicalNoiseData.globalData z).realPath t) j =
      if C.data.reads.outputs j then
        learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t -
          C.data.reads.actionBar
      else -1 := by
  simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true, ite_false]
  rfl

/-- 12.30 (RC10.20), one draw: on the run's good event, the dominance margins and the actual next
release in [phase,U] make the native act of slot k the winner i with time in [L,U]: before L no
output qualifies; i qualifies by U; and at the act every qualifying rival is outscored by i. -/
theorem learningRun_dominance_at (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (hz : z ∈ C.good)
    (k : ℕ) (i : Fin N) {L U : ℝ} (m : LearningDominanceMargins C z i L U)
    (hrelease : m.phase ≤ (C.schedule z).release k ∧ (C.schedule z).release k ≤ U) :
    z ∈ C.act k i L U := by
  let s := (C.schedule z).search k
  have hu0 : 0 ≤ U := m.lower_nonneg.trans m.ordered
  have dist : ∀ j t, t ∈ Icc 0 (C.horizon : ℝ) →
      |learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t -
        C.score z j t| ≤ C.error := fun j t ht ↦
    learning_score_distance C.control _ C.output_regular z hz j t ht
  have hq : 0 ≤ C.data.reads.guards false
      ((C.data.toPhysicalNoiseData.globalData z).realPath U) i := by
    rw [learningRun_action_guard, ite_eq_left m.output]
    have := (abs_le.mp (dist i U ⟨hu0, m.within⟩)).1
    linarith [m.winner]
  obtain ⟨t, j, he, htu⟩ := native_qualified_by s ⟨hrelease.2, m.within⟩ i hq
  have hat := s.attained t j he
  have htphase : m.phase ≤ t := hrelease.1.trans hat.1
  have ht0 : 0 ≤ t := m.phase_nonneg.trans htphase
  have htH : t ∈ Icc 0 (C.horizon : ℝ) := ⟨ht0, htu.trans m.within⟩
  have hout : C.data.reads.outputs j = true := by
    by_contra hn
    have ha := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at ha
    rw [learningRun_action_guard, ite_eq_right hn] at ha
    norm_num at ha
  have hqual : C.data.reads.actionBar ≤
      learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t := by
    have ha := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at ha
    rw [learningRun_action_guard, ite_eq_left hout] at ha
    linarith
  have hdj := abs_le.mp (dist j t htH)
  have hlt : L ≤ t := by
    by_contra hn
    have hr := m.before j hout t ⟨htphase, lt_of_not_ge hn⟩
    linarith [hdj.2]
  have hj : j = i := by
    by_contra hn
    have hr := m.dominance j hn hout t ⟨hlt, htu⟩
    have hdi := abs_le.mp (dist i t htH)
    have hqi : 0 ≤ C.data.reads.guards false
        ((C.data.toPhysicalNoiseData.globalData z).realPath t) i := by
      rw [learningRun_action_guard, ite_eq_left m.output]
      linarith [hdi.1, hdj.2]
    have hmax := s.maximal t j he i hqi
    change C.data.reads.scores false ((C.data.toPhysicalNoiseData.globalData z).realPath t) i ≤
      C.data.reads.scores false ((C.data.toPhysicalNoiseData.globalData z).realPath t) j at hmax
    simp only [PhysicalNativeReads.scores, ContinuousMap.coe_mk, Bool.false_eq_true,
      ite_false] at hmax
    change learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z i t ≤
      learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t at hmax
    linarith [hdi.1, hdj.2]
  apply (learningRun_act_iff C k i L U z).mpr
  exact ⟨t, hj ▸ he, hlt, htu⟩

/-- 12.30 (RC10.20): with the dominance margins and the release bracket on every draw of the good
event, that event lies in the native act (label i, time in [L,U]), which has probability at least
1−ε. -/
theorem learningRun_dominance_probability (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N)
    {L U : ℝ} (m : ∀ z ∈ C.good, LearningDominanceMargins C z i L U)
    (hrelease : ∀ z (hz : z ∈ C.good), (m z hz).phase ≤ (C.schedule z).release k ∧
      (C.schedule z).release k ≤ U) :
    C.good ⊆ C.act k i L U ∧ 1 - C.control.failure ≤ C.data.μ.real (C.act k i L U) := by
  have hsub : C.good ⊆ C.act k i L U := fun z hz ↦
    learningRun_dominance_at C z hz k i (m z hz) (hrelease z hz)
  exact ⟨hsub, (learningRun_good_spec C).2.1.trans (measureReal_mono hsub)⟩

/-- 12.30 (RC10.21), one draw: on the good event, if the reference winner score has slope at least
m>0 on [L,U] and reaches threshold at t₀ with [t₋,t₊]=[t₀−E/m,t₀+E/m] ⊆ [L,U], every output's upper
score is below threshold from `phase` until L, the winner dominates every rival output on [L,U],
and the actual release lies in [phase,t₊], then the native act of slot k is i at a time in
[t₋,t₊]. -/
theorem learningRun_first_time_at (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (hz : z ∈ C.good)
    (k : ℕ) (i : Fin N) {phase L U t0 m : ℝ} (O' : ℝ → ℝ) (hm : 0 < m) (hphase : 0 ≤ phase)
    (hL : 0 ≤ L) (hU : U ≤ C.horizon) (hout : C.data.reads.outputs i = true)
    (hd : ∀ t ∈ Icc L U, HasDerivAt (C.score z i) (O' t) t) (hslope : ∀ t ∈ Icc L U, m ≤ O' t)
    (h0 : C.score z i t0 = C.data.reads.actionBar) (hlo : L ≤ t0 - C.error / m)
    (hhi : t0 + C.error / m ≤ U)
    (before : ∀ j, C.data.reads.outputs j = true → ∀ t ∈ Ico phase L,
      C.score z j t + C.error < C.data.reads.actionBar)
    (dominance : ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ t ∈ Icc L U,
      C.score z j t + C.error < C.score z i t - C.error)
    (hrelease : phase ≤ (C.schedule z).release k ∧
      (C.schedule z).release k ≤ t0 + C.error / m) :
    z ∈ C.act k i (t0 - C.error / m) (t0 + C.error / m) := by
  have hE : 0 ≤ C.error := (abs_nonneg _).trans
    (learning_score_distance C.control _ C.output_regular z hz i 0 ⟨le_rfl, C.horizon.coe_nonneg⟩)
  obtain ⟨hbelow, habove⟩ := first_time_window (C.score z i) O' hm hE hd hslope h0 hlo hhi
  have hEm : 0 ≤ C.error / m := div_nonneg hE hm.le
  refine learningRun_dominance_at C z hz k i
    { phase := phase
      phase_nonneg := hphase
      lower_nonneg := hL.trans hlo
      ordered := by linarith
      within := hhi.trans hU
      output := hout
      winner := by linarith
      before := fun j hj t ht ↦ ?_
      dominance := fun j hji hj t ht ↦
        dominance j hji hj t ⟨hlo.trans ht.1, ht.2.trans hhi⟩ } hrelease
  by_cases htL : t < L
  · exact before j hj t ⟨ht.1, htL⟩
  · have htI : t ∈ Icc L U := ⟨not_lt.mp htL, by linarith [ht.2]⟩
    have hi := hbelow t htI ht.2
    by_cases hji : j = i
    · subst hji; linarith
    · have := dominance j hji hj t htI
      linarith

end dominance

end
end MindFormal
