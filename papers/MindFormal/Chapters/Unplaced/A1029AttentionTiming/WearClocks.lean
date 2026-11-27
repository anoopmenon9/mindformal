/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Chapters.Unplaced.A1029AttentionTiming.WearRun
import MindFormal.Run.A1029AttentionTiming.Margins
import MindFormal.Run.A1029AttentionTiming.Trace
set_option linter.style.header false

/-! Paper 2, attention timing, §6 continued: (18)–(21). The noise-free one-content reference
identity, the score clock (19), the exposure clock (20) on the run, the difference between an
ending and a switch, and the reference comparisons in which primary delivery or other contents'
values prevent wear. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

section Admitted

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- Admission supplies the presence conditions of the wear bound: `c` has its canonical
derivative on the physical domain, and `c ≥ 0` there. -/
theorem admitted_presence (E : NoiseExperiment Ω N n T Λ J 𝒩) :
    (∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt E.mind.drift.presence
      (presenceDifferential E.mind.drift r) {r | 0 ≤ r} r) ∧
    ∀ r : Λ → ℝ, 0 ≤ r → 0 ≤ E.mind.drift.presence r :=
  ⟨fun r hr ↦ canonicalPresence_hasFDeriv E.mind.drift E.admission.presence_differentiable r hr,
    fun r hr ↦ E.admission.presence_nonnegative r hr⟩

end Admitted

section Reference

/-- **(18).** The noise-free one-content, zero-delivery reference: a solution of
`v̇ = η(CĊ − C²/τ)v` is `v(0) exp[η(C(t)² − C(0)²)/2 − (η/τ)∫₀^t C²]`, initial amplification
included. -/
theorem wear_reference {η τ : ℝ} {C Cd v : ℝ → ℝ} (hC : ∀ s, HasDerivAt C (Cd s) s)
    (hv : ∀ s, HasDerivAt v (η * (C s * Cd s - C s ^ 2 / τ) * v s) s) (t : ℝ) :
    v t = v 0 * Real.exp (η / 2 * (C t ^ 2 - C 0 ^ 2) - η / τ * ∫ s in (0 : ℝ)..t, C s ^ 2) := by
  have hCc : Continuous C := continuous_iff_continuousAt.mpr fun s ↦ (hC s).continuousAt
  set A : ℝ → ℝ := fun s ↦ η / 2 * (C s ^ 2 - C 0 ^ 2) - η / τ * ∫ u in (0 : ℝ)..s, C u ^ 2
  have hA (s : ℝ) : HasDerivAt A (η * (C s * Cd s - C s ^ 2 / τ)) s := by
    have h1 := (((hC s).pow 2).sub_const (C 0 ^ 2)).const_mul (η / 2)
    have h2 := ((hCc.pow 2).integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul (η / τ)
    convert h1.sub h2 using 1
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    ring
  have hd (s : ℝ) : HasDerivAt (fun s ↦ v s * Real.exp (-A s)) 0 s := by
    have := (hv s).mul (hA s).neg.exp
    convert this using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  have hA0 : A 0 = 0 := by simp [A]
  rw [hA0, neg_zero, Real.exp_zero, mul_one] at hconst
  have he : Real.exp (-A t) * Real.exp (A t) = 1 := by rw [← Real.exp_add]; simp
  calc v t = v t * Real.exp (-A t) * Real.exp (A t) := by rw [mul_assoc, he, mul_one]
    _ = v 0 * Real.exp (A t) := by rw [hconst]

/-- **(19).** With `x ≤ X⁺`, the wear bound `|v| ≤ Γ|v(0)|e^{−(η/τ)P} + E` and a positive residual
margin `L − X⁺ − |χ|E`, exposure `P ≥ Q = (τ/η) log(|χ|Γ|v(0)|/(L − X⁺ − |χ|E))` gives
`Y = x + χv ≤ L` (if the numerator vanishes the bound already holds). -/
theorem score_clock {X χ Γ v0 E η τ L P x v : ℝ} (hη : 0 < η) (hτ : 0 < τ) (hx : x ≤ X)
    (hv : |v| ≤ Γ * |v0| * Real.exp (-(η / τ) * P) + E) (hΓ : 0 ≤ Γ)
    (hm : 0 < L - X - |χ| * E)
    (hP : 0 < |χ| * Γ * |v0| → τ / η * Real.log (|χ| * Γ * |v0| / (L - X - |χ| * E)) ≤ P) :
    x + χ * v ≤ L := by
  have hχv : χ * v ≤ |χ| * |v| := by rw [← abs_mul]; exact le_abs_self _
  have hK : 0 ≤ |χ| * Γ * |v0| := by positivity
  have hbound : |χ| * |v| ≤ |χ| * Γ * |v0| * Real.exp (-(η / τ) * P) + |χ| * E := by
    have := mul_le_mul_of_nonneg_left hv (abs_nonneg χ)
    linarith
  rcases eq_or_lt_of_le hK with h0 | hpos
  · rw [← h0, zero_mul, zero_add] at hbound
    linarith
  · have hlog := hP hpos
    have h1 : Real.log (|χ| * Γ * |v0| / (L - X - |χ| * E)) ≤ η / τ * P := by
      have hq : η / τ * P = P / (τ / η) := by field_simp
      rw [hq, le_div_iff₀ (div_pos hτ hη)]
      linarith [mul_comm (τ / η) (Real.log (|χ| * Γ * |v0| / (L - X - |χ| * E)))]
    have h2 : |χ| * Γ * |v0| / (L - X - |χ| * E) ≤ Real.exp (η / τ * P) := by
      rw [← Real.exp_log (div_pos hpos hm)]; exact Real.exp_le_exp.mpr h1
    rw [div_le_iff₀ hm] at h2
    have he : Real.exp (-(η / τ) * P) * Real.exp (η / τ * P) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h3 : |χ| * Γ * |v0| * Real.exp (-(η / τ) * P) ≤ L - X - |χ| * E := by
      have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(η / τ) * P)).le
      calc |χ| * Γ * |v0| * Real.exp (-(η / τ) * P)
          = Real.exp (-(η / τ) * P) * (|χ| * Γ * |v0|) := by ring
        _ ≤ Real.exp (-(η / τ) * P) * (Real.exp (η / τ * P) * (L - X - |χ| * E)) := this
        _ = L - X - |χ| * E := by rw [← mul_assoc, he, one_mul]
    linarith

/-- The constant-presence reference with constant delivery `κ₀` and `C₀ > 0`:
`v(t) = v_∞ + (v(0) − v_∞)e^{−μt}`, `μ = ηC₀²/τ`, `v_∞ = τκ₀/C₀`. -/
theorem delivery_reference {η τ C0 κ0 : ℝ} (hτ : 0 < τ) (hC0 : 0 < C0) {v : ℝ → ℝ}
    (hv : ∀ s, HasDerivAt v (η * C0 * (κ0 - C0 * v s / τ)) s) (t : ℝ) :
    v t = τ * κ0 / C0 + (v 0 - τ * κ0 / C0) * Real.exp (-(η * C0 ^ 2 / τ) * t) := by
  have href : ReferenceEquation (η * C0 ^ 2 / τ) (τ * κ0 / C0) v := by
    intro s
    convert hv s using 1
    field_simp
  exact reference_unique href t

/-- Delivery can prevent wear: in the constant-presence reference with frozen activity `X` and
`Y = X + χv`, a limit `Y_∞ = X + χv_∞` at or above the losing level `L` with `Y(0) > L` keeps `Y`
above `L` at every time; when `Y(0) > L > Y_∞` the equality time is
`μ⁻¹ log((Y(0) − Y_∞)/(L − Y_∞))`. -/
theorem delivery_prevents {η τ C0 κ0 X χ L : ℝ} (hη : 0 < η) (hτ : 0 < τ) (hC0 : 0 < C0)
    {v : ℝ → ℝ} (hv : ∀ s, HasDerivAt v (η * C0 * (κ0 - C0 * v s / τ)) s) :
    (L ≤ X + χ * (τ * κ0 / C0) → L < X + χ * v 0 → ∀ t, 0 ≤ t → L < X + χ * v t) ∧
    (X + χ * (τ * κ0 / C0) < L → L < X + χ * v 0 →
      X + χ * v ((η * C0 ^ 2 / τ)⁻¹ * Real.log ((X + χ * v 0 - (X + χ * (τ * κ0 / C0))) /
        (L - (X + χ * (τ * κ0 / C0))))) = L) := by
  set μ := η * C0 ^ 2 / τ
  have hμ : 0 < μ := by positivity
  set Yi := X + χ * (τ * κ0 / C0)
  have hY (t : ℝ) : X + χ * v t = Yi + (X + χ * v 0 - Yi) * Real.exp (-μ * t) := by
    rw [delivery_reference hτ hC0 hv t]
    simp only [Yi]
    ring
  constructor
  · intro hlim h0 t ht
    rw [hY t]
    have hep := Real.exp_pos (-μ * t)
    have he1 : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hlim),
      mul_pos hep (sub_pos.mpr h0)]
  · intro hlim h0
    rw [hY]
    have hμne : μ ≠ 0 := hμ.ne'
    have hne : X + χ * v 0 - Yi ≠ 0 := (by linarith : 0 < X + χ * v 0 - Yi).ne'
    have hpos : 0 < (X + χ * v 0 - Yi) / (L - Yi) := div_pos (by linarith) (by linarith)
    have he : Real.exp (-μ * (μ⁻¹ * Real.log ((X + χ * v 0 - Yi) / (L - Yi)))) =
        (L - Yi) / (X + χ * v 0 - Yi) := by
      rw [show -μ * (μ⁻¹ * Real.log ((X + χ * v 0 - Yi) / (L - Yi))) =
        -Real.log ((X + χ * v 0 - Yi) / (L - Yi)) by field_simp, Real.exp_neg,
        Real.exp_log hpos, inv_div]
    rw [he]
    field_simp
    ring

/-- **(21).** Constant presences, zero delivery: `S_v = Σ C_j v_j` decays at rate
`(η/τ)Σ C_j²` and `v_i(t) = v_i(0) − C_i S_v(0)/ΣC_j² · (1 − e^{−(η/τ)ΣC_j² t})`. Only the
presence-weighted prediction is necessarily discounted. -/
theorem shared_reference {M : ℕ} {η τ : ℝ} (hτ : 0 < τ) (C : Fin M → ℝ) (v : Fin M → ℝ → ℝ)
    (hv : ∀ i s, HasDerivAt (v i) (η * C i * (-(∑ j, C j * v j s) / τ)) s)
    (hC : 0 < ∑ j, C j ^ 2) (i : Fin M) (t : ℝ) :
    v i t = v i 0 - C i * (∑ j, C j * v j 0) / (∑ j, C j ^ 2) *
      (1 - Real.exp (-(η / τ * ∑ j, C j ^ 2) * t)) := by
  set k := η / τ * ∑ j, C j ^ 2
  set S : ℝ → ℝ := fun s ↦ ∑ j, C j * v j s
  have hS (s : ℝ) : HasDerivAt S (k * (0 - S s)) s := by
    have : HasDerivAt S (∑ j, C j * (η * C j * (-(∑ l, C l * v l s) / τ))) s :=
      HasDerivAt.fun_sum fun j _ ↦ (hv j s).const_mul (C j)
    convert this using 1
    rw [show (∑ j, C j * (η * C j * (-(∑ l, C l * v l s) / τ))) =
        (∑ j, C j ^ 2) * (η * (-(∑ l, C l * v l s) / τ)) by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring]
    simp only [k, S]
    ring
  have hSref : ∀ s, S s = 0 + (S 0 - 0) * Real.exp (-k * s) := fun s ↦ reference_unique hS s
  have hderiv (s : ℝ) : HasDerivAt (v i) (-(η / τ) * C i * S 0 * Real.exp (-k * s)) s := by
    convert hv i s using 1
    rw [show (∑ j, C j * v j s) = S s from rfl, hSref s]
    ring
  by_cases hη : η = 0
  · have hd0 : ∀ s, HasDerivAt (v i) 0 s := fun s ↦ by simpa [hη] using hv i s
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd0 s).differentiableAt)
      (fun s ↦ (hd0 s).deriv) t 0
    simp [k, hη, hc]
  · have hk : k ≠ 0 := mul_ne_zero (div_ne_zero hη hτ.ne') hC.ne'
    have hprim : ∀ s ∈ uIcc 0 t, HasDerivAt
        (fun s ↦ η / τ * C i * S 0 * Real.exp (-k * s) / k)
        (-(η / τ) * C i * S 0 * Real.exp (-k * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun s ↦ -k * s) (-k) s := by
        simpa using (hasDerivAt_id s).const_mul (-k)
      have := (h1.exp.const_mul (η / τ * C i * S 0)).div_const k
      convert this using 1
      field_simp
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ ↦ hderiv s) ((by fun_prop : Continuous fun s ↦
        -(η / τ) * C i * S 0 * Real.exp (-k * s)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim ((by fun_prop : Continuous fun s ↦
        -(η / τ) * C i * S 0 * Real.exp (-k * s)).intervalIntegrable _ _)] at hint
    have hS0 : S 0 = ∑ j, C j * v j 0 := rfl
    rw [← hS0]
    have hkC : η / τ = k / ∑ j, C j ^ 2 := by simp only [k]; field_simp
    simp only [mul_zero, Real.exp_zero] at hint
    rw [hkC] at hint
    field_simp at hint ⊢
    linarith

/-- With equal presences every value difference stays constant in the reference (21). -/
theorem shared_reference_equal {M : ℕ} {η τ c : ℝ} (hτ : 0 < τ) (hc : c ≠ 0) (hM : 0 < M)
    (v : Fin M → ℝ → ℝ)
    (hv : ∀ i s, HasDerivAt (v i) (η * c * (-(∑ j, c * v j s) / τ)) s) (i j : Fin M) (t : ℝ) :
    v i t - v j t = v i 0 - v j 0 := by
  have hC : 0 < ∑ _j : Fin M, c ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  rw [shared_reference hτ (fun _ ↦ c) v hv hC i t, shared_reference hτ (fun _ ↦ c) v hv hC j t]
  ring

/-- Other contents can prevent wear: presences `(1, 1)` and values `(2, −2)` give a zero common
prediction, and neither value is discounted at any time. -/
theorem shared_reference_example {η τ : ℝ} (hτ : 0 < τ) (v : Fin 2 → ℝ → ℝ)
    (hv : ∀ i s, HasDerivAt (v i) (η * 1 * (-(∑ j, 1 * v j s) / τ)) s)
    (h0 : v 0 0 = 2) (h1 : v 1 0 = -2) (i : Fin 2) (t : ℝ) : v i t = v i 0 := by
  have hC : 0 < ∑ _j : Fin 2, (1 : ℝ) ^ 2 := by norm_num
  rw [shared_reference hτ (fun _ ↦ 1) v hv hC i t]
  simp [Fin.sum_univ_two, h0, h1]

/-- With all presences zero the reference values are constant. -/
theorem shared_reference_silent {M : ℕ} {η τ : ℝ} (v : Fin M → ℝ → ℝ)
    (hv : ∀ i s, HasDerivAt (v i) (η * 0 * (-(∑ j, 0 * v j s) / τ)) s) (i : Fin M) (t : ℝ) :
    v i t = v i 0 := by
  have hd0 : ∀ s, HasDerivAt (v i) 0 s := fun s ↦ by simpa using hv i s
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd0 s).differentiableAt) (fun s ↦ (hd0 s).deriv) t 0

end Reference

section RunClocks

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- **(20).** With presence `c(r) = r(λ)` and rate `λ > 0`, the exposure after the origin is at
least `C_i(a)²/(2λ) · (1 − e^{−2λt})`, so `0 < Q < C_i(a)²/(2λ)` is reached by
`t_wear = −log(1 − 2λQ/C_i(a)²)/(2λ)`; a verified floor `C_i ≥ C₋ > 0` instead reaches `Q` by
`Q/C₋²`. -/
theorem exposure_window (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    (hlam : 0 < G.data.rate l) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    mindTrace (G.state a) i l ^ 2 / (2 * G.data.rate l) * (1 - Real.exp (-2 * G.data.rate l * t))
      ≤ ∫ s in (0 : ℝ)..t, mindTrace (G.state (a + s)) i l ^ 2 ∧
    (∀ Q, 0 < Q → 0 < mindTrace (G.state a) i l →
      Q < mindTrace (G.state a) i l ^ 2 / (2 * G.data.rate l) →
      exposureClock (G.data.rate l) (mindTrace (G.state a) i l) Q ≤ t →
      Q ≤ ∫ s in (0 : ℝ)..t, mindTrace (G.state (a + s)) i l ^ 2) ∧
    (∀ Q Cm, 0 < Cm → (∀ s ∈ Icc 0 t, Cm ≤ mindTrace (G.state (a + s)) i l) → Q / Cm ^ 2 ≤ t →
      Q ≤ ∫ s in (0 : ℝ)..t, mindTrace (G.state (a + s)) i l ^ 2) := by
  set lr := G.data.rate l
  set p0 := mindTrace (G.state a) i l
  have hp0 : 0 ≤ p0 := (G.realPath a).property.2 i l
  have hcont : Continuous (fun s ↦ mindTrace (G.state (a + s)) i l ^ 2) :=
    (((continuous_apply _).comp G.state.continuous).comp
      (continuous_const.add continuous_id)).pow 2
  have hlow : p0 ^ 2 / (2 * lr) * (1 - Real.exp (-2 * lr * t)) ≤
      ∫ s in (0 : ℝ)..t, mindTrace (G.state (a + s)) i l ^ 2 := by
    have hlo (s : ℝ) (hs : s ∈ Icc 0 t) :
        p0 ^ 2 * Real.exp (-2 * lr * s) ≤ mindTrace (G.state (a + s)) i l ^ 2 := by
      have htr := trace_window_lower G i l ha hs.1
      have hp : 0 ≤ p0 * Real.exp (-lr * s) := mul_nonneg hp0 (Real.exp_pos _).le
      have he : (p0 * Real.exp (-lr * s)) ^ 2 = p0 ^ 2 * Real.exp (-2 * lr * s) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rw [← he]
      exact pow_le_pow_left₀ hp htr 2
    have hm := intervalIntegral.integral_mono_on (μ := volume) ht
      ((by fun_prop : Continuous (fun s : ℝ ↦ p0 ^ 2 * Real.exp (-2 * lr * s))).intervalIntegrable
        _ _) (hcont.intervalIntegrable _ _) hlo
    rw [exposure_integral hlam] at hm
    convert hm using 1
    ring
  refine ⟨hlow, fun Q hQ hp hup hclock ↦
    (exposureClock_lower hlam hp hQ hup hclock).trans hlow, fun Q Cm hCm hfloor hQt ↦ ?_⟩
  have hm := intervalIntegral.integral_mono_on (μ := volume) ht
    (intervalIntegrable_const (c := Cm ^ 2)) (hcont.intervalIntegrable _ _)
    (fun s hs ↦ pow_le_pow_left₀ hCm.le (hfloor s hs) 2)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
  have : Q ≤ t * Cm ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hQt; linarith
  linarith

/-- A score below the attention bar cannot qualify: the incumbent is not the qualifying winner. -/
theorem wear_cessation (G : PhysicalGlobalData N n T Λ) {i : Fin N} {s : ℝ}
    (hY : G.reads.attention (physicalReadState i (G.realPath s)) < G.reads.attentionBar) :
    ¬ NativeWinner (focusGuard G s) (focusScore G s) i := by
  rintro ⟨hq, -, -⟩
  rw [focusGuard, focus_guard] at hq
  exact absurd (le_min_iff.mp hq).2 (by linarith)

/-- **An ending is not a switch.** From a native selection of `i` at `t`, if `i` won every release
before `t + mρ` and its score has fallen below the bar there, the dwell count is exactly `m`; a
different content is selected at that very release when some content qualifies there, and
otherwise the next event, if any, is strictly later (only cessation). -/
theorem wear_ending (G : PhysicalGlobalData N n T Λ) {k : ℕ} {t : ℝ} {i : Fin N} {m : ℕ}
    (hk : G.event true k = some (t, i)) (hm : 1 ≤ m)
    (hY : G.reads.attention (physicalReadState i (G.realPath (t + m * G.pause true))) <
      G.reads.attentionBar)
    (hprev : ∀ ℓ, 1 ≤ ℓ → ℓ < m → releaseWins G t i ℓ) :
    dwellCount G t i = m ∧
    ((∃ j, 0 ≤ focusGuard G (t + m * G.pause true) j) → ∃ l, l ≠ i ∧
      G.event true (k + m) = some (t + m * G.pause true, l)) ∧
    ((∀ j, focusGuard G (t + m * G.pause true) j < 0) → ∀ s l,
      G.event true (k + m) = some (s, l) → t + m * G.pause true < s) := by
  have hloss : ¬ releaseWins G t i m := wear_cessation G hY
  have hN : dwellCount G t i = m := by
    rcases dwellCount_spec G t i with ⟨_, hw⟩ | ⟨M, hM, hM1, hf, hw⟩
    · exact absurd (hw m hm) hloss
    · rw [hM]
      congr 1
      rcases lt_trichotomy M m with h | h | h
      · exact absurd (hprev M hM1 h) hf
      · exact h
      · exact absurd (hw m hm h) hloss
  obtain ⟨-, -, hsw, hwait⟩ := run_failure G hk hN
  exact ⟨hN, fun hq ↦ (hsw hq).imp fun l hl ↦ ⟨hl.1, hl.2.1⟩, hwait⟩

end RunClocks

end
end MindFormal.A1029AttentionTiming
