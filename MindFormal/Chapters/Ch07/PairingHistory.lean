import MindFormal.Chapters.Ch07.CoupledRecall
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
12.27's steady-pattern comparison: Equation II and D4 solved exactly along a prescribed pairing
history of the admitted mind (paragraph 1's coefficient choices, every part held: constant gain, a
value-independent drive, no native event, the declared input), the carried trace recurrence, the
trained links as composed pair maps, the competing links at the cue, and the complete entering
pool at the matched cue. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

/-! ### A scalar linear integral equation on a segment -/

/-- 12.27, 12.28: on [a,b], a continuous f with f(t)=f(a)+∫_a^t(F−μf) for every t ∈ [a,b], μ and F
integrable, ends at f(b)=e^{−∫_a^bμ}(f(a)+∫_a^b e^{∫_a^sμ}F(s)ds). -/
theorem segment_linear {a b : ℝ} (hab : a ≤ b) (f μ F : ℝ → ℝ) (hf : ContinuousOn f (Icc a b))
    (hμ : IntervalIntegrable μ volume a b) (hF : IntervalIntegrable F volume a b)
    (heq : ∀ t ∈ Icc a b, f t = f a + ∫ w in a..t, (F w - μ w * f w)) :
    f b = Real.exp (-∫ w in a..b, μ w) *
      (f a + ∫ s in a..b, Real.exp (∫ w in a..s, μ w) * F s) := by
  set g : ℝ → ℝ := fun s ↦ f (projIcc a b hab (a + s)) with hgdef
  have hg : Continuous g := hf.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc.comp (continuous_const.add continuous_id)))
    (fun s ↦ (projIcc a b hab (a + s)).2)
  have hgs : ∀ s ∈ Icc 0 (b - a), g s = f (a + s) := by
    intro s hs
    simp only [hgdef]
    rw [projIcc_of_mem hab ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  have hμ' : IntervalIntegrable (fun s ↦ μ (a + s)) volume 0 (b - a) := by
    have := hμ.comp_add_left a
    simpa [add_sub_cancel] using this
  have hF' : IntervalIntegrable (fun s ↦ F (a + s)) volume 0 (b - a) := by
    have := hF.comp_add_left a
    simpa [add_sub_cancel] using this
  have hshift : ∀ (h : ℝ → ℝ) (s : ℝ), ∫ u in (0:ℝ)..s, h (a + u) = ∫ w in a..a + s, h w := by
    intro h s
    have := intervalIntegral.integral_comp_add_left h a (a := 0) (b := s)
    simp only [add_zero] at this
    exact this
  have key := linear_variation (t := b - a) (W0 := f a) (sub_nonneg.2 hab) g (fun _ ↦ 0)
    (fun s ↦ μ (a + s)) (fun s ↦ F (a + s)) hμ' hF' hg continuous_const (by
      intro s hs
      rw [hgs s hs, add_zero]
      rw [heq (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩, ← hshift]
      congr 1
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hs.1] at hu
      rw [hgs u ⟨hu.1, hu.2.trans hs.2⟩])
  simp only [mul_zero, intervalIntegral.integral_zero, sub_zero, add_zero] at key
  rw [hgs (b - a) ⟨sub_nonneg.2 hab, le_rfl⟩, add_sub_cancel] at key
  rw [key, hshift μ (b - a), add_sub_cancel]
  congr 2
  have h2 := hshift (fun w ↦ Real.exp (∫ v in a..w, μ v) * F w) (b - a)
  rw [add_sub_cancel] at h2
  rw [← h2]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  change Real.exp (∫ v in (0:ℝ)..u, μ (a + v)) * F (a + u) =
    Real.exp (∫ v in a..a + u, μ v) * F (a + u)
  rw [hshift μ u]

/-- 12.27, 12.28: the same in the segment's own time: f(a+L) = e^{−∫_0^Lμ(a+w)dw}
(f(a)+∫_0^L e^{∫_0^sμ(a+w)dw}F(a+s)ds), for the equation on [a,a+L]. -/
theorem segment_linear_local {a L : ℝ} (hL : 0 ≤ L) (f μ F : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a (a + L)))
    (hμ : IntervalIntegrable μ volume a (a + L)) (hF : IntervalIntegrable F volume a (a + L))
    (heq : ∀ t ∈ Icc a (a + L), f t = f a + ∫ w in a..t, (F w - μ w * f w)) :
    f (a + L) = Real.exp (-∫ w in (0:ℝ)..L, μ (a + w)) *
      (f a + ∫ s in (0:ℝ)..L, Real.exp (∫ w in (0:ℝ)..s, μ (a + w)) * F (a + s)) := by
  have h := segment_linear (by linarith : a ≤ a + L) f μ F hf hμ hF heq
  have hshift : ∀ (h : ℝ → ℝ) (s : ℝ), ∫ u in (0:ℝ)..s, h (a + u) = ∫ w in a..a + s, h w := by
    intro h s
    have := intervalIntegral.integral_comp_add_left h a (a := 0) (b := s)
    simp only [add_zero] at this
    exact this
  rw [h, hshift μ L]
  congr 2
  rw [← hshift (fun w ↦ Real.exp (∫ v in a..w, μ v) * F w) L]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  change Real.exp (∫ v in a..a + u, μ v) * F (a + u) =
    Real.exp (∫ v in (0:ℝ)..u, μ (a + v)) * F (a + u)
  rw [hshift μ u]

/-! ### One pairing: the trace and the trained link in closed form -/

/-- 12.27 (RC7.2): the entire exponential quotient 𝓔(z,L)=(e^{zL}−1)/z, with 𝓔(0,L)=L. -/
def expQuotient (z L : ℝ) : ℝ := if z = 0 then L else (Real.exp (z * L) - 1) / z

/-- 12.27 (RC7.2): ∫_0^L e^{zs} ds = 𝓔(z,L). -/
theorem integral_exp_mul_eq_expQuotient (z L : ℝ) :
    ∫ s in (0:ℝ)..L, Real.exp (z * s) = expQuotient z L := by
  unfold expQuotient
  split_ifs with hz
  · simp [hz]
  · have h : ∀ s ∈ uIcc (0:ℝ) L,
        HasDerivAt (fun s ↦ Real.exp (z * s) / z) (Real.exp (z * s)) s := by
      intro s _
      have := ((hasDerivAt_id' s).const_mul z).exp.div_const z
      convert this using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring

/-- 12.27 (RC7.2): the exponent of one pairing, A(s)=Γ₀s+Δ(1−e^{−λs}), is the integral of
μ(s)=Γ_pred ρ(s)+Γ_bind along the pairing's trace ρ(s)=x+(r₀−x)e^{−λs}. -/
theorem pair_exponent {lam Gp Gb x r0 : ℝ} (hlam : lam ≠ 0) (s : ℝ) :
    ∫ w in (0:ℝ)..s, (Gp * (x + (r0 - x) * Real.exp (-lam * w)) + Gb) =
      (Gp * x + Gb) * s + Gp * (r0 - x) / lam * (1 - Real.exp (-lam * s)) := by
  have h : ∀ w ∈ uIcc (0:ℝ) s, HasDerivAt
      (fun w ↦ (Gp * x + Gb) * w + Gp * (r0 - x) / lam * (1 - Real.exp (-lam * w)))
      (Gp * (x + (r0 - x) * Real.exp (-lam * w)) + Gb) w := by
    intro w _
    have h1 := ((hasDerivAt_id' w).const_mul (-lam)).exp
    have h2 := ((hasDerivAt_id' w).const_mul (Gp * x + Gb)).add
      (((hasDerivAt_const w (1:ℝ)).sub h1).const_mul (Gp * (r0 - x) / lam))
    convert h2 using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop)
    _ _)]
  simp

/-- 12.27 (RC7.2): one pairing's map of the trained link. Along ρ(s)=x+(r₀−x)e^{−λs}, the linear
equation Ẇ=Γ_inρ−(Γ_predρ+Γ_bind)W from W₀ ends at G W₀+J, G=e^{−Γ₀L−Δ(1−e^{−λL})},
J=W_cap{1−G−Γ_bind GΦ}, Γ₀=Γ_pred x+Γ_bind, Δ=Γ_pred(r₀−x)/λ, W_cap=Γ_in/Γ_pred,
Φ=∫_0^L e^{Γ₀s+Δ(1−e^{−λs})}ds. -/
theorem pair_map {lam L Gp Gb Gin x r0 W0 : ℝ} (hlam : lam ≠ 0) (hGp : Gp ≠ 0) :
    Real.exp (-∫ w in (0:ℝ)..L, (Gp * (x + (r0 - x) * Real.exp (-lam * w)) + Gb)) *
      (W0 + ∫ s in (0:ℝ)..L, Real.exp (∫ w in (0:ℝ)..s,
        (Gp * (x + (r0 - x) * Real.exp (-lam * w)) + Gb)) *
          (Gin * (x + (r0 - x) * Real.exp (-lam * s)))) =
    Real.exp (-(Gp * x + Gb) * L - Gp * (r0 - x) / lam * (1 - Real.exp (-lam * L))) * W0 +
      Gin / Gp * (1 - Real.exp (-(Gp * x + Gb) * L - Gp * (r0 - x) / lam *
        (1 - Real.exp (-lam * L))) - Gb * Real.exp (-(Gp * x + Gb) * L - Gp * (r0 - x) / lam *
        (1 - Real.exp (-lam * L))) * ∫ s in (0:ℝ)..L,
          Real.exp ((Gp * x + Gb) * s + Gp * (r0 - x) / lam * (1 - Real.exp (-lam * s)))) := by
  set A : ℝ → ℝ := fun s ↦ (Gp * x + Gb) * s + Gp * (r0 - x) / lam * (1 - Real.exp (-lam * s))
    with hAdef
  have hA : ∀ s, ∫ w in (0:ℝ)..s, (Gp * (x + (r0 - x) * Real.exp (-lam * w)) + Gb) = A s :=
    fun s ↦ pair_exponent hlam s
  simp only [hA]
  have hA' : ∀ s ∈ uIcc (0:ℝ) L, HasDerivAt (fun s ↦ Real.exp (A s))
      (Real.exp (A s) * (Gp * (x + (r0 - x) * Real.exp (-lam * s)) + Gb)) s := by
    intro s _
    have h1 := ((hasDerivAt_id' s).const_mul (-lam)).exp
    have h2 := (((hasDerivAt_id' s).const_mul (Gp * x + Gb)).add
      (((hasDerivAt_const s (1:ℝ)).sub h1).const_mul (Gp * (r0 - x) / lam))).exp
    convert h2 using 1
    simp only [hAdef, Pi.add_apply, Pi.sub_apply]
    field_simp
    ring
  have hcont : Continuous fun s ↦ Real.exp (A s) := by simp only [hAdef]; fun_prop
  have hint1 : ∫ s in (0:ℝ)..L, Real.exp (A s) * (Gp * (x + (r0 - x) * Real.exp (-lam * s)) + Gb) =
      Real.exp (A L) - Real.exp (A 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hA' (Continuous.intervalIntegrable
      (by simp only [hAdef]; fun_prop) _ _)
  have hA0 : A 0 = 0 := by simp [hAdef]
  have hi1 : IntervalIntegrable (fun s ↦ Real.exp (A s) *
      (Gp * (x + (r0 - x) * Real.exp (-lam * s)) + Gb)) volume 0 L :=
    Continuous.intervalIntegrable (by simp only [hAdef]; fun_prop) _ _
  have hi2 : IntervalIntegrable (fun s ↦ Gb * Real.exp (A s)) volume 0 L :=
    Continuous.intervalIntegrable (by simp only [hAdef]; fun_prop) _ _
  have hsplit : ∫ s in (0:ℝ)..L, Real.exp (A s) * (Gin * (x + (r0 - x) * Real.exp (-lam * s))) =
      Gin / Gp * ((∫ s in (0:ℝ)..L, Real.exp (A s) *
        (Gp * (x + (r0 - x) * Real.exp (-lam * s)) + Gb)) -
          Gb * ∫ s in (0:ℝ)..L, Real.exp (A s)) := by
    rw [← intervalIntegral.integral_const_mul Gb, ← intervalIntegral.integral_sub hi1 hi2,
      ← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    field_simp
    ring
  rw [hint1, hA0, Real.exp_zero] at hsplit
  rw [hsplit]
  have hneg : -(Gp * x + Gb) * L - Gp * (r0 - x) / lam * (1 - Real.exp (-lam * L)) = -A L := by
    simp only [hAdef]; ring
  rw [hneg]
  have hexp : Real.exp (-A L) * Real.exp (A L) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (Gin / Gp) * hexp

/-- 12.27 (RC7.2): Φ=∫_0^L e^{Γ₀s+Δ(1−e^{−λs})}ds is the absolutely convergent series
e^{Δ}Σ_h(−Δ)^h/h!·𝓔(Γ₀−hλ,L). -/
theorem phi_series (Γ0 Δ lam L : ℝ) (hlam : 0 ≤ lam) (hL : 0 ≤ L) :
    HasSum (fun h : ℕ ↦ Real.exp Δ * ((-Δ) ^ h / h.factorial) * expQuotient (Γ0 - h * lam) L)
      (∫ s in (0:ℝ)..L, Real.exp (Γ0 * s + Δ * (1 - Real.exp (-lam * s)))) := by
  have hser : ∀ s, HasSum (fun h : ℕ ↦ Real.exp Δ * ((-Δ) ^ h / h.factorial) *
      Real.exp ((Γ0 - h * lam) * s)) (Real.exp (Γ0 * s + Δ * (1 - Real.exp (-lam * s)))) := by
    intro s
    have h0 := NormedSpace.expSeries_div_hasSum_exp (-Δ * Real.exp (-lam * s))
    rw [← congrFun Real.exp_eq_exp_ℝ] at h0
    have h1 := h0.mul_left (Real.exp Δ * Real.exp (Γ0 * s))
    convert h1 using 1
    · funext h
      rw [mul_pow, ← Real.exp_nat_mul]
      have : Real.exp ((Γ0 - h * lam) * s) = Real.exp (Γ0 * s) * Real.exp (h * (-lam * s)) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; ring
    · rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := L)
    (F := fun (h : ℕ) s ↦ Real.exp Δ * ((-Δ) ^ h / h.factorial) * Real.exp ((Γ0 - h * lam) * s))
    (f := fun s ↦ Real.exp (Γ0 * s + Δ * (1 - Real.exp (-lam * s))))
    (fun h _ ↦ Real.exp Δ * (|Δ| ^ h / h.factorial) * Real.exp (|Γ0| * L))
    (fun h ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun h ↦ Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hL] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, Real.abs_exp,
        Real.abs_exp, Nat.abs_cast]
      have hle : (Γ0 - h * lam) * s ≤ |Γ0| * L := by
        have h1 : (h : ℝ) * lam * s ≥ 0 := by
          have := hs.1.le; positivity
        have h2 : Γ0 * s ≤ |Γ0| * L := by
          calc Γ0 * s ≤ |Γ0| * s := by nlinarith [le_abs_self Γ0, hs.1.le]
            _ ≤ |Γ0| * L := by nlinarith [abs_nonneg Γ0, hs.2]
        nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (by positivity))
    (Eventually.of_forall fun s _ ↦ by
      have := (Real.summable_pow_div_factorial |Δ|).mul_left (Real.exp Δ)
      exact (this.mul_right (Real.exp (|Γ0| * L))))
    intervalIntegrable_const
    (Eventually.of_forall fun s _ ↦ hser s)
  convert hmain using 1
  funext h
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_eq_expQuotient]

/-- 12.27 (RC7.2): one pairing's contraction G=e^{−Γ₀L−Δ(1−e^{−λL})}, Γ₀=Γ_pred x+Γ_bind,
Δ=Γ_pred(r₀−x)/λ, r₀ the entering trace. -/
def pairG (lam Gp Gb x L r0 : ℝ) : ℝ :=
  Real.exp (-(Gp * x + Gb) * L - Gp * (r0 - x) / lam * (1 - Real.exp (-lam * L)))

/-- 12.27 (RC7.2): Φ=∫_0^L e^{Γ₀s+Δ(1−e^{−λs})}ds. -/
def pairPhi (lam Gp Gb x L r0 : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..L, Real.exp ((Gp * x + Gb) * s + Gp * (r0 - x) / lam * (1 - Real.exp (-lam * s)))

/-- 12.27 (RC7.2): one pairing's increment J=W_cap{1−G−Γ_bind GΦ}, W_cap=Γ_in/Γ_pred. -/
def pairJ (lam Gp Gb Gin x L r0 : ℝ) : ℝ :=
  Gin / Gp * (1 - pairG lam Gp Gb x L r0 - Gb * pairG lam Gp Gb x L r0 * pairPhi lam Gp Gb x L r0)

/-- 12.27 (RC7.1): the trace entering pairing k (from k=0),
r_in=x(1−γ_pair)γ_gap(1−γ_cycle^k)/(1−γ_cycle), γ_cycle=γ_pairγ_gap. -/
def pairRin (x γp γg : ℝ) (k : ℕ) : ℝ := x * (1 - γp) * γg * (1 - (γp * γg) ^ k) / (1 - γp * γg)

/-- 12.27 (RC7.1): the trace leaving pairing k, r_end=x(1−γ_pair)(1−γ_cycle^{k+1})/(1−γ_cycle). -/
def pairRend (x γp γg : ℝ) (k : ℕ) : ℝ := x * (1 - γp) * (1 - (γp * γg) ^ (k + 1)) / (1 - γp * γg)

/-- 12.27 (RC7.1): the trace after N pairings, r_end^{(N)}=x(1−γ_pair)(1−γ_cycle^N)/(1−γ_cycle),
zero for N=0. -/
def pairRtest (x γp γg : ℝ) (N : ℕ) : ℝ := x * (1 - γp) * (1 - (γp * γg) ^ N) / (1 - γp * γg)

/-- 12.27 (RC7.3): the accumulated presence of the N pairings,
J_r=xNL+(1−γ_pair)/λ·[r_in^{(∞)}{N−(1−γ_cycle^N)/(1−γ_cycle)}−Nx],
r_in^{(∞)}=x(1−γ_pair)γ_gap/(1−γ_cycle). -/
def pairJr (x γp γg lam L : ℝ) (N : ℕ) : ℝ :=
  x * N * L + (1 - γp) / lam * (x * (1 - γp) * γg / (1 - γp * γg) *
    (N - (1 - (γp * γg) ^ N) / (1 - γp * γg)) - N * x)

theorem pairJr_eq_sum {x γp γg lam L : ℝ} (h : 1 - γp * γg ≠ 0) (N : ℕ) :
    pairJr x γp γg lam L N =
      ∑ k ∈ Finset.range N, (x * L + (pairRin x γp γg k - x) * (1 - γp) / lam) := by
  have hg : γp * γg - 1 ≠ 0 := fun h' ↦ h (by linarith)
  have hne : γp * γg ≠ 1 := fun h' ↦ hg (by rw [h']; ring)
  have hgeom := geom_sum_eq hne N
  have e1 : ∀ k : ℕ, x * L + (pairRin x γp γg k - x) * (1 - γp) / lam =
      (x * L + (1 - γp) / lam * (x * (1 - γp) * γg / (1 - γp * γg) - x)) -
        (1 - γp) / lam * (x * (1 - γp) * γg / (1 - γp * γg)) * (γp * γg) ^ k := by
    intro k; unfold pairRin; field_simp; ring
  rw [Finset.sum_congr rfl (fun k _ ↦ e1 k), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, hgeom]
  unfold pairJr
  field_simp
  ring

/-- 12.27 (RC7.2): the composed pair maps from zero, W=Σ_{j<m}J_j∏_{j<h<m}G_h. -/
def pairCompose (G Jv : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, Jv j * ∏ h ∈ Finset.Ico (j + 1) m, G h

theorem pairCompose_zero (G Jv : ℕ → ℝ) : pairCompose G Jv 0 = 0 := by simp [pairCompose]

theorem pairCompose_succ (G Jv : ℕ → ℝ) (m : ℕ) :
    pairCompose G Jv (m + 1) = G m * pairCompose G Jv m + Jv m := by
  unfold pairCompose
  rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.prod_Ico_succ_top (by simpa using Finset.mem_range.1 hj)]
  ring

theorem pairRin_zero (x γp γg : ℝ) : pairRin x γp γg 0 = 0 := by simp [pairRin]

theorem pairRend_eq {x γp γg : ℝ} (h : 1 - γp * γg ≠ 0) (k : ℕ) :
    pairRend x γp γg k = x + (pairRin x γp γg k - x) * γp := by
  unfold pairRend pairRin
  field_simp
  ring

theorem pairRin_succ {x γp γg : ℝ} (h : 1 - γp * γg ≠ 0) (k : ℕ) :
    pairRin x γp γg (k + 1) = pairRend x γp γg k * γg := by
  unfold pairRend pairRin
  field_simp

/-! ### The pairing schedule and the held-pattern comparison -/

/-- 12.27 paragraph 1: N pairings of length L, consecutive pairings separated by a gap ℓ, a final
delay d after the last, the paired activity x>0 and the paired drive e. -/
structure PairingSchedule where
  count : ℕ
  L : ℝ
  gap : ℝ
  delay : ℝ
  x : ℝ
  e : ℝ
  L_pos : 0 < L
  gap_nonneg : 0 ≤ gap
  delay_nonneg : 0 ≤ delay
  x_pos : 0 < x
  e_pos : 0 < e

namespace PairingSchedule

/-- 12.27: the k-th pairing (from k=0) starts at k(L+ℓ). -/
def start (P : PairingSchedule) (k : ℕ) : ℝ := k * (P.L + P.gap)

/-- 12.27: a time inside some pairing [k(L+ℓ),k(L+ℓ)+L), k<N. -/
def Paired (P : PairingSchedule) (t : ℝ) : Prop :=
  ∃ k, k < P.count ∧ P.start k ≤ t ∧ t < P.start k + P.L

/-- 12.27: the test entry, H_prep=NL+(N−1)ℓ+d for N ≥ 1 and d for N=0. -/
def prep (P : PairingSchedule) : ℝ :=
  if P.count = 0 then P.delay else P.start (P.count - 1) + P.L + P.delay

theorem start_mono (P : PairingSchedule) {k m : ℕ} (h : k ≤ m) : P.start k ≤ P.start m := by
  unfold start
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith [P.L_pos, P.gap_nonneg])

theorem start_succ (P : PairingSchedule) (k : ℕ) : P.start (k + 1) = P.start k + P.L + P.gap := by
  unfold start; push_cast; ring

theorem start_nonneg (P : PairingSchedule) (k : ℕ) : 0 ≤ P.start k := by
  unfold start; have := P.L_pos; have := P.gap_nonneg; positivity

theorem paired_of_window (P : PairingSchedule) {k : ℕ} (hk : k < P.count) {t : ℝ}
    (h1 : P.start k ≤ t) (h2 : t < P.start k + P.L) : P.Paired t := ⟨k, hk, h1, h2⟩

/-- 12.27: between the end of pairing k and the start of pairing k+1, no pairing is on. -/
theorem not_paired_of_gap (P : PairingSchedule) {k : ℕ} {t : ℝ} (h1 : P.start k + P.L ≤ t)
    (h2 : t < P.start (k + 1)) : ¬ P.Paired t := by
  rintro ⟨m, _, hm1, hm2⟩
  rcases le_or_gt m k with hmk | hmk
  · have := P.start_mono hmk; linarith
  · have := P.start_mono (show k + 1 ≤ m from hmk); linarith

/-- 12.27: after the end of the last pairing no pairing is on. -/
theorem not_paired_after (P : PairingSchedule) {t : ℝ} (hN : 0 < P.count)
    (h1 : P.start (P.count - 1) + P.L ≤ t) : ¬ P.Paired t := by
  rintro ⟨m, hm, hm1, hm2⟩
  have := P.start_mono (show m ≤ P.count - 1 by omega); linarith

end PairingSchedule

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

/-- 12.27 paragraph 1: the prescribed activity, x on the cue c₀ and its partner i₀ inside each
pairing and zero otherwise; every other content zero throughout. -/
def pairActivity (c0 i0 : Fin N) (P : PairingSchedule) (t : ℝ) (i : Fin N) : ℝ :=
  if (i = c0 ∨ i = i0) ∧ P.Paired t then P.x else 0

/-- 12.27 paragraph 1: the declared input, e on c₀ and i₀ inside each pairing, zero otherwise. -/
def pairInput (c0 i0 : Fin N) (P : PairingSchedule) (t : ℝ) (i : Fin N) : ℝ :=
  if (i = c0 ∨ i = i0) ∧ P.Paired t then P.e else 0

/-- 12.27 paragraphs 1–2: the steady-pattern comparison of the admitted instance I. Its
activities are the prescribed pattern, not a solution of I; its relations and traces solve II
and D4 exactly along them (both writers, every trace carried, none reset), with the declared
input (acts held: the world is the schedule) and no native pulse (attention held), from zero
traces, zero links among c₀,i₀, zero links into i₀ and from every sender other than c₀, and the
competitors' brought links W⁰_{jc₀} ≥ 0. -/
structure PairingComparison (I : EquationInstance N n T Λ J) (c0 i0 : Fin N)
    (P : PairingSchedule) where
  path : ℝ → MindState (Fin N) n T Λ
  input : ℝ → Fin N → ℝ
  mode : ℝ → Fin N → ℝ
  acts_held : ∀ t, input t = pairInput c0 i0 P t
  attention_held : ∀ t, mode t = 0
  activity : ∀ t i, mindActivity (path t) i = pairActivity c0 i0 P t i
  relation_continuous : ∀ i j, ContinuousOn (fun t ↦ mindRelation (path t) i j) (Ici 0)
  trace_continuous : ∀ i l, ContinuousOn (fun t ↦ mindTrace (path t) i l) (Ici 0)
  relation_integrable : ∀ t, 0 ≤ t → ∀ i j, IntervalIntegrable
    (fun w ↦ assembledDrift I.drift (input w) (mode w) (path w) (.inl (i, j))) volume 0 t
  trace_integrable : ∀ t, 0 ≤ t → ∀ i l, IntervalIntegrable
    (fun w ↦ assembledDrift I.drift (input w) (mode w) (path w) (.inr (.inr (.inr (i, l)))))
      volume 0 t
  relation : ∀ t, 0 ≤ t → ∀ i j, mindRelation (path t) i j = mindRelation (path 0) i j +
    ∫ w in (0:ℝ)..t, assembledDrift I.drift (input w) (mode w) (path w) (.inl (i, j))
  trace : ∀ t, 0 ≤ t → ∀ i l, mindTrace (path t) i l = mindTrace (path 0) i l +
    ∫ w in (0:ℝ)..t, assembledDrift I.drift (input w) (mode w) (path w) (.inr (.inr (.inr (i, l))))
  trace_start : ∀ i l, mindTrace (path 0) i l = 0
  link_start : ∀ a k, ¬ (a ≠ c0 ∧ a ≠ i0 ∧ k = c0) → mindRelation (path 0) a k = 0
  brought_nonneg : ∀ a, a ≠ c0 → a ≠ i0 → 0 ≤ mindRelation (path 0) a c0

/-- 12.27, 12.28: two integrands equal on [a,b) have the same integral over [a,b]. -/
theorem integral_congr_Ico {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ico a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton b).ae_notMem volume] with x hx hxI
  rw [uIoc_of_le hab] at hxI
  exact h x ⟨hxI.1.le, lt_of_le_of_ne hxI.2 (by simpa using hx)⟩

/-- 12.27: ∫_0^s e^{λu}λv du = v(e^{λs}−1). -/
theorem integral_exp_mul_rate (lam v s : ℝ) :
    ∫ u in (0:ℝ)..s, Real.exp (∫ _ in (0:ℝ)..u, lam) * (lam * v) =
      v * (Real.exp (lam * s) - 1) := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_mul_const]
  have := integral_exp_mul_eq_expQuotient lam s
  simp only [mul_comm _ lam] at this ⊢
  rw [this]
  unfold expQuotient
  split_ifs with h
  · simp [h]
  · field_simp

namespace PairingComparison

variable {I : EquationInstance N n T Λ J} {c0 i0 : Fin N} {P : PairingSchedule}

/-- 12.27: the comparison's relation and trace equations restart at any a ≥ 0. -/
theorem relation_segment (C : PairingComparison I c0 i0 P) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (i j : Fin N) : mindRelation (C.path t) i j = mindRelation (C.path a) i j +
      ∫ w in a..t, assembledDrift I.drift (C.input w) (C.mode w) (C.path w) (.inl (i, j)) := by
  have ht := C.relation_integrable t (ha.trans hat) i j
  rw [C.relation t (ha.trans hat), C.relation a ha, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals
      (ht.mono_set (by
        rw [uIcc_of_le ha, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc le_rfl hat))
      (ht.mono_set (by
        rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc ha le_rfl))]

theorem trace_segment (C : PairingComparison I c0 i0 P) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (i : Fin N) (l : Λ) : mindTrace (C.path t) i l = mindTrace (C.path a) i l +
      ∫ w in a..t, assembledDrift I.drift (C.input w) (C.mode w) (C.path w)
        (.inr (.inr (.inr (i, l)))) := by
  have ht := C.trace_integrable t (ha.trans hat) i l
  rw [C.trace t (ha.trans hat), C.trace a ha, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals
      (ht.mono_set (by
        rw [uIcc_of_le ha, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc le_rfl hat))
      (ht.mono_set (by
        rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc ha le_rfl))]

/-- 12.27: D4 along the comparison is λ_l(x_i−r_il) with the prescribed activity. -/
theorem trace_drift (C : PairingComparison I c0 i0 P) (w : ℝ) (i : Fin N) (l : Λ) :
    assembledDrift I.drift (C.input w) (C.mode w) (C.path w) (.inr (.inr (.inr (i, l)))) =
      I.rate l * (pairActivity c0 i0 P w i - mindTrace (C.path w) i l) := by
  simp only [assembledDrift, Sum.elim_inr, C.activity]
  rfl

/-- 12.27 (RC7.1): on a segment [a,a+s] on which content i's prescribed activity is the constant v,
its trace at rate λ_l relaxes to v: r(a+s)=v+(r(a)−v)e^{−λ_l s}. -/
theorem trace_relax (C : PairingComparison I c0 i0 P) {a s v : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (i : Fin N) (l : Λ) (hv : ∀ w ∈ Ico a (a + s), pairActivity c0 i0 P w i = v) :
    mindTrace (C.path (a + s)) i l =
      v + (mindTrace (C.path a) i l - v) * Real.exp (-I.rate l * s) := by
  have key := segment_linear_local hs (fun t ↦ mindTrace (C.path t) i l) (fun _ ↦ I.rate l)
    (fun _ ↦ I.rate l * v)
    ((C.trace_continuous i l).mono fun t ht ↦ (ha.trans ht.1 : (0:ℝ) ≤ t))
    intervalIntegrable_const intervalIntegrable_const (by
      intro t ht
      rw [C.trace_segment ha ht.1 i l]
      congr 1
      refine integral_congr_Ico ht.1 fun w hw ↦ ?_
      rw [trace_drift, hv w ⟨hw.1, hw.2.trans_le ht.2⟩]
      ring)
  rw [key, integral_exp_mul_rate]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hexp : Real.exp (-(s * I.rate l)) * Real.exp (I.rate l * s) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  rw [show -I.rate l * s = -(s * I.rate l) by ring]
  linear_combination v * hexp

end PairingComparison

omit [Fintype Λ] in
/-- 12.27: only the cue and its partner are active, so a row's prediction Σ_lW_lx_l is
x(W_{c₀}+W_{i₀}) inside a pairing and zero outside. -/
theorem sum_pairActivity {c0 i0 : Fin N} (hci : c0 ≠ i0) (P : PairingSchedule) (W : Fin N → ℝ)
    (t : ℝ) : ∑ l, W l * pairActivity c0 i0 P t l =
      if P.Paired t then P.x * (W c0 + W i0) else 0 := by
  by_cases hp : P.Paired t
  · have h : ∀ l, W l * pairActivity c0 i0 P t l =
        if l ∈ ({c0, i0} : Finset (Fin N)) then W l * P.x else 0 := by
      intro l
      by_cases h : l = c0 ∨ l = i0 <;> simp [pairActivity, h, hp]
    rw [Finset.sum_congr rfl (fun l _ ↦ h l), Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_pair hci]
    simp only [hp, ↓reduceIte]
    ring
  · simp [pairActivity, hp]

namespace PairingComparison

variable {I : EquationInstance N n T Λ J} {c0 i0 : Fin N} {P : PairingSchedule}

/-- 12.27 (RC7.1): II along the comparison, with paragraph 1's held gain M, value-independent drive
D=u+q and presence c(r)=r(λ₀): M[(1−β)r_b(e_a−Σ_lW_alx_l)+βx_a(r_b−W_ab)]. -/
theorem relation_drift (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ}
    (gain_held : ∀ z, I.gain z = M) (value_held : ∀ u q v, I.drive u q v = u + q)
    (hc : ∀ r, I.presence r = r l0) (w : ℝ) (a b : Fin N) :
    assembledDrift I.drift (C.input w) (C.mode w) (C.path w) (.inl (a, b)) =
      M * ((1 - I.β) * mindTrace (C.path w) b l0 * (pairInput c0 i0 P w a -
        ∑ l, mindRelation (C.path w) a l * pairActivity c0 i0 P w l) +
        I.β * pairActivity c0 i0 P w a *
          (mindTrace (C.path w) b l0 - mindRelation (C.path w) a b)) := by
  rw [relation_drift_eq]
  simp only [currentGain, structuralBracket]
  change I.gain _ * ((1 - I.β) * I.presence (mindTrace (C.path w) b) *
      (I.drive (C.input w a) (C.mode w a) (mindValue (C.path w) a) -
        ∑ l, mindRelation (C.path w) a l * mindActivity (C.path w) l) +
      I.β * mindActivity (C.path w) a * (I.presence (mindTrace (C.path w) b) -
        mindRelation (C.path w) a b)) = _
  rw [gain_held, value_held, hc, C.acts_held, C.attention_held]
  simp only [C.activity, Pi.zero_apply, add_zero]

/-- 12.27: outside every pairing the input and every activity are zero, so every relation drift
vanishes although the traces persist. -/
theorem relation_drift_unpaired (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ} (hci : c0 ≠ i0)
    (gain_held : ∀ z, I.gain z = M) (value_held : ∀ u q v, I.drive u q v = u + q)
    (hc : ∀ r, I.presence r = r l0) {w : ℝ} (hw : ¬ P.Paired w) (a b : Fin N) :
    assembledDrift I.drift (C.input w) (C.mode w) (C.path w) (.inl (a, b)) = 0 := by
  rw [C.relation_drift gain_held value_held hc, sum_pairActivity hci]
  simp [pairActivity, pairInput, hw]

/-- 12.27: across a stretch with no pairing every link keeps its value. -/
theorem relation_const (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ} (hci : c0 ≠ i0)
    (gain_held : ∀ z, I.gain z = M) (value_held : ∀ u q v, I.drive u q v = u + q)
    (hc : ∀ r, I.presence r = r l0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hw : ∀ w ∈ Ico a b, ¬ P.Paired w) (i j : Fin N) :
    mindRelation (C.path b) i j = mindRelation (C.path a) i j := by
  rw [C.relation_segment ha hab, integral_congr_Ico hab (g := fun _ ↦ 0)
    (fun w hw' ↦ C.relation_drift_unpaired hci gain_held value_held hc (hw w hw') i j)]
  simp

end PairingComparison

namespace PairingComparison

variable {I : EquationInstance N n T Λ J} {c0 i0 : Fin N} {P : PairingSchedule}

/-- 12.27 (RC7.1): inside pairing k<N the cue's and the partner's traces relax towards x:
r(w)=x+(r₀−x)e^{−λ_l(w−a)} for w ∈ [a,a+L], a=k(L+ℓ). -/
theorem pair_trace (C : PairingComparison I c0 i0 P) {k : ℕ} (hk : k < P.count) {b : Fin N}
    (hb : b = c0 ∨ b = i0) (l : Λ) {w : ℝ} (hw : w ∈ Icc (P.start k) (P.start k + P.L)) :
    mindTrace (C.path w) b l = P.x + (mindTrace (C.path (P.start k)) b l - P.x) *
      Real.exp (-I.rate l * (w - P.start k)) := by
  have h := C.trace_relax (P.start_nonneg k) (sub_nonneg.2 hw.1) b l (v := P.x) (by
    intro w' hw'
    have : P.Paired w' := P.paired_of_window hk hw'.1 (by linarith [hw'.2, hw.2])
    simp [pairActivity, hb, this])
  rwa [add_sub_cancel] at h

/-- 12.27 (RC7.2): one pairing k<N. Entering with the cue's and the partner's traces at λ₀ both r₀
and the four links among them all w₀, the four links leave it all G w₀+J, with
Γ_pred=2M(1−β)x, Γ_bind=Mβx, Γ_in=M{(1−β)e+βx}: both writers, the trace carried. -/
theorem pairing_step (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ} (hci : c0 ≠ i0)
    (gain_held : ∀ z, I.gain z = M) (value_held : ∀ u q v, I.drive u q v = u + q)
    (hc : ∀ r, I.presence r = r l0) (hlam : I.rate l0 ≠ 0) (hGp : 2 * M * (1 - I.β) * P.x ≠ 0)
    {k : ℕ} (hk : k < P.count) {r0 w0 : ℝ}
    (hr : ∀ b, (b = c0 ∨ b = i0) → mindTrace (C.path (P.start k)) b l0 = r0)
    (hw : ∀ a b, (a = c0 ∨ a = i0) → (b = c0 ∨ b = i0) →
      mindRelation (C.path (P.start k)) a b = w0) (a b : Fin N) (ha : a = c0 ∨ a = i0)
    (hb : b = c0 ∨ b = i0) :
    mindRelation (C.path (P.start k + P.L)) a b =
      pairG (I.rate l0) (2 * M * (1 - I.β) * P.x) (M * I.β * P.x) P.x P.L r0 * w0 +
      pairJ (I.rate l0) (2 * M * (1 - I.β) * P.x) (M * I.β * P.x)
        (M * ((1 - I.β) * P.e + I.β * P.x)) P.x P.L r0 := by
  set a0 := P.start k with ha0
  have ha00 : 0 ≤ a0 := P.start_nonneg k
  have hL := P.L_pos
  set lam := I.rate l0
  set ρ : ℝ → ℝ := fun w ↦ P.x + (r0 - P.x) * Real.exp (-lam * (w - a0)) with hρ
  have htr : ∀ b', (b' = c0 ∨ b' = i0) → ∀ w ∈ Icc a0 (a0 + P.L),
      mindTrace (C.path w) b' l0 = ρ w := by
    intro b' hb' w hw
    rw [C.pair_trace hk hb' l0 hw, hr b' hb']
  have hpair : ∀ w ∈ Ico a0 (a0 + P.L), P.Paired w := fun w hw ↦ P.paired_of_window hk hw.1 hw.2
  -- the drift of a trained link inside the pairing
  have hdrift : ∀ r b', (r = c0 ∨ r = i0) → (b' = c0 ∨ b' = i0) → ∀ w ∈ Ico a0 (a0 + P.L),
      assembledDrift I.drift (C.input w) (C.mode w) (C.path w) (.inl (r, b')) =
        M * ((1 - I.β) * ρ w * (P.e - P.x * (mindRelation (C.path w) r c0 +
          mindRelation (C.path w) r i0)) + I.β * P.x * (ρ w - mindRelation (C.path w) r b')) := by
    intro r b' hr' hb' w hw
    rw [C.relation_drift gain_held value_held hc, sum_pairActivity hci,
      htr b' hb' w ⟨hw.1, hw.2.le⟩]
    simp [pairActivity, pairInput, hr', hpair w hw]
  -- the two links of each trained row stay equal
  have hsame : ∀ r, (r = c0 ∨ r = i0) → ∀ t ∈ Icc a0 (a0 + P.L),
      mindRelation (C.path t) r c0 = mindRelation (C.path t) r i0 := by
    intro r hr' t ht
    have hD := segment_linear ht.1
      (fun t ↦ mindRelation (C.path t) r c0 - mindRelation (C.path t) r i0)
      (fun _ ↦ M * I.β * P.x) (fun _ ↦ 0)
      (((C.relation_continuous r c0).sub (C.relation_continuous r i0)).mono
        fun t' ht' ↦ (ha00.trans ht'.1 : (0:ℝ) ≤ t'))
      intervalIntegrable_const intervalIntegrable_const (by
        intro t' ht'
        have h1 := C.relation_segment ha00 ht'.1 r c0
        have h2 := C.relation_segment ha00 ht'.1 r i0
        have hi : ∀ j, IntervalIntegrable (fun w ↦ assembledDrift I.drift (C.input w) (C.mode w)
            (C.path w) (.inl (r, j))) volume a0 t' := fun j ↦
          (C.relation_integrable t' (ha00.trans ht'.1) r j).mono_set (by
            rw [uIcc_of_le ht'.1, uIcc_of_le (ha00.trans ht'.1)]
            exact Icc_subset_Icc ha00 le_rfl)
        rw [h1, h2]
        have h3 : (∫ w in a0..t', assembledDrift I.drift (C.input w) (C.mode w) (C.path w)
            (.inl (r, c0))) - (∫ w in a0..t', assembledDrift I.drift (C.input w) (C.mode w)
            (C.path w) (.inl (r, i0))) = ∫ w in a0..t', ((0:ℝ) - M * I.β * P.x *
              (mindRelation (C.path w) r c0 - mindRelation (C.path w) r i0)) := by
          rw [← intervalIntegral.integral_sub (hi c0) (hi i0)]
          refine integral_congr_Ico ht'.1 fun w hw ↦ ?_
          have hw' : w ∈ Ico a0 (a0 + P.L) := ⟨hw.1, hw.2.trans_le (ht'.2.trans ht.2)⟩
          rw [hdrift r c0 hr' (Or.inl rfl) w hw', hdrift r i0 hr' (Or.inr rfl) w hw']
          ring
        linear_combination h3)
    have h0 : mindRelation (C.path a0) r c0 - mindRelation (C.path a0) r i0 = 0 := by
      rw [hw r c0 hr' (Or.inl rfl), hw r i0 hr' (Or.inr rfl), sub_self]
    simp only [h0, mul_zero, intervalIntegral.integral_zero, add_zero] at hD
    linarith
  -- the scalar equation of each trained row
  have hrow : ∀ r, (r = c0 ∨ r = i0) → mindRelation (C.path (a0 + P.L)) r c0 =
      pairG lam (2 * M * (1 - I.β) * P.x) (M * I.β * P.x) P.x P.L r0 * w0 +
      pairJ lam (2 * M * (1 - I.β) * P.x) (M * I.β * P.x)
        (M * ((1 - I.β) * P.e + I.β * P.x)) P.x P.L r0 := by
    intro r hr'
    have key := segment_linear_local P.L_pos.le (fun t ↦ mindRelation (C.path t) r c0)
      (fun t ↦ 2 * M * (1 - I.β) * P.x * ρ t + M * I.β * P.x)
      (fun t ↦ M * ((1 - I.β) * P.e + I.β * P.x) * ρ t)
      ((C.relation_continuous r c0).mono fun t' ht' ↦ (ha00.trans ht'.1 : (0:ℝ) ≤ t'))
      (Continuous.intervalIntegrable (by simp only [hρ]; fun_prop) _ _)
      (Continuous.intervalIntegrable (by simp only [hρ]; fun_prop) _ _) (by
        intro t ht
        rw [C.relation_segment ha00 ht.1 r c0]
        congr 1
        refine integral_congr_Ico ht.1 fun w hw ↦ ?_
        have hw' : w ∈ Ico a0 (a0 + P.L) := ⟨hw.1, hw.2.trans_le ht.2⟩
        rw [hdrift r c0 hr' (Or.inl rfl) w hw', ← hsame r hr' w ⟨hw'.1, hw'.2.le⟩]
        ring)
    have hloc : ∀ w : ℝ, ρ (a0 + w) = P.x + (r0 - P.x) * Real.exp (-lam * w) := by
      intro w; simp only [hρ, add_sub_cancel_left]
    simp only [hloc] at key
    rw [key, hw r c0 hr' (Or.inl rfl)]
    have := pair_map (L := P.L) (W0 := w0) (Gin := M * ((1 - I.β) * P.e + I.β * P.x))
      (Gb := M * I.β * P.x) (x := P.x) (r0 := r0) hlam hGp
    exact this
  rcases hb with rfl | rfl
  · exact hrow a ha
  · rw [← hsame a ha (a0 + P.L) ⟨by linarith, le_rfl⟩]; exact hrow a ha

end PairingComparison

namespace PairingComparison

variable {I : EquationInstance N n T Λ J} {c0 i0 : Fin N} {P : PairingSchedule}

/-- 12.27 (RC7.1)–(RC7.2): the history. Entering each pairing k<N the cue's and the partner's traces
at λ₀ are r_in(k) and the four links among them all equal the composed pair maps of the earlier
pairings; gaps keep every link and decay every trace. -/
theorem history_entering (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ} (hci : c0 ≠ i0)
    (gain_held : ∀ z, I.gain z = M) (value_held : ∀ u q v, I.drive u q v = u + q)
    (hc : ∀ r, I.presence r = r l0) (hlam : I.rate l0 ≠ 0) (hGp : 2 * M * (1 - I.β) * P.x ≠ 0)
    (hcyc : 1 - Real.exp (-I.rate l0 * P.L) * Real.exp (-I.rate l0 * P.gap) ≠ 0) :
    ∀ k, k < P.count →
      (∀ b, (b = c0 ∨ b = i0) → mindTrace (C.path (P.start k)) b l0 =
        pairRin P.x (Real.exp (-I.rate l0 * P.L)) (Real.exp (-I.rate l0 * P.gap)) k) ∧
      (∀ a b, (a = c0 ∨ a = i0) → (b = c0 ∨ b = i0) → mindRelation (C.path (P.start k)) a b =
        pairCompose (fun h ↦ pairG (I.rate l0) (2 * M * (1 - I.β) * P.x) (M * I.β * P.x) P.x P.L
            (pairRin P.x (Real.exp (-I.rate l0 * P.L)) (Real.exp (-I.rate l0 * P.gap)) h))
          (fun h ↦ pairJ (I.rate l0) (2 * M * (1 - I.β) * P.x) (M * I.β * P.x)
            (M * ((1 - I.β) * P.e + I.β * P.x)) P.x P.L
            (pairRin P.x (Real.exp (-I.rate l0 * P.L)) (Real.exp (-I.rate l0 * P.gap)) h)) k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun b _ ↦ ?_, fun a b ha _ ↦ ?_⟩
    · simp only [PairingSchedule.start, Nat.cast_zero, zero_mul, pairRin_zero]
      exact C.trace_start b l0
    · simp only [PairingSchedule.start, Nat.cast_zero, zero_mul, pairCompose_zero]
      exact C.link_start a b (by rintro ⟨h1, h2, _⟩; rcases ha with rfl | rfl <;> simp_all)
  | succ k ih =>
    intro hk1
    have hk : k < P.count := by omega
    obtain ⟨htr, hW⟩ := ih hk
    set γp := Real.exp (-I.rate l0 * P.L)
    set γg := Real.exp (-I.rate l0 * P.gap)
    have hend : P.start k ≤ P.start k + P.L := by linarith [P.L_pos]
    have hsucc := P.start_succ k
    have hgap : ∀ w ∈ Ico (P.start k + P.L) (P.start (k + 1)), ¬ P.Paired w :=
      fun w hw ↦ P.not_paired_of_gap hw.1 hw.2
    have h0 : 0 ≤ P.start k + P.L := by linarith [P.start_nonneg k, P.L_pos]
    refine ⟨fun b hb ↦ ?_, fun a b ha hb ↦ ?_⟩
    · -- the trace at the end of pairing k, then the gap's decay
      have h1 := C.pair_trace hk hb l0 (w := P.start k + P.L) ⟨hend, le_rfl⟩
      have h2 := C.trace_relax h0 P.gap_nonneg b l0 (v := 0) (by
        intro w hw
        have : ¬ P.Paired w := hgap w ⟨hw.1, by rw [hsucc]; exact hw.2⟩
        simp [pairActivity, this])
      rw [hsucc, h2, h1, htr b hb, add_sub_cancel_left, pairRin_succ hcyc,
        pairRend_eq hcyc]
      ring
    · rw [hsucc, C.relation_const (a := P.start k + P.L) (b := P.start k + P.L + P.gap) hci
        gain_held value_held hc h0 (by linarith [P.gap_nonneg])
        (fun w hw ↦ hgap w ⟨hw.1, by rw [hsucc]; exact hw.2⟩) a b,
        C.pairing_step hci gain_held value_held hc hlam hGp hk htr hW a b ha hb,
        pairCompose_succ]

end PairingComparison

namespace PairingComparison

variable {I : EquationInstance N n T Λ J} {c0 i0 : Fin N} {P : PairingSchedule}

/-- 12.27 (RC7.1)–(RC7.2): at the test entry the four trained links all equal the composed pair
maps of the N pairings, W_N=Σ_jJ_j∏_{h>j}G_h, and the cue's and the partner's traces at λ₀ equal
r_end^{(N)}e^{−λd}. -/
theorem history_prep (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ} (hci : c0 ≠ i0)
    (gain_held : ∀ z, I.gain z = M) (value_held : ∀ u q v, I.drive u q v = u + q)
    (hc : ∀ r, I.presence r = r l0) (hlam : I.rate l0 ≠ 0) (hGp : 2 * M * (1 - I.β) * P.x ≠ 0)
    (hcyc : 1 - Real.exp (-I.rate l0 * P.L) * Real.exp (-I.rate l0 * P.gap) ≠ 0) :
    (∀ b, (b = c0 ∨ b = i0) → mindTrace (C.path P.prep) b l0 =
      pairRtest P.x (Real.exp (-I.rate l0 * P.L)) (Real.exp (-I.rate l0 * P.gap)) P.count *
        Real.exp (-I.rate l0 * P.delay)) ∧
    (∀ a b, (a = c0 ∨ a = i0) → (b = c0 ∨ b = i0) → mindRelation (C.path P.prep) a b =
      pairCompose (fun h ↦ pairG (I.rate l0) (2 * M * (1 - I.β) * P.x) (M * I.β * P.x) P.x P.L
          (pairRin P.x (Real.exp (-I.rate l0 * P.L)) (Real.exp (-I.rate l0 * P.gap)) h))
        (fun h ↦ pairJ (I.rate l0) (2 * M * (1 - I.β) * P.x) (M * I.β * P.x)
          (M * ((1 - I.β) * P.e + I.β * P.x)) P.x P.L
          (pairRin P.x (Real.exp (-I.rate l0 * P.L)) (Real.exp (-I.rate l0 * P.gap)) h))
        P.count) := by
  by_cases hN : P.count = 0
  · have hprep : P.prep = 0 + P.delay := by simp [PairingSchedule.prep, hN]
    have hnone : ∀ w, ¬ P.Paired w := by rintro w ⟨k, hk, _⟩; omega
    refine ⟨fun b _ ↦ ?_, fun a b ha _ ↦ ?_⟩
    · rw [hprep, C.trace_relax le_rfl P.delay_nonneg b l0 (v := 0) (by
        intro w _; simp [pairActivity, hnone w]), C.trace_start b l0]
      simp [pairRtest, hN]
    · rw [hprep, C.relation_const hci gain_held value_held hc le_rfl (by linarith [P.delay_nonneg])
        (fun w _ ↦ hnone w) a b, hN, pairCompose_zero]
      exact C.link_start a b (by rintro ⟨h1, h2, _⟩; rcases ha with rfl | rfl <;> simp_all)
  · obtain ⟨m, hm⟩ : ∃ m, P.count = m + 1 := ⟨P.count - 1, by omega⟩
    have hmk : m < P.count := by omega
    obtain ⟨htr, hW⟩ := C.history_entering hci gain_held value_held hc hlam hGp hcyc m hmk
    have hend0 : 0 ≤ P.start m + P.L := by linarith [P.start_nonneg m, P.L_pos]
    have hprep : P.prep = P.start m + P.L + P.delay := by
      simp [PairingSchedule.prep, hm]
    have hafter : ∀ w ∈ Ico (P.start m + P.L) (P.start m + P.L + P.delay), ¬ P.Paired w := by
      intro w hw
      exact P.not_paired_after (by omega) (by rw [hm, Nat.add_sub_cancel]; exact hw.1)
    refine ⟨fun b hb ↦ ?_, fun a b ha hb ↦ ?_⟩
    · rw [hprep, C.trace_relax hend0 P.delay_nonneg b l0 (v := 0) (by
        intro w hw; simp [pairActivity, hafter w hw]),
        C.pair_trace hmk hb l0 ⟨by linarith [P.L_pos], le_rfl⟩, htr b hb, hm]
      have := pairRend_eq (x := P.x) hcyc m
      simp only [pairRend, pairRtest] at this ⊢
      rw [this]
      ring_nf
    · rw [hprep, C.relation_const hci gain_held value_held hc hend0 (by linarith [P.delay_nonneg])
        hafter a b, C.pairing_step hci gain_held value_held hc hlam hGp hmk htr hW a b ha hb, hm,
        pairCompose_succ]

end PairingComparison

/-- 12.27: the paired indicator's level, x inside a pairing and zero outside. -/
def PairingSchedule.level (P : PairingSchedule) (t : ℝ) : ℝ := if P.Paired t then P.x else 0

theorem PairingSchedule.paired_set (P : PairingSchedule) :
    {t | P.Paired t} = ⋃ k ∈ Finset.range P.count, Ico (P.start k) (P.start k + P.L) := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_Ico, exists_prop,
    PairingSchedule.Paired]

theorem PairingSchedule.level_intervalIntegrable (P : PairingSchedule) (a b : ℝ) :
    IntervalIntegrable P.level volume a b := by
  have hm : MeasurableSet {t | P.Paired t} := by
    rw [P.paired_set]
    exact Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_Ico
  have : P.level = {t | P.Paired t}.indicator (fun _ ↦ P.x) := by
    funext t; simp [PairingSchedule.level, Set.indicator]
  rw [this]
  exact intervalIntegrable_iff.2
    ((intervalIntegrable_iff.1 (intervalIntegrable_const (c := P.x))).indicator hm)

omit [Fintype Λ] in
theorem pairActivity_trained {c0 i0 : Fin N} (P : PairingSchedule) {b : Fin N}
    (hb : b = c0 ∨ b = i0) (t : ℝ) : pairActivity c0 i0 P t b = P.level t := by
  simp [pairActivity, PairingSchedule.level, hb]

omit [Fintype Λ] in
theorem pairActivity_idle {c0 i0 : Fin N} (P : PairingSchedule) {j : Fin N} (h0 : j ≠ c0)
    (h1 : j ≠ i0) (t : ℝ) : pairActivity c0 i0 P t j = 0 := by
  simp [pairActivity, h0, h1]

namespace PairingComparison

variable {I : EquationInstance N n T Λ J} {c0 i0 : Fin N} {P : PairingSchedule}

/-- 12.27: a content other than c₀ and i₀ is never active, so its traces stay zero. -/
theorem idle_trace (C : PairingComparison I c0 i0 P) {j : Fin N} (h0 : j ≠ c0) (h1 : j ≠ i0)
    (l : Λ) {t : ℝ} (ht : 0 ≤ t) : mindTrace (C.path t) j l = 0 := by
  have := C.trace_relax le_rfl ht j l (v := 0) (fun w _ ↦ pairActivity_idle P h0 h1 w)
  rw [zero_add] at this
  rw [this, C.trace_start]; ring

/-- 12.27: the cue's and the partner's traces coincide at every time: one prescribed activity, one
start. -/
theorem trained_trace_eq (C : PairingComparison I c0 i0 P) (l : Λ) {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (C.path t) c0 l = mindTrace (C.path t) i0 l := by
  have key : ∀ b, (b = c0 ∨ b = i0) → mindTrace (C.path t) b l = Real.exp (-∫ _ in (0:ℝ)..t,
      I.rate l) * (0 + ∫ s in (0:ℝ)..t, Real.exp (∫ _ in (0:ℝ)..s, I.rate l) *
        (I.rate l * P.level s)) := by
    intro b hb
    have h := segment_linear ht (fun t ↦ mindTrace (C.path t) b l) (fun _ ↦ I.rate l)
      (fun s ↦ I.rate l * P.level s)
      ((C.trace_continuous b l).mono fun t' ht' ↦ (ht'.1 : (0:ℝ) ≤ t'))
      intervalIntegrable_const ((P.level_intervalIntegrable 0 t).const_mul _) (by
        intro t' ht'
        rw [C.trace_segment le_rfl ht'.1 b l]
        congr 1
        refine intervalIntegral.integral_congr fun w _ ↦ ?_
        rw [trace_drift, pairActivity_trained P hb]
        ring)
    rw [h, C.trace_start]
  rw [key c0 (Or.inl rfl), key i0 (Or.inr rfl)]

/-- 12.27 (RC7.3): along the comparison II gives a link from a never-active sender k into an
active receiver the decay −Mβx_aW_ak, its presence being zero. -/
theorem idle_sender_drift (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ}
    (gain_held : ∀ z, I.gain z = M) (value_held : ∀ u q v, I.drive u q v = u + q)
    (hc : ∀ r, I.presence r = r l0) {k : Fin N} (hk0 : k ≠ c0) (hk1 : k ≠ i0) {w : ℝ}
    (hw : 0 ≤ w) (a : Fin N) :
    assembledDrift I.drift (C.input w) (C.mode w) (C.path w) (.inl (a, k)) =
      -(M * I.β * pairActivity c0 i0 P w a) * mindRelation (C.path w) a k := by
  rw [C.relation_drift gain_held value_held hc, C.idle_trace hk0 hk1 l0 hw]
  ring

/-- 12.27 (RC7.3): every link from a sender other than c₀ and i₀ stays zero. -/
theorem idle_sender_link (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ}
    (gain_held : ∀ z, I.gain z = M) (value_held : ∀ u q v, I.drive u q v = u + q)
    (hc : ∀ r, I.presence r = r l0) {k : Fin N} (hk0 : k ≠ c0) (hk1 : k ≠ i0) (a : Fin N)
    {t : ℝ} (ht : 0 ≤ t) : mindRelation (C.path t) a k = 0 := by
  have hlev : IntervalIntegrable (fun w ↦ M * I.β * pairActivity c0 i0 P w a) volume 0 t := by
    by_cases ha : a = c0 ∨ a = i0
    · simp only [pairActivity_trained P ha]
      exact (P.level_intervalIntegrable 0 t).const_mul _
    · push Not at ha
      simp only [pairActivity_idle P ha.1 ha.2, mul_zero]
      exact intervalIntegrable_const
  have h := segment_linear ht (fun t ↦ mindRelation (C.path t) a k)
    (fun w ↦ M * I.β * pairActivity c0 i0 P w a) (fun _ ↦ 0)
    ((C.relation_continuous a k).mono fun t' ht' ↦ (ht'.1 : (0:ℝ) ≤ t'))
    hlev intervalIntegrable_const (by
      intro t' ht'
      rw [C.relation_segment le_rfl ht'.1 a k]
      congr 1
      refine integral_congr_Ico ht'.1 fun w hw ↦ ?_
      rw [C.idle_sender_drift gain_held value_held hc hk0 hk1 hw.1 a]
      ring)
  rw [h, C.link_start a k (by rintro ⟨_, _, rfl⟩; exact hk0 rfl)]
  simp

end PairingComparison

namespace PairingComparison

variable {I : EquationInstance N n T Λ J} {c0 i0 : Fin N} {P : PairingSchedule}

/-- 12.27 (RC7.3): inside pairing k<N the presence the competitors' cue links feel integrates to
x(xL+(r_in(k)−x)(1−γ_pair)/λ). -/
theorem pairing_presence (C : PairingComparison I c0 i0 P) {k : ℕ} (hk : k < P.count) (l : Λ)
    (hlam : I.rate l ≠ 0) {r0 : ℝ} (hr : mindTrace (C.path (P.start k)) c0 l = r0) :
    ∫ w in P.start k..P.start k + P.L, mindTrace (C.path w) c0 l * P.level w =
      P.x * (P.x * P.L + (r0 - P.x) * (1 - Real.exp (-I.rate l * P.L)) / I.rate l) := by
  set a := P.start k
  rw [integral_congr_Ico (by linarith [P.L_pos])
    (g := fun w ↦ P.x * (P.x + (r0 - P.x) * Real.exp (-I.rate l * (w - a)))) (by
      intro w hw
      rw [C.pair_trace hk (Or.inl rfl) l ⟨hw.1, hw.2.le⟩, hr]
      simp [PairingSchedule.level, P.paired_of_window hk hw.1 hw.2]
      ring)]
  have hd : ∀ w ∈ uIcc a (a + P.L), HasDerivAt
      (fun w ↦ P.x * (P.x * w - (r0 - P.x) * Real.exp (-I.rate l * (w - a)) / I.rate l))
      (P.x * (P.x + (r0 - P.x) * Real.exp (-I.rate l * (w - a)))) w := by
    intro w _
    have h1 := (((hasDerivAt_id' w).sub_const a).const_mul (-I.rate l)).exp
    have h2 := (((hasDerivAt_id' w).const_mul P.x).sub ((h1.const_mul (r0 - P.x)).div_const
      (I.rate l))).const_mul P.x
    convert h2 using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, add_sub_cancel_left]
  field_simp
  ring

/-- 12.27 (RC7.3): the presence felt up to the start of pairing k<N, x
Σ_{m<k}(xL+(r_in(m)−x)(1−γ_pair)/λ), the gaps contributing nothing. -/
theorem presence_to_start (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ} (hci : c0 ≠ i0)
    (gain_held : ∀ z, I.gain z = M) (value_held : ∀ u q v, I.drive u q v = u + q)
    (hc : ∀ r, I.presence r = r l0) (hlam : I.rate l0 ≠ 0) (hGp : 2 * M * (1 - I.β) * P.x ≠ 0)
    (hcyc : 1 - Real.exp (-I.rate l0 * P.L) * Real.exp (-I.rate l0 * P.gap) ≠ 0) :
    ∀ k, k < P.count → ∫ w in (0:ℝ)..P.start k, mindTrace (C.path w) c0 l0 * P.level w =
      P.x * ∑ m ∈ Finset.range k, (P.x * P.L + (pairRin P.x (Real.exp (-I.rate l0 * P.L))
        (Real.exp (-I.rate l0 * P.gap)) m - P.x) * (1 - Real.exp (-I.rate l0 * P.L)) /
          I.rate l0) := by
  have hint : ∀ a b, 0 ≤ a → IntervalIntegrable (fun w ↦ mindTrace (C.path w) c0 l0 * P.level w)
      volume a b → True := fun _ _ _ _ ↦ trivial
  clear hint
  have hii : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable
      (fun w ↦ mindTrace (C.path w) c0 l0 * P.level w) volume a b := by
    intro a b ha hb
    have := (P.level_intervalIntegrable a b).continuousOn_mul
      (g := fun w ↦ mindTrace (C.path w) c0 l0)
      ((C.trace_continuous c0 l0).mono fun t ht ↦ by
        rcases le_total a b with h | h
        · rw [uIcc_of_le h] at ht; exact (ha.trans ht.1 : (0:ℝ) ≤ t)
        · rw [uIcc_of_ge h] at ht; exact (hb.trans ht.1 : (0:ℝ) ≤ t))
    exact this
  intro k
  induction k with
  | zero => intro _; simp [PairingSchedule.start]
  | succ k ih =>
    intro hk1
    have hk : k < P.count := by omega
    obtain ⟨htr, _⟩ := C.history_entering hci gain_held value_held hc hlam hGp hcyc k hk
    have h0 := P.start_nonneg k
    have hsucc := P.start_succ k
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := P.start k)
      (hii 0 _ le_rfl h0) (hii _ _ h0 (P.start_nonneg _)),
      ← intervalIntegral.integral_add_adjacent_intervals (b := P.start k + P.L)
      (hii _ _ h0 (by linarith [P.L_pos])) (hii _ _ (by linarith [P.L_pos]) (P.start_nonneg _)),
      ih hk, C.pairing_presence hk l0 hlam (htr c0 (Or.inl rfl)),
      integral_congr_Ico (by rw [hsucc]; linarith [P.gap_nonneg]) (g := fun _ ↦ 0) (by
        intro w hw
        simp [PairingSchedule.level, P.not_paired_of_gap hw.1 hw.2])]
    simp only [intervalIntegral.integral_zero, add_zero, Finset.sum_range_succ]
    ring

end PairingComparison

namespace PairingComparison

variable {I : EquationInstance N n T Λ J} {c0 i0 : Fin N} {P : PairingSchedule}

/-- 12.27 (RC7.3): the presence felt over the whole preparation, ∫_0^{H_prep}r_{c₀}·x = x·J_r. -/
theorem presence_prep (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ} (hci : c0 ≠ i0)
    (gain_held : ∀ z, I.gain z = M) (value_held : ∀ u q v, I.drive u q v = u + q)
    (hc : ∀ r, I.presence r = r l0) (hlam : I.rate l0 ≠ 0) (hGp : 2 * M * (1 - I.β) * P.x ≠ 0)
    (hcyc : 1 - Real.exp (-I.rate l0 * P.L) * Real.exp (-I.rate l0 * P.gap) ≠ 0) :
    ∫ w in (0:ℝ)..P.prep, mindTrace (C.path w) c0 l0 * P.level w =
      P.x * pairJr P.x (Real.exp (-I.rate l0 * P.L)) (Real.exp (-I.rate l0 * P.gap)) (I.rate l0)
        P.L P.count := by
  rw [pairJr_eq_sum hcyc]
  have hii : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable
      (fun w ↦ mindTrace (C.path w) c0 l0 * P.level w) volume a b := by
    intro a b ha hb
    exact (P.level_intervalIntegrable a b).continuousOn_mul
      (g := fun w ↦ mindTrace (C.path w) c0 l0)
      ((C.trace_continuous c0 l0).mono fun t ht ↦ by
        rcases le_total a b with h | h
        · rw [uIcc_of_le h] at ht; exact (ha.trans ht.1 : (0:ℝ) ≤ t)
        · rw [uIcc_of_ge h] at ht; exact (hb.trans ht.1 : (0:ℝ) ≤ t))
  by_cases hN : P.count = 0
  · have hnone : ∀ w, ¬ P.Paired w := by rintro w ⟨k, hk, _⟩; omega
    simp [PairingSchedule.level, hnone, hN]
  · obtain ⟨m, hm⟩ : ∃ m, P.count = m + 1 := ⟨P.count - 1, by omega⟩
    have hmk : m < P.count := by omega
    obtain ⟨htr, _⟩ := C.history_entering hci gain_held value_held hc hlam hGp hcyc m hmk
    have h0 := P.start_nonneg m
    have hprep : P.prep = P.start m + P.L + P.delay := by simp [PairingSchedule.prep, hm]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := P.start m)
      (hii 0 _ le_rfl h0) (hii _ _ h0 (by rw [hprep]; linarith [P.L_pos, P.delay_nonneg])),
      ← intervalIntegral.integral_add_adjacent_intervals (b := P.start m + P.L)
      (hii _ _ h0 (by linarith [P.L_pos]))
      (hii _ _ (by linarith [P.L_pos]) (by rw [hprep]; linarith [P.L_pos, P.delay_nonneg])),
      C.presence_to_start hci gain_held value_held hc hlam hGp hcyc m hmk,
      C.pairing_presence hmk l0 hlam (htr c0 (Or.inl rfl)),
      integral_congr_Ico (by rw [hprep]; linarith [P.delay_nonneg]) (g := fun _ ↦ 0) (by
        intro w hw
        have : ¬ P.Paired w := P.not_paired_after (by omega)
          (by rw [hm, Nat.add_sub_cancel]; exact hw.1)
        simp [PairingSchedule.level, this]), hm, Finset.sum_range_succ]
    simp only [intervalIntegral.integral_zero, add_zero]
    ring

/-- 12.27 (RC7.3): a competitor j's two cue links. Their difference keeps its brought value W⁰_jc₀;
their sum decays as e^{−Γ_pred J_r}; so at the test entry W_jc₀=½W⁰(1+e^{−Γ_predJ_r}) and
W_ji₀=−½W⁰(1−e^{−Γ_predJ_r}), Γ_pred=2M(1−β)x. -/
theorem competitor_links (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ} (hci : c0 ≠ i0)
    (gain_held : ∀ z, I.gain z = M) (value_held : ∀ u q v, I.drive u q v = u + q)
    (hc : ∀ r, I.presence r = r l0) (hlam : I.rate l0 ≠ 0) (hGp : 2 * M * (1 - I.β) * P.x ≠ 0)
    (hcyc : 1 - Real.exp (-I.rate l0 * P.L) * Real.exp (-I.rate l0 * P.gap) ≠ 0)
    {j : Fin N} (hj0 : j ≠ c0) (hj1 : j ≠ i0) :
    let Γ := 2 * M * (1 - I.β) * P.x * pairJr P.x (Real.exp (-I.rate l0 * P.L))
      (Real.exp (-I.rate l0 * P.gap)) (I.rate l0) P.L P.count
    mindRelation (C.path P.prep) j c0 =
        mindRelation (C.path 0) j c0 / 2 * (1 + Real.exp (-Γ)) ∧
      mindRelation (C.path P.prep) j i0 =
        -(mindRelation (C.path 0) j c0 / 2 * (1 - Real.exp (-Γ))) := by
  intro Γ
  have hprep0 : 0 ≤ P.prep := by
    unfold PairingSchedule.prep
    split_ifs
    · exact P.delay_nonneg
    · linarith [P.start_nonneg (P.count - 1), P.L_pos, P.delay_nonneg]
  have hdr : ∀ w, 0 ≤ w → ∀ b, (b = c0 ∨ b = i0) →
      assembledDrift I.drift (C.input w) (C.mode w) (C.path w) (.inl (j, b)) =
        -(M * (1 - I.β) * mindTrace (C.path w) c0 l0 * P.level w *
          (mindRelation (C.path w) j c0 + mindRelation (C.path w) j i0)) := by
    intro w hw b hb
    rw [C.relation_drift gain_held value_held hc, sum_pairActivity hci]
    have hb' : mindTrace (C.path w) b l0 = mindTrace (C.path w) c0 l0 := by
      rcases hb with rfl | rfl
      · rfl
      · exact (C.trained_trace_eq l0 hw).symm
    rw [hb', pairActivity_idle P hj0 hj1]
    simp only [pairInput, hj0, hj1, or_self, false_and, ↓reduceIte, PairingSchedule.level]
    split_ifs <;> ring
  have hint : ∀ b t, 0 ≤ t → IntervalIntegrable (fun w ↦ assembledDrift I.drift (C.input w)
      (C.mode w) (C.path w) (.inl (j, b))) volume 0 t := fun b t ht ↦
    C.relation_integrable t ht j b
  -- the difference keeps its brought value
  have hD : ∀ t, 0 ≤ t → mindRelation (C.path t) j c0 - mindRelation (C.path t) j i0 =
      mindRelation (C.path 0) j c0 - mindRelation (C.path 0) j i0 := by
    intro t ht
    rw [C.relation_segment le_rfl ht j c0, C.relation_segment le_rfl ht j i0]
    have : (∫ w in (0:ℝ)..t, assembledDrift I.drift (C.input w) (C.mode w) (C.path w)
        (.inl (j, c0))) = ∫ w in (0:ℝ)..t, assembledDrift I.drift (C.input w) (C.mode w)
          (C.path w) (.inl (j, i0)) := by
      refine integral_congr_Ico ht fun w hw ↦ ?_
      rw [hdr w hw.1 c0 (Or.inl rfl), hdr w hw.1 i0 (Or.inr rfl)]
    rw [this]; ring
  -- the sum decays with the felt presence
  have hμ : IntervalIntegrable (fun w ↦ 2 * (M * (1 - I.β)) *
      (mindTrace (C.path w) c0 l0 * P.level w)) volume 0 P.prep :=
    ((P.level_intervalIntegrable 0 P.prep).continuousOn_mul
      (g := fun w ↦ mindTrace (C.path w) c0 l0)
      ((C.trace_continuous c0 l0).mono fun t ht ↦ by
        rw [uIcc_of_le hprep0] at ht; exact (ht.1 : (0:ℝ) ≤ t))).const_mul _
  have hS := segment_linear hprep0
    (fun t ↦ mindRelation (C.path t) j c0 + mindRelation (C.path t) j i0)
    (fun w ↦ 2 * (M * (1 - I.β)) * (mindTrace (C.path w) c0 l0 * P.level w)) (fun _ ↦ 0)
    (((C.relation_continuous j c0).add (C.relation_continuous j i0)).mono
      fun t ht ↦ (ht.1 : (0:ℝ) ≤ t)) hμ intervalIntegrable_const (by
      intro t ht
      rw [C.relation_segment le_rfl ht.1 j c0, C.relation_segment le_rfl ht.1 j i0]
      have : (∫ w in (0:ℝ)..t, assembledDrift I.drift (C.input w) (C.mode w) (C.path w)
          (.inl (j, c0))) + (∫ w in (0:ℝ)..t, assembledDrift I.drift (C.input w) (C.mode w)
            (C.path w) (.inl (j, i0))) = ∫ w in (0:ℝ)..t, ((0:ℝ) - 2 * (M * (1 - I.β)) *
              (mindTrace (C.path w) c0 l0 * P.level w) * (mindRelation (C.path w) j c0 +
                mindRelation (C.path w) j i0)) := by
        rw [← intervalIntegral.integral_add (hint c0 t ht.1) (hint i0 t ht.1)]
        refine integral_congr_Ico ht.1 fun w hw ↦ ?_
        rw [hdr w hw.1 c0 (Or.inl rfl), hdr w hw.1 i0 (Or.inr rfl)]
        ring
      linear_combination this)
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hS
  rw [intervalIntegral.integral_const_mul, C.presence_prep hci gain_held value_held hc hlam hGp
    hcyc] at hS
  have hi00 : mindRelation (C.path 0) j i0 = 0 :=
    C.link_start j i0 (by rintro ⟨_, _, h⟩; exact hci h.symm)
  have hD' := hD P.prep hprep0
  rw [hi00] at hD' hS
  have hΓ : -(2 * (M * (1 - I.β)) * (P.x * pairJr P.x (Real.exp (-I.rate l0 * P.L))
      (Real.exp (-I.rate l0 * P.gap)) (I.rate l0) P.L P.count)) = -Γ := by
    simp only [Γ]; ring
  rw [hΓ] at hS
  constructor
  · linear_combination (1/2 : ℝ) * hS + (1/2 : ℝ) * hD'
  · linear_combination (1/2 : ℝ) * hS - (1/2 : ℝ) * hD'

end PairingComparison

/-- 12.27: an increment J of one pairing from a nonnegative entering trace is nonnegative when the
drive term Γ_in is. -/
theorem pairJ_nonneg {lam L Gp Gb Gin x r0 : ℝ} (hlam : 0 < lam) (hL : 0 ≤ L) (hGp : Gp ≠ 0)
    (hGin : 0 ≤ Gin) (hx : 0 ≤ x) (hr0 : 0 ≤ r0) : 0 ≤ pairJ lam Gp Gb Gin x L r0 := by
  have h := pair_map (L := L) (W0 := 0) (Gin := Gin) (Gb := Gb) (x := x) (r0 := r0) hlam.ne' hGp
  simp only [mul_zero, zero_add] at h
  have : pairJ lam Gp Gb Gin x L r0 = Real.exp (-∫ w in (0:ℝ)..L,
      (Gp * (x + (r0 - x) * Real.exp (-lam * w)) + Gb)) * ∫ s in (0:ℝ)..L, Real.exp
        (∫ w in (0:ℝ)..s, (Gp * (x + (r0 - x) * Real.exp (-lam * w)) + Gb)) *
          (Gin * (x + (r0 - x) * Real.exp (-lam * s))) := by
    rw [h]; rfl
  rw [this]
  refine mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hL fun s hs ↦ ?_)
  have he : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
  have he0 := (Real.exp_pos (-lam * s)).le
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hGin (by nlinarith))

theorem pairRin_nonneg {x γp γg : ℝ} (hx : 0 ≤ x) (hp0 : 0 ≤ γp) (hp1 : γp < 1) (hg0 : 0 ≤ γg)
    (hg1 : γg ≤ 1) (k : ℕ) : 0 ≤ pairRin x γp γg k := by
  unfold pairRin
  have hc : γp * γg < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hp0 hg1) hp1
  have hc0 : 0 ≤ γp * γg := mul_nonneg hp0 hg0
  apply div_nonneg _ (by linarith)
  exact mul_nonneg (mul_nonneg (mul_nonneg hx (by linarith)) hg0)
    (by linarith [pow_le_one₀ hc0 hc.le (n := k)])

theorem pairCompose_nonneg {G Jv : ℕ → ℝ} (hG : ∀ h, 0 ≤ G h) (hJ : ∀ h, 0 ≤ Jv h) (m : ℕ) :
    0 ≤ pairCompose G Jv m :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hJ j) (Finset.prod_nonneg fun h _ ↦ hG h)

namespace PairingComparison

variable {I : EquationInstance N n T Λ J} {c0 i0 : Fin N} {P : PairingSchedule}

/-- 12.27 (RC7.4): the probe's entering state: the comparison's state at the test entry with the
declared activity jump to the held cue activity x_hold on c₀ and zero on every other content. -/
def probeEntry (C : PairingComparison I c0 i0 P) (xh : ℝ) : MindState (Fin N) n T Λ := fun k ↦
  match k with
  | .inr (.inl i) => if i = c0 then xh else 0
  | _ => C.path P.prep k

end PairingComparison

/-- 12.27 (RC7.4): the complete entering pool at the matched cue. At a state whose only active
content is the cue at x_h, whose cue and partner receive x_hW from the cue and carry the residue
γ_Rr, and whose other contents' raw inputs are x_hw_j ≥ 0 (no residue), with the cue drive
e=z_c/(1−z_c)(σ+S+L)−S, z_c=x_h+g ∈ [1/2,1−g), S=x_hW+γ_Rr, L=x_hΣ_jw_j: the drive is
nonnegative, the cue's transformed input is z_c/(1−z_c)(σ+S+L), the partner's S, the pool
(σ+S+L)/(1−z_c), the cue's target x_h and the partner's [(1−z_c)S/(σ+S+L)−g]_+. -/
theorem matched_cue_pool {σ g xh S Lc : ℝ} {ψ : ℝ → ℝ} (hψ : ∀ z, ψ z = max z 0) (hσ : 0 < σ)
    (hg : 0 < g) (hz1 : 1 / 2 ≤ xh + g) (hz2 : xh + g < 1 - g) (hS : 0 ≤ S) (hL : 0 ≤ Lc)
    {c0 i0 : Fin N} (hci : c0 ≠ i0) (raw : Fin N → ℝ)
    (hc0 : raw c0 = (xh + g) / (1 - (xh + g)) * (σ + S + Lc) - S + S)
    (hi0 : raw i0 = S) (hj : ∀ j, j ≠ c0 → j ≠ i0 → 0 ≤ raw j)
    (hsum : ∑ j ∈ (Finset.univ.erase c0).erase i0, raw j = Lc) :
    0 ≤ (xh + g) / (1 - (xh + g)) * (σ + S + Lc) - S ∧
    ψ (raw c0) = (xh + g) / (1 - (xh + g)) * (σ + S + Lc) ∧ ψ (raw i0) = S ∧
    pool σ (fun j ↦ ψ (raw j)) = (σ + S + Lc) / (1 - (xh + g)) ∧
    normalizedTarget σ g (fun j ↦ ψ (raw j)) c0 = xh ∧
    normalizedTarget σ g (fun j ↦ ψ (raw j)) i0 =
      max ((1 - (xh + g)) * S / (σ + S + Lc) - g) 0 := by
  set zc := xh + g
  have hzc : 0 < 1 - zc := by linarith
  have hD : 0 < σ + S + Lc := by linarith
  have hratio : 1 ≤ zc / (1 - zc) := by rw [le_div_iff₀ hzc]; linarith
  have hdrive : 0 ≤ zc / (1 - zc) * (σ + S + Lc) - S := by nlinarith
  have hIc : 0 ≤ zc / (1 - zc) * (σ + S + Lc) := by positivity
  have hψc : ψ (raw c0) = zc / (1 - zc) * (σ + S + Lc) := by rw [hψ, hc0]; simp; linarith
  have hψi : ψ (raw i0) = S := by rw [hψ, hi0]; exact max_eq_left hS
  have hψj : ∀ j ∈ (Finset.univ.erase c0).erase i0, ψ (raw j) = raw j := by
    intro j hjm
    have h1 := Finset.ne_of_mem_erase hjm
    have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hjm)
    rw [hψ]; exact max_eq_left (hj j h2 h1)
  have hpool : pool σ (fun j ↦ ψ (raw j)) = (σ + S + Lc) / (1 - zc) := by
    unfold pool
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hci.symm, Finset.mem_univ i0⟩),
      Finset.sum_congr rfl hψj, hsum, hψc, hψi]
    field_simp
    ring
  refine ⟨hdrive, hψc, hψi, hpool, ?_, ?_⟩
  · simp only [normalizedTarget, hψc, hpool]
    have : zc / (1 - zc) * (σ + S + Lc) / ((σ + S + Lc) / (1 - zc)) - g = xh := by
      field_simp; simp only [zc]; ring
    rw [this]; exact max_eq_left (by linarith)
  · simp only [normalizedTarget, hψi, hpool]
    congr 1
    field_simp

namespace PairingComparison

variable {I : EquationInstance N n T Λ J} {c0 i0 : Fin N} {P : PairingSchedule}

theorem probeEntry_activity (C : PairingComparison I c0 i0 P) (xh : ℝ) :
    mindActivity (C.probeEntry xh) = fun i ↦ if i = c0 then xh else 0 := rfl

theorem probeEntry_relation (C : PairingComparison I c0 i0 P) (xh : ℝ) :
    mindRelation (C.probeEntry xh) = mindRelation (C.path P.prep) := rfl

theorem prep_nonneg (P : PairingSchedule) : 0 ≤ P.prep := by
  unfold PairingSchedule.prep
  split_ifs
  · exact P.delay_nonneg
  · linarith [P.start_nonneg (P.count - 1), P.L_pos, P.delay_nonneg]

/-- 12.27 (RC7.1)–(RC7.4): the test target of the matched cue. With the held cue activity x_h,
z_c=x_h+g ∈ [1/2,1−g), the residue γ_Rr(λ₀) (γ_R ≥ 0), the rectified transform, and the cue drive
e=z_c/(1−z_c)(σ+S_N+L_comp)−S_N, where S_N=x_hW_N+γ_Rr_end^{(N)}e^{−λd} and
L_comp=x_hW⁰_Σ(1+e^{−Γ_predJ_r})/2: the drive is nonnegative, the pool is
(σ+S_N+L_comp)/(1−z_c), the cue's target is x_h and the partner's is
𝒯_*=[(1−z_c)S_N/(σ+S_N+L_comp)−g]_+. -/
theorem probe_target [Fintype T] [Fintype J] (C : PairingComparison I c0 i0 P)
    (A : InstanceAdmission I) {M γR : ℝ}
    {l0 : Λ} (hci : c0 ≠ i0) (gain_held : ∀ z, I.gain z = M)
    (value_held : ∀ u q v, I.drive u q v = u + q) (hc : ∀ r, I.presence r = r l0)
    (hres : ∀ r, I.residue r = γR * r l0) (hγR : 0 ≤ γR)
    (hψ : ∀ z, I.transform.ψ z = max z 0) {xh : ℝ} (hz1 : 1 / 2 ≤ xh + I.activity.g)
    (hz2 : xh + I.activity.g < 1 - I.activity.g) :
    let lam := I.rate l0
    let γp := Real.exp (-lam * P.L)
    let γg := Real.exp (-lam * P.gap)
    let WN := pairCompose (fun h ↦ pairG lam (2 * M * (1 - I.β) * P.x) (M * I.β * P.x) P.x P.L
        (pairRin P.x γp γg h)) (fun h ↦ pairJ lam (2 * M * (1 - I.β) * P.x) (M * I.β * P.x)
        (M * ((1 - I.β) * P.e + I.β * P.x)) P.x P.L (pairRin P.x γp γg h)) P.count
    let S := xh * WN + γR * (pairRtest P.x γp γg P.count * Real.exp (-lam * P.delay))
    let Γ := 2 * M * (1 - I.β) * P.x * pairJr P.x γp γg lam P.L P.count
    let Lc := xh * ((∑ j ∈ (Finset.univ.erase c0).erase i0, mindRelation (C.path 0) j c0) / 2 *
      (1 + Real.exp (-Γ)))
    let zc := xh + I.activity.g
    let e := zc / (1 - zc) * (I.activity.σ + S + Lc) - S
    let u : Fin N → ℝ := fun i ↦ if i = c0 then e else 0
    0 ≤ e ∧
    pool I.activity.σ (assembledInputs I.drift u 0 (C.probeEntry xh)) =
      (I.activity.σ + S + Lc) / (1 - zc) ∧
    normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u 0 (C.probeEntry xh)) c0
      = xh ∧
    normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u 0 (C.probeEntry xh)) i0
      = max ((1 - zc) * S / (I.activity.σ + S + Lc) - I.activity.g) 0 := by
  intro lam γp γg WN S Γ Lc zc e u
  have hlam : 0 < lam := A.rate_positive l0
  have hM : 0 < M := by rw [← gain_held 0]; exact A.gain_positive 0 le_rfl
  have hβ1 := A.binding_lt_one
  have hβ0 := A.binding_positive
  have hGp : 2 * M * (1 - I.β) * P.x ≠ 0 := by
    have := P.x_pos; have : 0 < 1 - I.β := by linarith
    positivity
  have hγp0 : 0 ≤ γp := (Real.exp_pos _).le
  have hγp1 : γp < 1 := Real.exp_lt_one_iff.2 (by nlinarith [P.L_pos])
  have hγg0 : 0 ≤ γg := (Real.exp_pos _).le
  have hγg1 : γg ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [P.gap_nonneg])
  have hcyc : 1 - γp * γg ≠ 0 := by
    have : γp * γg < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hγp0 hγg1) hγp1
    linarith
  obtain ⟨htr, hW⟩ := C.history_prep hci gain_held value_held hc hlam.ne' hGp hcyc
  have hprep0 := prep_nonneg P
  have hWN : 0 ≤ WN := pairCompose_nonneg (fun _ ↦ (Real.exp_pos _).le) (fun h ↦
    pairJ_nonneg hlam P.L_pos.le hGp (by
      have h1 := P.e_pos; have h2 := P.x_pos; have h3 : 0 < 1 - I.β := (by linarith)
      positivity)
      P.x_pos.le (pairRin_nonneg P.x_pos.le hγp0 hγp1 hγg0 hγg1 h)) P.count
  have hrt : 0 ≤ pairRtest P.x γp γg P.count := by
    unfold pairRtest
    have hc0 : 0 ≤ γp * γg := mul_nonneg hγp0 hγg0
    have hc1 : γp * γg < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hγp0 hγg1) hγp1
    exact div_nonneg (mul_nonneg (mul_nonneg P.x_pos.le (by linarith))
      (by linarith [pow_le_one₀ hc0 hc1.le (n := P.count)])) (by linarith)
  have hg := I.activity.g_pos
  have hxh : 0 < xh := by linarith
  have hS : 0 ≤ S := by
    have := mul_nonneg hγR (mul_nonneg hrt (Real.exp_pos (-lam * P.delay)).le)
    have := mul_nonneg hxh.le hWN
    simp only [S]; linarith
  have hcomp := fun j (h0 : j ≠ c0) (h1 : j ≠ i0) ↦
    (C.competitor_links hci gain_held value_held hc hlam.ne' hGp hcyc h0 h1).1
  have hW0 : 0 ≤ ∑ j ∈ (Finset.univ.erase c0).erase i0, mindRelation (C.path 0) j c0 :=
    Finset.sum_nonneg fun j hj ↦ C.brought_nonneg j
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
  have hLc : 0 ≤ Lc := by
    have := Real.exp_pos (-Γ)
    simp only [Lc]; positivity
  -- the raw inputs at the probe entry
  set s := C.probeEntry xh
  have hpred : ∀ i, ∑ l, mindRelation s i l * mindActivity s l =
      mindRelation (C.path P.prep) i c0 * xh := by
    intro i
    rw [probeEntry_activity, probeEntry_relation]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hraw : ∀ i, rawInput (fun j ↦ I.drive (u j) 0 (mindValue s j))
      (fun j ↦ I.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i =
      u i + γR * mindTrace (C.path P.prep) i l0 + mindRelation (C.path P.prep) i c0 * xh := by
    intro i
    have hst : mindTrace s = mindTrace (C.path P.prep) := rfl
    simp only [rawInput, value_held, hres, add_zero, hpred, hst]
  have hinputs : assembledInputs I.drift u 0 s = fun i ↦ I.transform.ψ
      (u i + γR * mindTrace (C.path P.prep) i l0 + mindRelation (C.path P.prep) i c0 * xh) := by
    funext i
    rw [← hraw i]
    rfl
  have key := matched_cue_pool (σ := I.activity.σ) (g := I.activity.g) (xh := xh) (S := S)
    (Lc := Lc) hψ I.activity.σ_pos hg hz1 hz2 hS hLc hci
    (fun i ↦ u i + γR * mindTrace (C.path P.prep) i l0 + mindRelation (C.path P.prep) i c0 * xh)
    (by
      simp only [u, ↓reduceIte, htr c0 (Or.inl rfl), hW c0 c0 (Or.inl rfl) (Or.inl rfl)]
      simp only [e, zc, S, WN, lam, γp, γg]; ring)
    (by
      simp only [u, hci.symm, ↓reduceIte, htr i0 (Or.inr rfl), hW i0 c0 (Or.inr rfl) (Or.inl rfl)]
      simp only [S, WN, lam, γp, γg]; ring)
    (fun j h0 h1 ↦ by
      simp only [u, h0, ↓reduceIte, C.idle_trace h0 h1 l0 hprep0, hcomp j h0 h1]
      have := C.brought_nonneg j h0 h1
      have := Real.exp_pos (-(2 * M * (1 - I.β) * P.x * pairJr P.x γp γg lam P.L P.count))
      positivity)
    (by
      rw [Finset.sum_congr rfl (g := fun j ↦ xh * (mindRelation (C.path 0) j c0 / 2 *
        (1 + Real.exp (-Γ)))) (fun j hj ↦ by
          have h1 := Finset.ne_of_mem_erase hj
          have h0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          simp only [u, h0, ↓reduceIte, C.idle_trace h0 h1 l0 hprep0, hcomp j h0 h1]
          ring)]
      simp only [Lc, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul])
  rw [hinputs]
  exact ⟨key.1, key.2.2.2.1, key.2.2.2.2.1, key.2.2.2.2.2⟩

end PairingComparison

/-- 12.27: the admitted constants of the comparison: λ₀>0, Γ_pred=2M(1−β)x ≠ 0 and γ_cycle<1. -/
theorem pairing_constants [Fintype T] [Fintype J] {I : EquationInstance N n T Λ J}
    (A : InstanceAdmission I) {M : ℝ} (gain_held : ∀ z, I.gain z = M) (P : PairingSchedule)
    (l0 : Λ) : I.rate l0 ≠ 0 ∧ 2 * M * (1 - I.β) * P.x ≠ 0 ∧
      1 - Real.exp (-I.rate l0 * P.L) * Real.exp (-I.rate l0 * P.gap) ≠ 0 := by
  have hlam := A.rate_positive l0
  have hM : 0 < M := by rw [← gain_held 0]; exact A.gain_positive 0 le_rfl
  have hβ := A.binding_lt_one
  have hx := P.x_pos
  refine ⟨hlam.ne', by have : 0 < 1 - I.β := (by linarith); positivity, ?_⟩
  rw [← Real.exp_add]
  have : Real.exp (-I.rate l0 * P.L + -I.rate l0 * P.gap) < 1 :=
    Real.exp_lt_one_iff.2 (by nlinarith [P.L_pos, P.gap_nonneg])
  linarith

end
end MindFormal
