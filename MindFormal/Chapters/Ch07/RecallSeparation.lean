import MindFormal.Chapters.Ch07.ClauseProofs
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
RC2's separation on the actual run and the conditional comparison's recall test: the target's
complete support, load and target at an actual noisy state; the actual activity as its entering
value decayed, the convolution of its complete target, and the filtered increments of its own
innovation and of the floor's push; the probe margin's order in share, entering activity and
duration; the constant-support comparison's recall test and its thresholds. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-! ### The actual run's support, load and target -/

/-- RC2: content i's complete transformed support on the actual run G at time s, with the run's own
input, native focus pulse and state. -/
def runUseful (G : PhysicalGlobalData N n T Λ) (i : Fin N) (s : ℝ) : ℝ := G.J s i

/-- RC2: the rest of content i's pool on the actual run G at time s: the floor and every other
content's complete transformed input. -/
def runRest (G : PhysicalGlobalData N n T Λ) (i : Fin N) (s : ℝ) : ℝ :=
  G.data.activity.σ + ∑ j ∈ Finset.univ.erase i, G.J s j

/-- RC2: content i's complete target on the actual run G at time s. -/
def runTarget (G : PhysicalGlobalData N n T Λ) (i : Fin N) (s : ℝ) : ℝ :=
  normalizedTarget G.data.activity.σ G.data.activity.g (G.J s) i

theorem runUseful_nonneg (G : PhysicalGlobalData N n T Λ) (i : Fin N) (s : ℝ) :
    0 ≤ runUseful G i s := G.data.transform.nonneg _

theorem runRest_pos (G : PhysicalGlobalData N n T Λ) (i : Fin N) (s : ℝ) :
    0 < runRest G i s :=
  add_pos_of_pos_of_nonneg G.data.activity.σ_pos
    (Finset.sum_nonneg fun _ _ ↦ G.data.transform.nonneg _)

/-- RC2: the actual complete target is the clipped share of the support in the pool. -/
theorem runTarget_share (G : PhysicalGlobalData N n T Λ) (i : Fin N) (s : ℝ) :
    runTarget G i s =
      max (runUseful G i s / (runUseful G i s + runRest G i s) - G.data.activity.g) 0 := by
  unfold runTarget normalizedTarget runUseful runRest pool
  congr 3
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

/-! ### The actual activity from any time on -/

/-- RC2 (the entering-activity term on the actual run): from any time t0 ≥ 0 to a later s, the
actual activity of content d is its value at t0 decayed by e^{-ν(s-t0)}, plus ν times the
exponential convolution of its complete actual target over (t0,s], plus the exponentially filtered
increment M(s)-ν∫e^{-ν(s-u)}M(u)du of its own innovation since t0, plus the same filter of the
floor's push since t0. -/
theorem run_activity_from (G : PhysicalGlobalData N n T Λ) (d : Fin N) {t0 s : ℝ}
    (h0 : 0 ≤ t0) (hs : t0 ≤ s) :
    mindActivity (G.state s) d =
      Real.exp (-G.data.activity.ν * (s - t0)) * mindActivity (G.state t0) d +
      G.data.activity.ν * (∫ u in t0..s, Real.exp (-G.data.activity.ν * (s - u)) *
        runTarget G d u) +
      ((G.driver s.toNNReal (.inr (.inl d)) - G.driver t0.toNNReal (.inr (.inl d))) -
        G.data.activity.ν * ∫ u in t0..s, Real.exp (-G.data.activity.ν * (s - u)) *
          (G.driver u.toNNReal (.inr (.inl d)) - G.driver t0.toNNReal (.inr (.inl d)))) +
      ((G.realPush s d - G.realPush t0 d) -
        G.data.activity.ν * ∫ u in t0..s, Real.exp (-G.data.activity.ν * (s - u)) *
          (G.realPush u d - G.realPush t0 d)) := by
  set ν := G.data.activity.ν with hν
  have hνpos : 0 < ν := G.data.activity.ν_pos
  set a : CoordinateIndex (Fin N) n T Λ := .inr (.inl d) with ha
  set x : ℝ → ℝ := fun u ↦ mindActivity (G.state u) d with hx
  set M : ℝ → ℝ := fun u ↦ G.driver u.toNNReal a - G.driver t0.toNNReal a with hM
  set K : ℝ → ℝ := fun u ↦ G.realPush u d - G.realPush t0 d with hK
  set Tg : ℝ → ℝ := fun u ↦ runTarget G d u with hTg
  have hxc : Continuous x := (continuous_apply _).comp G.state.continuous
  have hMc : Continuous M :=
    ((continuous_apply a).comp (G.driver.continuous.comp continuous_real_toNNReal)).sub
      continuous_const
  have hKc : Continuous K := ((continuous_apply d).comp G.realPush.continuous).sub continuous_const
  have hdrift (v : ℝ) : assembledDrift G.data (G.input v) (G.pulse v) (G.state v) a =
      ν * (Tg v - x v) := rfl
  have hDint (b c : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c) :
      IntervalIntegrable (fun v ↦ ν * (Tg v - x v)) volume b c :=
    (physicalGlobal_drift_coordinate_integrable G a hb hbc).congr (fun v _ ↦ hdrift v)
  have hTint : IntervalIntegrable Tg volume t0 s := by
    have h2 := ((hDint t0 s h0 hs).const_mul (1 / ν)).add (hxc.intervalIntegrable t0 s)
    refine h2.congr ?_
    intro v _
    change 1 / ν * (ν * (Tg v - x v)) + x v = Tg v
    field_simp
    ring
  -- the increment identity from t0
  have hrep (u : ℝ) (hu : u ∈ Icc t0 s) :
      x u = x t0 + (∫ v in t0..u, ν * (Tg v - x v)) + M u + K u := by
    have e1 := physicalGlobal_coordinate_equation G u (h0.trans hu.1) a
    have e0 := physicalGlobal_coordinate_equation G t0 h0 a
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (physicalGlobal_drift_coordinate_integrable G a le_rfl h0)
      (physicalGlobal_drift_coordinate_integrable G a h0 hu.1)
    simp only [ha] at e1 e0
    change x u = _ at e1
    change x t0 = _ at e0
    have hi : (∫ v in t0..u, assembledDrift G.data (G.input v) (G.pulse v) (G.state v) a) =
        ∫ v in t0..u, ν * (Tg v - x v) := intervalIntegral.integral_congr (fun v _ ↦ hdrift v)
    rw [hi] at hsplit
    simp only [hM, hK, ha]
    rw [e1, e0]
    linarith
  -- the weighted product
  set y : ℝ → ℝ := fun u ↦ x t0 + ∫ v in t0..u, ν * (Tg v - x v) with hy
  have hyac : AbsolutelyContinuousOnInterval y t0 s := by
    have h1 := (hDint t0 s h0 hs).absolutelyContinuousOnInterval_intervalIntegral
      (c := t0) left_mem_uIcc
    have hc0 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x t0) t0 s :=
      (LipschitzWith.const (x t0)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hc0.add h1
  set E : ℝ → ℝ := fun u ↦ Real.exp (ν * (u - t0)) with hE
  have hEd (u : ℝ) : HasDerivAt E (ν * E u) u := by
    have h1 : HasDerivAt (fun u ↦ ν * (u - t0)) ν u := by
      simpa using ((hasDerivAt_id u).sub_const t0).const_mul ν
    have := h1.exp
    simpa [hE, mul_comm] using this
  have hEc : Continuous E :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hEac : AbsolutelyContinuousOnInterval E t0 s := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
  have hprod := hyac.integral_deriv_mul_eq_sub hEac
  have hderiv : ∀ᵐ u, u ∈ uIoc t0 s →
      deriv y u * E u + y u * deriv E u = ν * (E u * (Tg u - M u - K u)) := by
    filter_upwards [(hDint t0 s h0 hs).ae_hasDerivAt_integral] with u hu huI
    have huc : u ∈ uIcc t0 s := uIoc_subset_uIcc huI
    have hd := (hu huc t0 left_mem_uIcc).const_add (x t0)
    rw [hd.deriv, (hEd u).deriv]
    have hu' : u ∈ Icc t0 s := by
      rw [uIoc_of_le hs] at huI
      exact ⟨huI.1.le, huI.2⟩
    have hyu : y u = x u - M u - K u := by
      have := hrep u hu'
      simp only [hy]
      linarith
    rw [hyu]
    ring
  rw [intervalIntegral.integral_congr_ae hderiv, intervalIntegral.integral_const_mul] at hprod
  have hEt0 : E t0 = 1 := by simp [hE]
  have hyt0 : y t0 = x t0 := by simp [hy]
  rw [hEt0, hyt0, mul_one] at hprod
  -- solve for y s
  have hinv : Real.exp (-ν * (s - t0)) * E s = 1 := by
    simp only [hE]
    rw [← Real.exp_add]
    ring_nf
    simp
  have hconv : (∫ u in t0..s, Real.exp (-ν * (s - u)) * (Tg u - M u - K u)) =
      Real.exp (-ν * (s - t0)) * ∫ u in t0..s, E u * (Tg u - M u - K u) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [hE]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have hys : y s = Real.exp (-ν * (s - t0)) * x t0 +
      ν * ∫ u in t0..s, Real.exp (-ν * (s - u)) * (Tg u - M u - K u) := by
    rw [hconv]
    have : y s = Real.exp (-ν * (s - t0)) * (y s * E s) := by
      rw [mul_comm (y s), ← mul_assoc, hinv, one_mul]
    have hys' : y s * E s = x t0 + ν * ∫ u in t0..s, E u * (Tg u - M u - K u) := by linarith
    rw [this, hys']
    ring
  have hexpc : Continuous (fun u ↦ Real.exp (-ν * (s - u))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hsplit3 : (∫ u in t0..s, Real.exp (-ν * (s - u)) * (Tg u - M u - K u)) =
      (∫ u in t0..s, Real.exp (-ν * (s - u)) * Tg u) -
        (∫ u in t0..s, Real.exp (-ν * (s - u)) * M u) -
          ∫ u in t0..s, Real.exp (-ν * (s - u)) * K u := by
    have i1 : IntervalIntegrable (fun u ↦ Real.exp (-ν * (s - u)) * Tg u) volume t0 s :=
      hTint.continuousOn_mul hexpc.continuousOn
    have i2 : IntervalIntegrable (fun u ↦ Real.exp (-ν * (s - u)) * M u) volume t0 s :=
      (hexpc.mul hMc).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun u ↦ Real.exp (-ν * (s - u)) * K u) volume t0 s :=
      (hexpc.mul hKc).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_sub (i1.sub i2) i3]
    congr 1
    funext u
    ring
  have hxs : x s = y s + M s + K s := by
    have := hrep s ⟨hs, le_rfl⟩
    simp only [hy]
    linarith
  change x s = _
  rw [hxs, hys, hsplit3]
  simp only [hM, hK, hTg, ha]
  ring

/-- RC2: the exponential filter of a path F's increment from p over an elapsed time τ,
(F(p+τ)-F(p))-ν∫_0^τe^{-ν(τ-u)}(F(p+u)-F(p))du. -/
def expFilter (ν : ℝ) (F : ℝ → ℝ) (p τ : ℝ) : ℝ :=
  (F (p + τ) - F p) - ν * ∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) * (F (p + u) - F p)

/-- RC2: a convolution over (p,p+τ] read from the probe onset p. -/
theorem shift_convolution (ν p τ : ℝ) (F : ℝ → ℝ) :
    ∫ u in p..p + τ, Real.exp (-ν * (p + τ - u)) * F u =
      ∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) * F (p + u) := by
  have hc := intervalIntegral.integral_comp_add_left
    (fun u ↦ Real.exp (-ν * (p + τ - u)) * F u) p (a := 0) (b := τ)
  simp only [add_zero] at hc
  rw [← hc]
  apply intervalIntegral.integral_congr
  intro u _
  simp only
  congr 2
  ring

/-- RC2 (the entering-activity term on the actual run, from the probe onset): at elapsed time τ ≥ 0
after an onset p ≥ 0 the actual activity is e^{-ντ}x(p)+ν∫_0^τe^{-ν(τ-u)}𝒯(p+u)du plus the
exponential filters of its own innovation's and of the floor push's increments since p. -/
theorem run_activity_shift (G : PhysicalGlobalData N n T Λ) (d : Fin N) {p τ : ℝ} (hp : 0 ≤ p)
    (hτ : 0 ≤ τ) :
    mindActivity (G.state (p + τ)) d =
      Real.exp (-G.data.activity.ν * τ) * mindActivity (G.state p) d +
      G.data.activity.ν * (∫ u in (0:ℝ)..τ, Real.exp (-G.data.activity.ν * (τ - u)) *
        runTarget G d (p + u)) +
      expFilter G.data.activity.ν (fun u ↦ G.driver u.toNNReal (.inr (.inl d))) p τ +
      expFilter G.data.activity.ν (fun u ↦ G.realPush u d) p τ := by
  rw [run_activity_from G d hp (le_add_of_nonneg_right hτ)]
  unfold expFilter
  rw [shift_convolution, shift_convolution
    (F := fun u ↦ G.driver u.toNNReal (.inr (.inl d)) - G.driver p.toNNReal (.inr (.inl d))),
    shift_convolution (F := fun u ↦ G.realPush u d - G.realPush p d)]
  ring_nf

/-! ### RC2.1 and RC2.2 at actual noisy states -/

/-- RC2 (RC2.1) at actual states: for two actual runs P1, P2 with one gate g (two conditions of one
mind) and any times t1, t2, with X the target's complete support and G the floor plus every
competitor's transformed input, the share difference is (G¹ΔX-X¹ΔG)/((X¹+G¹)(X²+G²)), X¹=0 included;
its sign is that numerator's; a weakly larger share gives a weakly larger actual target; two shares
at most g give two zero targets. -/
theorem run_share_separation (P1 P2 : PhysicalGlobalData N n T Λ)
    (hg : P2.data.activity.g = P1.data.activity.g) (i : Fin N) (t1 t2 : ℝ) :
    let g := P1.data.activity.g
    let X1 := runUseful P1 i t1
    let X2 := runUseful P2 i t2
    let G1 := runRest P1 i t1
    let G2 := runRest P2 i t2
    let Δ := X2 / (X2 + G2) - X1 / (X1 + G1)
    let num := G1 * (X2 - X1) - X1 * (G2 - G1)
    Δ = num / ((X1 + G1) * (X2 + G2)) ∧ (0 < Δ ↔ 0 < num) ∧ (Δ = 0 ↔ num = 0) ∧
    (Δ < 0 ↔ num < 0) ∧
    (X1 / (X1 + G1) ≤ X2 / (X2 + G2) → runTarget P1 i t1 ≤ runTarget P2 i t2) ∧
    (X1 / (X1 + G1) ≤ g → X2 / (X2 + G2) ≤ g → runTarget P1 i t1 = 0 ∧ runTarget P2 i t2 = 0) := by
  intro g X1 X2 G1 G2 Δ num
  have hX1 : 0 ≤ X1 := runUseful_nonneg P1 i t1
  have hX2 : 0 ≤ X2 := runUseful_nonneg P2 i t2
  have hG1 : 0 < G1 := runRest_pos P1 i t1
  have hG2 : 0 < G2 := runRest_pos P2 i t2
  have hD : 0 < (X1 + G1) * (X2 + G2) := mul_pos (by linarith) (by linarith)
  have hΔ : Δ = num / ((X1 + G1) * (X2 + G2)) := share_difference hX1 hX2 hG1 hG2
  refine ⟨hΔ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΔ, lt_div_iff₀ hD, zero_mul]
  · rw [hΔ, div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right hD.ne', fun h ↦ Or.inl h⟩
  · rw [hΔ, div_lt_iff₀ hD, zero_mul]
  · intro h
    rw [runTarget_share P1 i t1, runTarget_share P2 i t2, hg]
    exact max_le_max (by linarith) le_rfl
  · intro h1 h2
    rw [runTarget_share P1 i t1, runTarget_share P2 i t2, hg]
    exact ⟨max_eq_right (by linarith), max_eq_right (by linarith)⟩

/-- RC2 (RC2.2) at actual states: for two actual runs P1, P2 of one drift and any times t1, t2, the
raw-input change of target i is x¹_cΔW_ic (the tested link from cue c) plus the rest
W²_icΔx_c+Δe_i+Δ𝓡_i+Σ_{j≠c}(x¹_jΔW_ij+W²_ijΔx_j), each run's support is ψ of its raw input, and the
support change is q times the tested-link term plus q times the rest for a divided difference q ≥ 0
of ψ, zero when the raw inputs coincide. -/
theorem run_raw_input_split (P1 P2 : PhysicalGlobalData N n T Λ) (hd : P2.data = P1.data)
    (i c : Fin N) (t1 t2 : ℝ) :
    let d := P1.data
    let s1 := P1.state t1
    let s2 := P2.state t2
    let e1 := fun j ↦ d.drive (P1.input t1 j) (P1.pulse t1 j) (mindValue s1 j)
    let e2 := fun j ↦ d.drive (P2.input t2 j) (P2.pulse t2 j) (mindValue s2 j)
    let r1 := fun j ↦ d.residue (mindTrace s1 j)
    let r2 := fun j ↦ d.residue (mindTrace s2 j)
    let I1 := rawInput e1 r1 (mindRelation s1) (mindActivity s1) i
    let I2 := rawInput e2 r2 (mindRelation s2) (mindActivity s2) i
    let link := mindActivity s1 c * (mindRelation s2 i c - mindRelation s1 i c)
    let rest := mindRelation s2 i c * (mindActivity s2 c - mindActivity s1 c) + (e2 i - e1 i) +
      (r2 i - r1 i) + ∑ j ∈ Finset.univ.erase c, (mindActivity s1 j *
        (mindRelation s2 i j - mindRelation s1 i j) + mindRelation s2 i j *
          (mindActivity s2 j - mindActivity s1 j))
    I2 - I1 = link + rest ∧
    runUseful P1 i t1 = d.transform.ψ I1 ∧ runUseful P2 i t2 = d.transform.ψ I2 ∧
    (∃ q : ℝ, 0 ≤ q ∧ runUseful P2 i t2 - runUseful P1 i t1 = q * link + q * rest ∧
      (I1 = I2 → runUseful P2 i t2 - runUseful P1 i t1 = 0)) := by
  intro d s1 s2 e1 e2 r1 r2 I1 I2 link rest
  have hI : I2 - I1 = link + rest := by
    have := raw_input_change e1 e2 r1 r2 (mindRelation s1) (mindRelation s2) (mindActivity s1)
      (mindActivity s2) i c
    simp only [I1, I2, link, rest]
    rw [this]
    ring
  have hU1 : runUseful P1 i t1 = d.transform.ψ I1 := rfl
  have hU2 : runUseful P2 i t2 = d.transform.ψ I2 := by
    simp only [runUseful, PhysicalGlobalData.J, assembledInputs, I2, e2, r2, s2, d]
    rw [hd]
  obtain ⟨q, hq, hqe⟩ := transform_divided_difference d.transform I1 I2
  exact ⟨hI, hU1, hU2, ⟨q, hq, by rw [hU1, hU2, hqe, hI]; ring,
    fun h ↦ by rw [hU1, hU2, h]; ring⟩⟩

/-- RC2 (the entering-activity term) at actual states: for two actual runs P1, P2 of one drift,
probe onsets p1, p2 ≥ 0 and an elapsed time τ ≥ 0, the actual activities of content i differ by
e^{-ντ} times the entering difference, ν times the difference of the complete targets' convolutions,
and the differences of the innovations' and of the floor pushes' filtered increments. -/
theorem run_activity_difference (P1 P2 : PhysicalGlobalData N n T Λ) (hd : P2.data = P1.data)
    (i : Fin N) {p1 p2 τ : ℝ} (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hτ : 0 ≤ τ) :
    let ν := P1.data.activity.ν
    mindActivity (P2.state (p2 + τ)) i - mindActivity (P1.state (p1 + τ)) i =
      Real.exp (-ν * τ) * (mindActivity (P2.state p2) i - mindActivity (P1.state p1) i) +
      ν * ((∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) * runTarget P2 i (p2 + u)) -
        ∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) * runTarget P1 i (p1 + u)) +
      (expFilter ν (fun u ↦ P2.driver u.toNNReal (.inr (.inl i))) p2 τ -
        expFilter ν (fun u ↦ P1.driver u.toNNReal (.inr (.inl i))) p1 τ) +
      (expFilter ν (fun u ↦ P2.realPush u i) p2 τ -
        expFilter ν (fun u ↦ P1.realPush u i) p1 τ) := by
  intro ν
  have h2 := run_activity_shift P2 i hp2 hτ
  have h1 := run_activity_shift P1 i hp1 hτ
  have hν : P2.data.activity.ν = ν := by rw [hd]
  rw [hν] at h2
  rw [h1, h2]
  ring

/-! ### The probe's recall test: thresholds and order -/

/-- RC2 (RC2.5): the held target an entering activity x needs to reach α within a probe of duration
ℓ, (α-e^{-νℓ}x)/(1-e^{-νℓ}). -/
def probeNeed (ν α x ℓ : ℝ) : ℝ := (α - Real.exp (-ν * ℓ) * x) / (1 - Real.exp (-ν * ℓ))

/-- RC2: the need exceeds α by e^{-νℓ}(α-x)/(1-e^{-νℓ}). -/
theorem probeNeed_eq {ν α x ℓ : ℝ} (hν : 0 < ν) (hℓ : 0 < ℓ) :
    probeNeed ν α x ℓ = α + (α - x) / (Real.exp (ν * ℓ) - 1) := by
  have hE : Real.exp (-ν * ℓ) * Real.exp (ν * ℓ) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 : 1 < Real.exp (ν * ℓ) := Real.one_lt_exp_iff.mpr (mul_pos hν hℓ)
  have h2 : Real.exp (-ν * ℓ) < 1 := by
    have := Real.exp_lt_exp.mpr (show -ν * ℓ < 0 by nlinarith)
    rwa [Real.exp_zero] at this
  have hA : Real.exp (ν * ℓ) - 1 ≠ 0 := by linarith
  have hB : 1 - Real.exp (-ν * ℓ) ≠ 0 := by linarith
  have hEne : Real.exp (-ν * ℓ) = (Real.exp (ν * ℓ))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  unfold probeNeed
  rw [div_eq_iff hB, add_mul, div_mul_eq_mul_div, eq_comm, ← sub_eq_zero]
  rw [hEne] at hB ⊢
  have hX : Real.exp (ν * ℓ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

/-- RC2: with an entering activity below α the need is positive, strictly decreasing in the probe's
duration and in the entering activity. -/
theorem probeNeed_order {ν α x : ℝ} (hν : 0 < ν) (hxα : x < α) :
    (∀ ℓ, 0 < ℓ → α < probeNeed ν α x ℓ) ∧
    (∀ ℓ1 ℓ2, 0 < ℓ1 → ℓ1 < ℓ2 → probeNeed ν α x ℓ2 < probeNeed ν α x ℓ1) ∧
    (∀ ℓ x', 0 < ℓ → x' < x → probeNeed ν α x ℓ < probeNeed ν α x' ℓ) := by
  have hden (ℓ : ℝ) (hℓ : 0 < ℓ) : 0 < Real.exp (ν * ℓ) - 1 := by
    have := Real.one_lt_exp_iff.mpr (mul_pos hν hℓ); linarith
  refine ⟨fun ℓ hℓ ↦ ?_, fun ℓ1 ℓ2 h1 h12 ↦ ?_, fun ℓ x' hℓ hx' ↦ ?_⟩
  · rw [probeNeed_eq hν hℓ]
    have := div_pos (sub_pos.mpr hxα) (hden ℓ hℓ)
    linarith
  · rw [probeNeed_eq hν h1, probeNeed_eq hν (h1.trans h12)]
    have hmono : Real.exp (ν * ℓ1) - 1 < Real.exp (ν * ℓ2) - 1 := by
      have := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h12 hν); linarith
    have := div_lt_div_of_pos_left (sub_pos.mpr hxα) (hden ℓ1 h1) hmono
    linarith
  · rw [probeNeed_eq hν hℓ, probeNeed_eq hν hℓ]
    have := div_lt_div_of_pos_right (show α - x < α - x' by linarith) (hden ℓ hℓ)
    linarith

/-- RC2 (RC2.5 and paragraph 1's causes): with entering activity 0 ≤ x < α, a probe of duration ℓ >
0, support X ≥ 0, load G > 0 and gate g > 0, the held-target test need ≤ X/(X+G)-g holds exactly
when the load is at most X(1-g-need)/(g+need); exactly when g+need < 1 and the support is at least
G(g+need)/(1-g-need); exactly when c=X/(X+G)-g exceeds α and the duration is at least
ν⁻¹log((c-x)/(c-α)); and exactly when the entering activity is at least α-(c-α)(e^{νℓ}-1). -/
theorem probe_thresholds {ν α x ℓ X G g : ℝ} (hν : 0 < ν) (hℓ : 0 < ℓ) (hx : 0 ≤ x)
    (hxα : x < α) (hX : 0 ≤ X) (hG : 0 < G) (hg : 0 < g) :
    let need := probeNeed ν α x ℓ
    let c := X / (X + G) - g
    (need ≤ c ↔ G ≤ X * (1 - g - need) / (g + need)) ∧
    (need ≤ c ↔ g + need < 1 ∧ G * (g + need) / (1 - g - need) ≤ X) ∧
    (need ≤ c ↔ α < c ∧ ν⁻¹ * Real.log ((c - x) / (c - α)) ≤ ℓ) ∧
    (need ≤ c ↔ α - (c - α) * (Real.exp (ν * ℓ) - 1) ≤ x) := by
  intro need c
  have hneed : α < need := (probeNeed_order hν hxα).1 ℓ hℓ
  have hα : 0 < α := lt_of_le_of_lt hx hxα
  have hgn : 0 < g + need := by linarith
  have hpool : 0 < X + G := by linarith
  have hshare : need ≤ c ↔ (g + need) * (X + G) ≤ X := by
    simp only [c]
    rw [le_sub_iff_add_le, le_div_iff₀ hpool, add_comm need g]
  have hE1 : 1 < Real.exp (ν * ℓ) := Real.one_lt_exp_iff.mpr (mul_pos hν hℓ)
  have hneq := probeNeed_eq (α := α) (x := x) hν hℓ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hshare, le_div_iff₀ hgn]
    constructor <;> intro h <;> nlinarith
  · rw [hshare]
    constructor
    · intro h
      have hlt : g + need < 1 := by
        by_contra hc
        push Not at hc
        nlinarith
      refine ⟨hlt, ?_⟩
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · rintro ⟨hlt, h⟩
      rw [div_le_iff₀ (by linarith)] at h
      nlinarith
  · -- need ≤ c ⟺ (α-x)/(e^{νℓ}-1) ≤ c-α
    have hD : 0 < Real.exp (ν * ℓ) - 1 := by linarith
    have hkey : need ≤ c ↔ α - x ≤ (c - α) * (Real.exp (ν * ℓ) - 1) := by
      change probeNeed ν α x ℓ ≤ c ↔ _
      rw [hneq, ← le_sub_iff_add_le', div_le_iff₀ hD]
    rw [hkey]
    constructor
    · intro h
      have hcα : α < c := by
        by_contra hc
        push Not at hc
        nlinarith
      refine ⟨hcα, ?_⟩
      have hcx : 0 < c - x := by linarith
      have hq : 0 < (c - x) / (c - α) := div_pos hcx (by linarith)
      rw [inv_mul_le_iff₀ hν, Real.log_le_iff_le_exp hq, div_le_iff₀ (by linarith)]
      nlinarith
    · rintro ⟨hcα, h⟩
      have hcx : 0 < c - x := by linarith
      have hq : 0 < (c - x) / (c - α) := div_pos hcx (by linarith)
      rw [inv_mul_le_iff₀ hν, Real.log_le_iff_le_exp hq, div_le_iff₀ (by linarith)] at h
      nlinarith
  · have hD : 0 < Real.exp (ν * ℓ) - 1 := by linarith
    change probeNeed ν α x ℓ ≤ c ↔ _
    rw [hneq, ← le_sub_iff_add_le', div_le_iff₀ hD]
    constructor <;> intro h <;> linarith

variable {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}

/-- RC2 (RC2.5, paragraph 3): on a probe [p,p+ℓ] of a verified continuing reference on which the
complete support X and load G are constant, entering below α, the reference reaches α in the probe
exactly when the need is at most X/(X+G)-g. -/
theorem LearningReference.constant_probe (R : LearningReference d H) (i : Fin N)
    {p ℓ X G α : ℝ} (hp : 0 ≤ p) (hℓ : 0 < ℓ) (hpℓ : p + ℓ ≤ H)
    (hconst : ∀ s ∈ Ioc p (p + ℓ), R.useful i s = X ∧ R.rest i s = G)
    (hentry : mindActivity (R.path.IccExtend H.coe_nonneg p) i < α) :
    ((∃ τ ∈ Icc 0 ℓ, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) ↔
      probeNeed d.activity.ν α (mindActivity (R.path.IccExtend H.coe_nonneg p) i) ℓ ≤
        X / (X + G) - d.activity.g) := by
  set ν := d.activity.ν with hνd
  set g := d.activity.g with hgd
  set xs := mindActivity (R.path.IccExtend H.coe_nonneg p) i with hxsd
  set need := probeNeed ν α xs ℓ with hneedd
  have hν : 0 < ν := d.activity.ν_pos
  have hxs : 0 ≤ xs := (R.physical _).1 i
  have hneed : α < need := (probeNeed_order hν hentry).1 ℓ hℓ
  have hα : 0 < α := lt_of_le_of_lt hxs hentry
  have he1 : Real.exp (-ν * ℓ) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -ν * ℓ < 0 by nlinarith)
    rwa [Real.exp_zero] at h
  have hden : 0 < 1 - Real.exp (-ν * ℓ) := by linarith
  set Tc := max (X / (X + G) - g) 0 with hTc
  have htarget : ∀ s ∈ Ioc p (p + ℓ), R.target i s = Tc := by
    intro s hs
    rw [R.target_share i s, (hconst s hs).1, (hconst s hs).2]
  have hval (τ : ℝ) (hτ : τ ∈ Icc 0 ℓ) :
      mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i =
        Tc + (xs - Tc) * Real.exp (-ν * τ) := by
    have h := learningReference_activity_const R i (c := Tc) hp (le_add_of_nonneg_right hτ.1)
      (by linarith [hτ.2]) (fun s hs ↦ htarget s ⟨hs.1, hs.2.trans (by linarith [hτ.2])⟩)
    change R.path.IccExtend H.coe_nonneg (p + τ) (.inr (.inl i)) = _
    rw [h, add_sub_cancel_left]
    rfl
  have hα' : α = need * (1 - Real.exp (-ν * ℓ)) + xs * Real.exp (-ν * ℓ) := by
    have : need * (1 - Real.exp (-ν * ℓ)) = α - Real.exp (-ν * ℓ) * xs :=
      div_mul_cancel₀ _ hden.ne'
    linarith
  have hrecall : (∃ τ ∈ Icc 0 ℓ, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) ↔
      need ≤ Tc := by
    constructor
    · rintro ⟨τ, hτ, h⟩
      rw [hval τ hτ] at h
      by_contra hlt
      push Not at hlt
      have heτ : Real.exp (-ν * ℓ) ≤ Real.exp (-ν * τ) :=
        Real.exp_le_exp.mpr (by nlinarith [hτ.2])
      have heτ1 : Real.exp (-ν * τ) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hτ.1]
      rcases le_or_gt Tc xs with hx | hx
      · nlinarith
      · nlinarith
    · intro h
      refine ⟨ℓ, ⟨hℓ.le, le_rfl⟩, ?_⟩
      rw [hval ℓ ⟨hℓ.le, le_rfl⟩]
      nlinarith
  rw [hrecall]
  constructor
  · intro h
    rcases le_max_iff.mp h with h | h
    · exact h
    · linarith
  · intro h
    exact le_max_of_le_left h

/-- RC2 (paragraph 1's third cause): for two verified continuing references of one drift and two
probes [p1,p1+ℓ1], [p2,p2+ℓ2] with ℓ2 ≤ ℓ1, if the second probe's entering activity is at most the
first's and its share X/(X+G) at every elapsed time is at most the first's, its probe margin is at
most the first's: a lower entering activity or a shorter probe never helps the same support. -/
theorem LearningReference.probeMargin_mono (R1 R2 : LearningReference d H) (i : Fin N)
    {α p1 p2 ℓ1 ℓ2 : ℝ} (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hℓ2 : 0 ≤ ℓ2) (h12 : ℓ2 ≤ ℓ1)
    (hH1 : p1 + ℓ1 ≤ H) (hH2 : p2 + ℓ2 ≤ H)
    (hentry : mindActivity (R2.path.IccExtend H.coe_nonneg p2) i ≤
      mindActivity (R1.path.IccExtend H.coe_nonneg p1) i)
    (hshare : ∀ u ∈ Icc 0 ℓ2, R2.useful i (p2 + u) / (R2.useful i (p2 + u) + R2.rest i (p2 + u)) ≤
      R1.useful i (p1 + u) / (R1.useful i (p1 + u) + R1.rest i (p1 + u))) :
    R2.probeMargin i α p2 ℓ2 ≤ R1.probeMargin i α p1 ℓ1 := by
  have hν : 0 < d.activity.ν := d.activity.ν_pos
  have hℓ1 : 0 ≤ ℓ1 := hℓ2.trans h12
  obtain ⟨-, -, τ, hτ, heq⟩ := R2.probeMargin_spec i α p2 ℓ2 hℓ2
  obtain ⟨-, hle1, -⟩ := R1.probeMargin_spec i α p1 ℓ1 hℓ1
  have hτ1 : τ ∈ Icc 0 ℓ1 := ⟨hτ.1, hτ.2.trans h12⟩
  have hint (R : LearningReference d H) (p : ℝ) (hp : 0 ≤ p) (hpH : p + τ ≤ H) :
      IntervalIntegrable (fun u ↦ Real.exp (-d.activity.ν * (τ - u)) *
        max (R.useful i (p + u) / (R.useful i (p + u) + R.rest i (p + u)) - d.activity.g) 0)
        volume 0 τ := by
    have hT := (learningReference_target_integrable R i).mono_set (show uIcc p (p + τ) ⊆
      uIcc 0 (H : ℝ) by
        rw [uIcc_of_le (by linarith [hτ.1]), uIcc_of_le H.coe_nonneg]
        exact Icc_subset_Icc hp hpH)
    have hs := hT.comp_add_left p
    simp only [sub_self, add_sub_cancel_left] at hs
    have hc : ContinuousOn (fun u : ℝ ↦ Real.exp (-d.activity.ν * (τ - u))) (uIcc 0 τ) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn
    refine (hs.continuousOn_mul hc).congr ?_
    intro u _
    simp only [R.target_share i (p + u)]
  have hτH2 : p2 + τ ≤ H := by linarith [hτ.2]
  have hτH1 : p1 + τ ≤ H := by linarith [hτ1.2]
  have h2 := R2.activity_from i hp2 hτ.1 hτH2
  have h1 := R1.activity_from i hp1 hτ.1 hτH1
  have hmono : (∫ u in (0:ℝ)..τ, Real.exp (-d.activity.ν * (τ - u)) *
      max (R2.useful i (p2 + u) / (R2.useful i (p2 + u) + R2.rest i (p2 + u)) - d.activity.g) 0) ≤
      ∫ u in (0:ℝ)..τ, Real.exp (-d.activity.ν * (τ - u)) *
        max (R1.useful i (p1 + u) / (R1.useful i (p1 + u) + R1.rest i (p1 + u)) - d.activity.g)
          0 := by
    apply intervalIntegral.integral_mono_on hτ.1 (hint R2 p2 hp2 hτH2) (hint R1 p1 hp1 hτH1)
    intro u hu
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact max_le_max (by linarith [hshare u ⟨hu.1, hu.2.trans hτ.2⟩]) le_rfl
  have hact : mindActivity (R2.path.IccExtend H.coe_nonneg (p2 + τ)) i ≤
      mindActivity (R1.path.IccExtend H.coe_nonneg (p1 + τ)) i := by
    rw [h2, h1]
    have := mul_le_mul_of_nonneg_left hentry (Real.exp_pos (-d.activity.ν * τ)).le
    nlinarith [mul_le_mul_of_nonneg_left hmono hν.le]
  have := hle1 τ hτ1
  linarith

end
end MindFormal
