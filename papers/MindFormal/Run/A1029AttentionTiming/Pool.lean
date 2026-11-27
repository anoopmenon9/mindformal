/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1029AttentionTiming.Clock
import MindFormal.Run.RestartedActivity
set_option linter.style.header false

/-! Paper 2, attention timing, §3: what the common pool can change. The shared denominator keeps
the order of transformed inputs in the targets; on the run, a maintained input order with a shared
activity innovation keeps the activity order pathwise, so with an activity-ordered read and tie
precedence the rival never wins. Loss of qualification (9) and a change of numerator order (10)
have their own tests. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

section Algebra

variable {N : ℕ}

theorem pool_pos' (σ : ℝ) (J : Fin N → ℝ) (hσ : 0 < σ) (hJ : ∀ k, 0 ≤ J k) :
    0 < pool σ J :=
  add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun k _ ↦ hJ k)

/-- (8): with the common pool, a larger transformed input never has the smaller target. -/
theorem target_mono (σ g : ℝ) (J : Fin N → ℝ) (hσ : 0 < σ) (hJ : ∀ k, 0 ≤ J k) {i j : Fin N}
    (h : J j ≤ J i) : normalizedTarget σ g J j ≤ normalizedTarget σ g J i := by
  unfold normalizedTarget
  have hP := pool_pos' σ J hσ hJ
  exact max_le_max (by linarith [div_le_div_of_nonneg_right h hP.le]) le_rfl

/-- When both targets are positive their difference is `(J_i − J_j)/P`. -/
theorem target_sub (σ g : ℝ) (J : Fin N → ℝ) {i j : Fin N}
    (hj : g ≤ J j / pool σ J) (hji : J j ≤ J i) (hP : 0 < pool σ J) :
    normalizedTarget σ g J i - normalizedTarget σ g J j = (J i - J j) / pool σ J := by
  unfold normalizedTarget
  have hi : g ≤ J i / pool σ J := hj.trans (div_le_div_of_nonneg_right hji hP.le)
  rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_div]
  ring

theorem positive_part_increment {g x y x' y' : ℝ} (hxy : x ≤ y) (hx : x ≤ x') (hy : y ≤ y')
    (hl : y - x ≤ y' - x') :
    max (y - g) 0 - max (x - g) 0 ≤ max (y' - g) 0 - max (x' - g) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- Raising only other pool inputs, `J_i, J_j` fixed, shrinks the nonnegative target difference,
possibly to zero; it never reverses it. -/
theorem other_inputs (σ g : ℝ) (J J' : Fin N → ℝ) (hσ : 0 < σ) (hJ : ∀ k, 0 ≤ J k)
    {i j : Fin N} (hi : J' i = J i) (hj : J' j = J j) (hle : ∀ k, J k ≤ J' k)
    (hji : J j ≤ J i) :
    0 ≤ normalizedTarget σ g J' i - normalizedTarget σ g J' j ∧
      normalizedTarget σ g J' i - normalizedTarget σ g J' j ≤
        normalizedTarget σ g J i - normalizedTarget σ g J j := by
  have hJ' : ∀ k, 0 ≤ J' k := fun k ↦ (hJ k).trans (hle k)
  have hP := pool_pos' σ J hσ hJ
  have hP' := pool_pos' σ J' hσ hJ'
  have hPP : pool σ J ≤ pool σ J' := by
    unfold pool; linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hle k]
  refine ⟨sub_nonneg.mpr (target_mono σ g J' hσ hJ' (by rw [hi, hj]; exact hji)), ?_⟩
  unfold normalizedTarget
  rw [hi, hj]
  set u := 1 / pool σ J
  set u' := 1 / pool σ J'
  have hu' : 0 ≤ u' := by positivity
  have huu : u' ≤ u := one_div_le_one_div_of_le hP hPP
  have e1 : J i / pool σ J = J i * u := by rw [div_eq_mul_one_div]
  have e2 : J j / pool σ J = J j * u := by rw [div_eq_mul_one_div]
  have e3 : J i / pool σ J' = J i * u' := by rw [div_eq_mul_one_div]
  have e4 : J j / pool σ J' = J j * u' := by rw [div_eq_mul_one_div]
  rw [e1, e2, e3, e4]
  have := positive_part_increment (g := g) (x := J j * u') (y := J j * u) (x' := J i * u')
    (y' := J i * u) (mul_le_mul_of_nonneg_left huu (hJ j))
    (mul_le_mul_of_nonneg_right hji hu') (mul_le_mul_of_nonneg_right hji (hu'.trans huu))
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hji) (sub_nonneg.mpr huu)])
  linarith

end Algebra

section Run

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The transformed input `J_i = ψ(I_i)` of content `i` on the run at time `s`. -/
def runInput (G : PhysicalGlobalData N n T Λ) (s : ℝ) (i : Fin N) : ℝ :=
  assembledInputs G.data (G.input s) (G.pulse s) (G.state s) i

theorem runInput_nonneg (G : PhysicalGlobalData N n T Λ) (s : ℝ) (i : Fin N) :
    0 ≤ runInput G s i := G.data.transform.nonneg _

theorem run_target_mono (G : PhysicalGlobalData N n T Λ) {s : ℝ} {i j : Fin N}
    (h : runInput G s j ≤ runInput G s i) : G.target j s ≤ G.target i s :=
  target_mono _ _ _ G.data.activity.σ_pos (runInput_nonneg G s) h

/-- The push of a content stays flat on `[a, t]` when its activity is positive on `(a, t]`. -/
theorem push_flat (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a t : ℝ} (ha : 0 ≤ a)
    (hat : a ≤ t) (hpos : ∀ s ∈ Ioc a t, 0 < mindActivity (G.state s) i) :
    G.realPush a i = G.realPush t i := by
  have hrefl := physicalGlobal_reflection_field G i
  rcases eq_or_lt_of_le hat with he | hlt
  · rw [he]
  · have hflat (u : ℝ) (hu : u ∈ Ioc a t) : G.realPush u i = G.realPush t i :=
      hrefl.2.2.2 u t (ha.trans hu.1.le) hu.2
        (fun v hv ↦ hpos v ⟨lt_of_lt_of_le hu.1 hv.1, hv.2⟩)
    have hcont : ContinuousWithinAt (fun u ↦ G.realPush u i) (Ioi a) a :=
      ((continuous_apply i).comp G.realPush.continuous).continuousWithinAt
    have hlim : Filter.Tendsto (fun u ↦ G.realPush u i) (nhdsWithin a (Ioi a))
        (nhds (G.realPush t i)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
      exact (hflat u ⟨hu.1, hu.2.le⟩).symm
    exact tendsto_nhds_unique hcont hlim

/-- **The pool cannot reverse the order, pathwise.** On a window `[a, t₁]` of any complete run,
if the transformed input of `i` stays at least that of `j`, `x_i(a) ≥ x_j(a)`, and the two activity
innovations have identical increments, then `x_i ≥ x_j` throughout; the reflection at zero is
kept. -/
theorem no_overtake (G : PhysicalGlobalData N n T Λ) {i j : Fin N} {a t₁ : ℝ} (ha : 0 ≤ a)
    (hJ : ∀ s ∈ Icc a t₁, runInput G s j ≤ runInput G s i)
    (hx : mindActivity (G.state a) j ≤ mindActivity (G.state a) i)
    (hξ : ∀ s ∈ Icc a t₁,
      G.driver s.toNNReal (.inr (.inl j)) - G.driver a.toNNReal (.inr (.inl j)) =
        G.driver s.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))) :
    ∀ s ∈ Icc a t₁, mindActivity (G.state s) j ≤ mindActivity (G.state s) i := by
  intro s hs
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  set x : Fin N → ℝ → ℝ := fun k r ↦ mindActivity (G.state r) k
  have hxc (k : Fin N) : Continuous (x k) := (continuous_apply _).comp G.state.continuous
  have hxnn (k : Fin N) (r : ℝ) : 0 ≤ x k r := (G.realPath r).property.1 k
  let w : ℝ → ℝ := fun r ↦ x j r - x i r
  let D : ℝ → ℝ := fun r ↦ ν * (G.target j r - G.target i r - w r)
  have hTi (k : Fin N) (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) :
      IntervalIntegrable (G.target k) volume p q :=
    (G.target_integrable k (hp.trans hpq)).mono_set (by
      rw [uIcc_of_le hpq, uIcc_of_le (hp.trans hpq)]; exact Icc_subset_Icc hp le_rfl)
  have hDint (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) : IntervalIntegrable D volume p q :=
    (((hTi j p q hp hpq).sub (hTi i p q hp hpq)).sub
      (((hxc j).sub (hxc i)).intervalIntegrable p q)).const_mul ν
  have hw := barrier_upper_le (b := 0) hs.1 w D (fun _ ↦ 0) (fun _ ↦ 0)
    (((hxc j).sub (hxc i)).continuousOn) (hDint a s ha hs.1) intervalIntegrable_const
    (fun _ _ ↦ le_refl (0 : ℝ)) (fun _ _ ↦ by simp)
    (fun a' ha' hpos ↦ by
      have ha0 : 0 ≤ a' := ha.trans ha'.1
      have hj := G.activity_increment j ha0 ha'.2
      have hi := G.activity_increment i ha0 ha'.2
      have hflat : G.realPush a' j = G.realPush s j :=
        push_flat G j ha0 ha'.2 fun r hr ↦ by
          have := hpos r hr; have := hxnn i r; simp only [w] at *; linarith
      have hmono : G.realPush a' i ≤ G.realPush s i :=
        (physicalGlobal_reflection_field G i).2.2.1 (mem_Ici.mpr ha0)
          (mem_Ici.mpr (ha0.trans ha'.2)) ha'.2
      have hnoise : G.driver s.toNNReal (.inr (.inl j)) - G.driver a'.toNNReal (.inr (.inl j)) =
          G.driver s.toNNReal (.inr (.inl i)) - G.driver a'.toNNReal (.inr (.inl i)) := by
        have h1 := hξ s hs
        have h2 := hξ a' ⟨ha'.1, ha'.2.trans hs.2⟩
        linarith
      have hint : (∫ r in a'..s, D r) = (∫ r in a'..s, ν * (G.target j r - x j r)) -
          ∫ r in a'..s, ν * (G.target i r - x i r) := by
        rw [← intervalIntegral.integral_sub]
        · congr 1; funext r; simp only [D, w]; ring
        · exact ((hTi j a' s ha0 ha'.2).sub ((hxc j).intervalIntegrable _ _)).const_mul ν
        · exact ((hTi i a' s ha0 ha'.2).sub ((hxc i).intervalIntegrable _ _)).const_mul ν
      change x j s - x i s - (x j a' - x i a') ≤ (∫ r in a'..s, D r) + (0 - 0)
      change x j s - x j a' = _ at hj
      change x i s - x i a' = _ at hi
      rw [hint]
      linarith)
    (fun r hr hpos ↦ by
      have hT := run_target_mono G (hJ r ⟨hr.1, hr.2.trans hs.2⟩)
      simp only [D]
      nlinarith)
    (by simp only [w]; linarith)
  simp only [intervalIntegral.integral_zero, mul_zero, add_zero] at hw
  simp only [w] at hw
  linarith

/-- With an activity-ordered read (nondecreasing in activity, as admission requires) and either
an activity-only read or identical value contributions, a rival no more active than an incumbent
earlier in the tie order is never the qualifying winner. -/
theorem rival_not_winner (G : PhysicalGlobalData N n T Λ)
    (hmono : ∀ v, Monotone (fun x : ℝ≥0 ↦ G.reads.attention ⟨(x, v), x.coe_nonneg⟩))
    {i j : Fin N} (hij : i < j) {s : ℝ}
    (hx : mindActivity (G.state s) j ≤ mindActivity (G.state s) i)
    (hv : (∀ (x : ℝ≥0) v v', G.reads.attention ⟨(x, v), x.coe_nonneg⟩ =
        G.reads.attention ⟨(x, v'), x.coe_nonneg⟩) ∨
      mindValue (G.state s) j = mindValue (G.state s) i) :
    ¬ NativeWinner (focusGuard G s) (focusScore G s) j := by
  rw [focusGuard, focusScore, wins_iff_aware]
  rintro ⟨hxj, hyj, hle, hlt⟩
  set p := G.realPath s
  have hpx (k : Fin N) : mindActivity p.val k = mindActivity (G.state s) k := rfl
  have hpv (k : Fin N) : mindValue p.val k = mindValue (G.state s) k := rfl
  have hY : G.reads.attention (physicalReadState j p) ≤
      G.reads.attention (physicalReadState i p) := by
    let xj : ℝ≥0 := ⟨mindActivity p.val j, p.property.1 j⟩
    let xi : ℝ≥0 := ⟨mindActivity p.val i, p.property.1 i⟩
    have hxx : xj ≤ xi := by
      change mindActivity p.val j ≤ mindActivity p.val i; rw [hpx, hpx]; exact hx
    have h1 : physicalReadState j p = ⟨((xj : ℝ), mindValue p.val j), xj.coe_nonneg⟩ := rfl
    have h2 : physicalReadState i p = ⟨((xi : ℝ), mindValue p.val i), xi.coe_nonneg⟩ := rfl
    rw [h1, h2]
    rcases hv with hv | hv
    · rw [hv xj (mindValue p.val j) (mindValue p.val i)]
      exact hmono _ hxx
    · rw [hpv, hpv, hv]
      exact hmono _ hxx
  have hxi : G.reads.awarenessBar ≤ mindActivity p.val i := hxj.trans hx
  exact absurd (hlt i hxi hij) (not_lt.mpr hY)

/-- (9): an upper target bound `T⁺` and an innovation excursion `h` on a window give
`x_i(t) ≤ T⁺ + (x_i(a) − T⁺)e^{−ν(t−a)} + 4h`; when `T⁺ + 4h < α ≤ x_i(a)` the content falls
below awareness after `ν⁻¹ log((x_i(a) − T⁺)/(α − T⁺ − 4h))`, and then cannot qualify. -/
theorem awareness_loss (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a t Tp h : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hTp : 0 ≤ Tp) (hh : 0 ≤ h)
    (hT : ∀ r ∈ Ioc a t, G.target i r ≤ Tp)
    (hξ : ∀ r ∈ Icc a t, |G.driver r.toNNReal (.inr (.inl i)) -
      G.driver a.toNNReal (.inr (.inl i))| ≤ h) :
    mindActivity (G.state t) i ≤
        Tp + (mindActivity (G.state a) i - Tp) * Real.exp (-G.data.activity.ν * (t - a)) + 4 * h ∧
      (Tp + 4 * h < G.reads.awarenessBar → G.reads.awarenessBar ≤ mindActivity (G.state a) i →
        G.data.activity.ν⁻¹ * Real.log ((mindActivity (G.state a) i - Tp) /
          (G.reads.awarenessBar - Tp - 4 * h)) < t - a →
        mindActivity (G.state t) i < G.reads.awarenessBar ∧
          focusGuard G t i < 0) := by
  have hb := (G.activity_from_bounds i ha hat le_rfl hTp hTp hh
    (fun r hr ↦ ⟨(G.target_bounds i r).1, hT r hr⟩) hξ).2
  unfold referenceActivity at hb
  have hup : mindActivity (G.state t) i ≤
      Tp + (mindActivity (G.state a) i - Tp) * Real.exp (-G.data.activity.ν * (t - a)) + 4 * h := by
    linarith
  refine ⟨hup, fun hα hx0 hlog ↦ ?_⟩
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  set α := G.reads.awarenessBar
  have hpos : 0 < α - Tp - 4 * h := by linarith
  have hnum : 0 < mindActivity (G.state a) i - Tp := by linarith
  have hlt : (mindActivity (G.state a) i - Tp) * Real.exp (-ν * (t - a)) < α - Tp - 4 * h := by
    have h1 : Real.log ((mindActivity (G.state a) i - Tp) / (α - Tp - 4 * h)) < ν * (t - a) := by
      have := mul_lt_mul_of_pos_left hlog hν
      rwa [← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul] at this
    have h2 : (mindActivity (G.state a) i - Tp) / (α - Tp - 4 * h) < Real.exp (ν * (t - a)) := by
      rw [← Real.exp_log (div_pos hnum hpos)]; exact Real.exp_lt_exp.mpr h1
    rw [div_lt_iff₀ hpos] at h2
    have he : Real.exp (-ν * (t - a)) * Real.exp (ν * (t - a)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hepos := Real.exp_pos (-ν * (t - a))
    nlinarith
  have hxt : mindActivity (G.state t) i < α := by linarith
  refine ⟨hxt, ?_⟩
  rw [focusGuard, focus_guard]
  exact lt_of_le_of_lt (min_le_left _ _) (by
    change mindActivity (G.state t) i - α < 0; linarith)

end Run

section Numerators

variable {N n : ℕ} {T Λ : Type*}

/-- (10): with residue `−χ r(λ)`, drive `u + d_q q`, equal external inputs and the incumbent
`i` attended (`q_i = 1`, `q_j = 0`), the raw input difference is
`I_j − I_i = χ (r_i − r_j) − d_q + Σ_ℓ (W_{jℓ} − W_{iℓ}) x_ℓ`; a positive right side reverses the
raw order, and then the transformed inputs and the targets are reordered too. -/
theorem input_difference (d : MindDriftData (Fin N) n T Λ) (χ dq : ℝ)
    (l : Λ) (hres : ∀ r, d.residue r = -χ * r l) (hdrive : ∀ u q v, d.drive u q v = u + dq * q)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) {i j : Fin N} (hu : u i = u j)
    (hqi : q i = 1) (hqj : q j = 0) :
    let I := rawInput (fun k ↦ d.drive (u k) (q k) (mindValue s k))
      (fun k ↦ d.residue (mindTrace s k)) (mindRelation s) (mindActivity s)
    I j - I i = χ * (mindTrace s i l - mindTrace s j l) - dq +
        ∑ k, (mindRelation s j k - mindRelation s i k) * mindActivity s k ∧
      (0 < χ * (mindTrace s i l - mindTrace s j l) - dq +
          ∑ k, (mindRelation s j k - mindRelation s i k) * mindActivity s k →
        I i < I j ∧ assembledInputs d u q s i ≤ assembledInputs d u q s j ∧
        (0 < d.activity.σ → normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i ≤
          normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) j)) := by
  intro I
  have hdiff : I j - I i = χ * (mindTrace s i l - mindTrace s j l) - dq +
      ∑ k, (mindRelation s j k - mindRelation s i k) * mindActivity s k := by
    simp only [I, rawInput, hres, hdrive, hqi, hqj, hu, Finset.sum_sub_distrib, sub_mul]
    ring
  refine ⟨hdiff, fun hpos ↦ ?_⟩
  have hlt : I i < I j := by linarith
  have hJ : assembledInputs d u q s i ≤ assembledInputs d u q s j := by
    unfold assembledInputs
    change d.transform.ψ (I i) ≤ d.transform.ψ (I j)
    by_cases h0 : I i ≤ 0
    · rw [d.transform.zero_of_nonpos _ h0]; exact d.transform.nonneg _
    · exact (d.transform.increasing (lt_of_not_ge h0) (lt_trans (lt_of_not_ge h0) hlt) hlt).le
  exact ⟨hlt, hJ, fun hσ ↦ target_mono _ _ _ hσ (fun k ↦ d.transform.nonneg _) hJ⟩

end Numerators

end
end MindFormal.A1029AttentionTiming
