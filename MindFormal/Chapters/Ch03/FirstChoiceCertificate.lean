import MindFormal.Chapters.Ch03.LargestFirst
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
03.19 (OC4), (OC10)–(OC13): the reference winner is the first act by the horizon, on the actual run,
with the exact certificate. The held reference x̄ starts at the start's activities and holds the
start's links, values and traces with no focus in I's target, under the prescribed input. Up to the
first act the box (OC10) closes (RP7) and the attention gate is unqualified on it (OC11), so no
focus pulse occurs; the sharp corridor of 02.20 keeps every activity within E_x = (A₀ +
A₁b)e^{νk_*L} of x̄ (OC12) and every value within E_v = K_vL + b of the start's, so every output
read is within E_O = L_xE_x + L_vE_v < μ of its reference read, on the event that every innovation
stays within b, whose mass is at least (OC4) by the per-coordinate Gaussian bound. On it no rival
qualifies before the horizon and the winner's read exceeds the bar at the horizon (OC13).
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The maximum norm of a value array is at most a common bound on its elements. -/
theorem valueArray_norm_le {v : Fin n → T → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b τ, |v b τ| ≤ c) : ‖v‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).mpr fun b ↦ (pi_norm_le_iff_of_nonneg hc).mpr fun τ ↦ by
    rw [Real.norm_eq_abs]; exact h b τ

omit [Fintype T] [Fintype Λ] in
/-- 02.12: V's guard of an output is its read minus the bar. -/
theorem guards_false_output (R : PhysicalNativeReads N n T) (y : PhysicalState N n T Λ)
    (i : Fin N) (h : R.outputs i = true) :
    R.guards false y i = R.output (physicalReadState i y) - R.actionBar := by
  simp [PhysicalNativeReads.guards, h]

omit [Fintype T] [Fintype Λ] in
/-- 02.12: V's guard of a content outside its output set is −1. -/
theorem guards_false_not_output (R : PhysicalNativeReads N n T) (y : PhysicalState N n T Λ)
    (i : Fin N) (h : R.outputs i = false) : R.guards false y i = -1 := by
  simp [PhysicalNativeReads.guards, h]

/-- 03.19 (OC4) under (OC10)–(OC13), THE REFERENCE WINNER ACTS FIRST ON AN EVENT, for any case of
noise. With the conditions of `first_choice_OC4`, on any event on which every coordinate's
innovation stays below b through L, the first native act is the reference winner by L. -/
theorem first_choice_OC4_of_event {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (s0 : PhysicalState N n T Λ) (hstart : ∀ z, experiment.start.state z = s0)
    (u : ℝ → Fin N → ℝ) (win : Fin N) {L : ℝ≥0}
    {μ KW Kv LD LR Lψ R lam b Lx Lv kstar A0 A1 : ℝ}
    (hL : 0 < (L : ℝ))
    (hz : ∀ i, mindActivity s0.val i ≤ 1 - experiment.data.toPhysicalNoiseData.data.activity.g)
    (hinput : ∀ z, ∀ t ∈ Icc (0 : ℝ) L, (∀ m s i,
      (((experiment.data.toPhysicalNoiseData.globalData z).native L false).search m).event =
        some (s, i) → t ≤ s) →
      (experiment.data.toPhysicalNoiseData.globalData z).input t = u t)
    (xb : ℝ → Fin N → ℝ)
    (hTb : ∀ i, IntervalIntegrable (fun w ↦ normalizedTarget
      experiment.data.toPhysicalNoiseData.data.activity.σ
      experiment.data.toPhysicalNoiseData.data.activity.g
      (assembledInputs experiment.data.toPhysicalNoiseData.data (u w) 0
        (heldState s0.val (xb w))) i) volume 0 L)
    (hxb : ∀ t ∈ Icc (0 : ℝ) L, ∀ i, xb t i =
      expConv experiment.data.toPhysicalNoiseData.data.activity.ν (mindActivity s0.val i)
        (fun w ↦ normalizedTarget experiment.data.toPhysicalNoiseData.data.activity.σ
          experiment.data.toPhysicalNoiseData.data.activity.g
          (assembledInputs experiment.data.toPhysicalNoiseData.data (u w) 0
            (heldState s0.val (xb w))) i) t)
    (hout : experiment.data.toPhysicalNoiseData.reads.outputs win = true)
    (hR1 : 1 ≤ R) (hr0 : ∀ i l, mindTrace s0.val i l ≤ R)
    (hC5 : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      experiment.data.toPhysicalNoiseData.reads.attention (physicalReadState i y) <
        experiment.data.toPhysicalNoiseData.reads.attentionBar)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ t ∈ Icc (0 : ℝ) L, ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalNoiseData.data (u t) q s
        (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ t ∈ Icc (0 : ℝ) L, ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalNoiseData.data (u t) q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hKWL : KW * L ≤ 1 / 2) (hKvL : Kv * L ≤ 1 / 2)
    (hLD : ∀ t ∈ Icc (0 : ℝ) L, ∀ (ℓ : Fin N) (v : Fin n → T → ℝ),
      (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ 1) →
      |experiment.data.toPhysicalNoiseData.data.drive (u t ℓ) 0 v -
        experiment.data.toPhysicalNoiseData.data.drive (u t ℓ) 0 (mindValue s0.val ℓ)| ≤
        LD * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ R) →
      |experiment.data.toPhysicalNoiseData.data.residue r -
        experiment.data.toPhysicalNoiseData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s', InCorridorBox s0.val 1 R 1 1 s → InCorridorBox s0.val 1 R 1 1 s' →
      ∀ t ∈ Icc (0 : ℝ) L, ∀ t' ∈ Icc (0 : ℝ) L, ∀ q q' : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data (u t) q s ℓ) -
        experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data (u t') q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalNoiseData.data (u t) q s ℓ -
          corridorRaw experiment.data.toPhysicalNoiseData.data (u t') q' s' ℓ|)
    (hLD0 : 0 ≤ LD) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hlam0 : 0 ≤ lam) (hlam : ∀ l, experiment.data.toPhysicalNoiseData.data.rate l ≤ lam)
    (hO : ∀ i (x x' : ℝ) (hx : 0 ≤ x) (hx' : 0 ≤ x'), x ≤ 1 → x' ≤ 1 →
      ∀ v : Fin n → T → ℝ, (∀ b τ, |v b τ - mindValue s0.val i b τ| ≤ 1) →
      |experiment.data.toPhysicalNoiseData.reads.output ⟨(x, v), hx⟩ -
        experiment.data.toPhysicalNoiseData.reads.output ⟨(x', mindValue s0.val i), hx'⟩| ≤
        Lx * |x - x'| + Lv * ‖v - mindValue s0.val i‖)
    (hLx0 : 0 ≤ Lx) (hLv0 : 0 ≤ Lv)
    (hwin : ∀ hx : 0 ≤ xb L win, experiment.data.toPhysicalNoiseData.reads.actionBar + μ ≤
      experiment.data.toPhysicalNoiseData.reads.output ⟨(xb L win, mindValue s0.val win), hx⟩)
    (hrivals : ∀ t ∈ Icc (0 : ℝ) L, ∀ j, j ≠ win →
      experiment.data.toPhysicalNoiseData.reads.outputs j = true → ∀ hx : 0 ≤ xb t j,
      experiment.data.toPhysicalNoiseData.reads.output ⟨(xb t j, mindValue s0.val j), hx⟩ ≤
        experiment.data.toPhysicalNoiseData.reads.actionBar - μ)
    (hk : kstar = Lψ / experiment.data.toPhysicalNoiseData.data.activity.σ *
      ∑ ℓ, ∑ j, |mindRelation s0.val ℓ j|)
    (hA0 : A0 = (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalNoiseData.data.activity.σ * L *
        (LD * Kv + LR * lam * R + (Fintype.card (Fin N) : ℝ) * KW))
    (hA1 : A1 = 2 + (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalNoiseData.data.activity.σ *
        (LD + (Fintype.card (Fin N) : ℝ)))
    (hEO : Lx * ((A0 + A1 * b) *
      Real.exp (experiment.data.toPhysicalNoiseData.data.activity.ν * kstar * L)) +
        Lv * (Kv * L + b) < μ)
    (hb : 0 < b) (hbg : b ≤ experiment.data.toPhysicalNoiseData.data.activity.g / 4)
    (good : Set Ω) (hgξ : ∀ z ∈ good,
      ∀ s ∈ Icc (0 : ℝ) (firstActTime (experiment.data.toPhysicalNoiseData.globalData z) L), ∀ c,
        |(experiment.data.toPhysicalNoiseData.globalData z).driver s.toNNReal c| < b) :
    ∀ z ∈ good, ∃ t ≤ (L : ℝ),
        (((experiment.data.toPhysicalNoiseData.globalData z).native L false).search 0).event =
          some (t, win) := by
  set S := experiment.data.toPhysicalNoiseData with hSdef
  set d := S.data with hd
  set ν := d.activity.ν with hνdef
  set g := d.activity.g with hgdef
  have hν : 0 < ν := d.activity.ν_pos
  have hg0 : 0 < g := d.activity.g_pos
  have hg1 : g < 1 := d.activity.g_lt_one
  intro z hz'
  -- one realization
  set G := S.globalData z with hGdef
  have h0 : G.state 0 = s0.val := by
    rw [physicalGlobal_state_zero]
    change (experiment.start.state z).val = s0.val
    rw [hstart z]
  set Y := G.native L false with hY
  -- the first act's time
  set t1 : ℝ := match (Y.search 0).event with | some p => p.1 | none => (L : ℝ) with ht1def
  have ht1 : t1 ∈ Icc (0 : ℝ) L := by
    simp only [ht1def]
    cases he : (Y.search 0).event with
    | none => exact ⟨L.coe_nonneg, le_rfl⟩
    | some p =>
      have hat := (Y.search 0).attained p.1 p.2 he
      rw [Y.initial_release] at hat
      exact ⟨hat.1, hat.2.1⟩
  have hbefore (t : ℝ) (ht : t ∈ Icc (0 : ℝ) t1) :
      ∀ m s i, (Y.search m).event = some (s, i) → t ≤ s := by
    intro m s i hm
    obtain ⟨p, hp0, -, hps⟩ := nativeSchedule_event_after_first Y hm
    have : t ≤ p.1 := by simp only [ht1def, hp0] at ht; exact ht.2
    linarith
  have hIL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) t1) : t ∈ Icc (0 : ℝ) L := ⟨ht.1, ht.2.trans ht1.2⟩
  have hinpEq : ∀ t ∈ Icc (0 : ℝ) t1, G.input t = u t := fun t ht ↦
    hinput z t (hIL t ht) (hbefore t ht)
  set Ureg : Set (Fin N → ℝ) := u '' Icc (0 : ℝ) L with hUreg
  have hinp : ∀ t ∈ Icc (0 : ℝ) t1, G.input t ∈ Ureg := fun t ht ↦ by
    rw [hinpEq t ht]; exact ⟨t, hIL t ht, rfl⟩
  have hξ : ∀ s ∈ Icc (0 : ℝ) t1, ∀ c, |G.driver s.toNNReal c| ≤ b :=
    fun s hs c ↦ (hgξ z hz' s hs c).le
  have hcx : ∀ i, max (mindActivity (G.state 0) i) (1 - g) + 2 * b ≤ 1 := by
    intro i
    rw [h0, max_eq_right (hz i)]
    linarith
  have hbox0 : ∀ s, InCorridorBox (G.state 0) 1 R 1 1 s → InCorridorBox s0.val 1 R 1 1 s := by
    intro s hs; rwa [h0] at hs
  have hKW' : ∀ s, InCorridorBox (G.state 0) 1 R 1 1 s → ∀ u' q : Fin N → ℝ, 0 ≤ u' →
      u' ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift G.data u' q s (.inl (i, j))| ≤ KW := by
    rintro s hs u' q _ ⟨t, ht, rfl⟩ hq
    exact hKW s (hbox0 s hs) t ht q hq
  have hKv' : ∀ s, InCorridorBox (G.state 0) 1 R 1 1 s → ∀ u' q : Fin N → ℝ, 0 ≤ u' →
      u' ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift G.data u' q s (.inr (.inr (.inl (i, b, τ))))| ≤ Kv := by
    rintro s hs u' q _ ⟨t, ht, rfl⟩ hq
    exact hKv s (hbox0 s hs) t ht q hq
  have hcW : KW * L + b < 1 := by linarith
  have hcv : Kv * L + b < 1 := by linarith
  have hr0' : ∀ i l, mindTrace (G.state 0) i l ≤ R := by rw [h0]; exact hr0
  have hbox := G.box_closure (t1 := t1) (H := L) ht1.2 hR1 hr0' hlam hKW0 hKv0
    hinp hKW' hKv' (fun s hs i ↦ hξ s hs _) (fun s hs i j ↦ hξ s hs _)
    (fun s hs i b τ ↦ hξ s hs _) hcW hcv hcx
  -- no focus pulse before the first act
  have hpulse : ∀ t ∈ Icc (0 : ℝ) t1, G.pulse t = 0 := by
    intro t ht
    funext i
    rw [physicalGlobal_native_focus_field G L t (hIL t ht) i]
    unfold nativeFocusPulse
    split_ifs with hP
    swap
    · rfl
    exfalso
    obtain ⟨m, s, hm, hst, -⟩ := hP
    have hat := ((G.native L true).search m).attained s i hm
    obtain ⟨p, -, hp0, hps⟩ := nativeSchedule_event_after_first (G.native L true) hm
    have hbs := (hbox s ⟨hp0.trans hps, hst.trans ht.2⟩).1
    have hC := hC5 (G.realPath s) (hbox0 _ hbs) i
    have hg := hat.2.2
    change 0 ≤ min (mindActivity (G.realPath s).val i - S.reads.awarenessBar)
      (S.reads.attention (physicalReadState i (G.realPath s)) - S.reads.attentionBar) at hg
    have := min_le_right (mindActivity (G.realPath s).val i - S.reads.awarenessBar)
      (S.reads.attention (physicalReadState i (G.realPath s)) - S.reads.attentionBar)
    linarith
  -- the held reference and the corridor up to the first act
  have hheldT (j : Fin N) : G.heldTarget u (fun _ ↦ 0) xb j =
      fun w ↦ normalizedTarget d.activity.σ g
        (assembledInputs d (u w) 0 (heldState s0.val (xb w))) j := by
    funext w
    unfold PhysicalGlobalData.heldTarget
    rw [h0]
    rfl
  have hTb' (j : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) L) :
      IntervalIntegrable (fun w ↦ normalizedTarget d.activity.σ g
        (assembledInputs d (u w) 0 (heldState s0.val (xb w))) j) volume 0 t :=
    (hTb j).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le L.coe_nonneg]
      exact Icc_subset_Icc le_rfl ht.2)
  have hx0nn (i : Fin N) : 0 ≤ mindActivity s0.val i := s0.property.1 i
  have hxb01 : ∀ t ∈ Icc (0 : ℝ) L, ∀ i, 0 ≤ xb t i ∧ xb t i ≤ 1 := by
    intro t ht i
    rw [hxb t ht i]
    have hbd := expConv_bounds (M := 1 - g) hν ht.1 (hx0nn i) (hTb' i ht)
      (fun w _ ↦ (assembledTarget_bounds _ _ _ _ _).1)
      (fun w _ ↦ (assembledTarget_bounds _ _ _ _ _).2.le)
    rw [max_eq_right (hz i)] at hbd
    exact ⟨hbd.1, hbd.2.trans (by linarith)⟩
  have hu0 (w : ℝ) (hw : w ∈ Icc (0 : ℝ) t1) : 0 ≤ u w := by
    rw [← hinpEq w hw]; exact G.input_nonneg w
  have hzero_on (f : ℝ → ℝ) (hf : ∀ w ∈ Icc (0 : ℝ) t1, f w = 0) :
      IntervalIntegrable f volume 0 t1 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    rw [uIoc_of_le ht1.1]
    intro w hw
    exact (hf w ⟨hw.1.le, hw.2⟩).symm
  have hui0 (w : ℝ) (hw : w ∈ Icc (0 : ℝ) t1) : ‖G.input w - u w‖ = 0 := by
    rw [hinpEq w hw, sub_self, norm_zero]
  have hqi0 (w : ℝ) (hw : w ∈ Icc (0 : ℝ) t1) : ‖G.pulse w - 0‖ = 0 := by
    rw [hpulse w hw, sub_self, norm_zero]
  have hΔ0 (f : ℝ → ℝ) (hf : ∀ w ∈ Icc (0 : ℝ) t1, f w = 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) t1) :
      ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * f w ≤ 0 := by
    have : ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * f w = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun w hw ↦ by
        rw [uIcc_of_le ht.1] at hw
        simp only [hf w ⟨hw.1, hw.2.trans ht.2⟩, mul_zero])]
      simp
    rw [this, mul_zero]
  have hcorr := G.sharp_corridor (t1 := t1) (H := L) (Ureg := Ureg) (Lu := 0) (Lq := 0)
    (Lv := LD) (LR := LR) (Lψ := Lψ) (Δu := 0) (Δq := 0) (d0 := 0) (ϖx := b) (ϖW := b) (ϖv := b)
    (ht1H := ht1.2) (hXr := hR1) (hr0 := hr0') (hlam0 := hlam0) (hlam := hlam) (hKW0 := hKW0)
    (hKv0 := hKv0) (hϖx0 := hb.le) (hϖW0 := hb.le) (hϖv0 := hb.le) (hU := hinp) (hKW := hKW')
    (hKv := hKv') (hξx := fun s hs i ↦ hξ s hs _) (hξW := fun s hs i j ↦ hξ s hs _)
    (hξv := fun s hs i b τ ↦ hξ s hs _) (hcW := hcW) (hcv := hcv) (hcx := hcx)
    (ub := u) (qb := fun _ ↦ 0) (xb0 := fun i ↦ mindActivity s0.val i) (xb := xb)
    (hub := fun w hw ↦ ⟨hu0 w hw, w, hIL w hw, rfl⟩) (hqb := fun _ _ _ ↦ by simp)
    (hxb0 := fun i ↦ ⟨hx0nn i, max_le ((hz i).trans (by linarith [G.data.activity.g_pos]))
      (by linarith [G.data.activity.g_pos])⟩)
    (hTbi := fun j ↦ by rw [hheldT j]; exact hTb' j ht1)
    (hxb := fun t ht j ↦ by rw [hheldT j]; exact hxb t (hIL t ht) j)
    (hd0 := fun i ↦ by rw [h0, sub_self, abs_zero])
    (hLD := fun w hw ℓ v hv ↦ by
      rw [hinpEq w hw, hpulse w hw]
      simp only [Pi.zero_apply, sub_self, abs_zero, mul_zero, zero_add]
      rw [h0] at hv ⊢
      exact hLD w (hIL w hw) ℓ v hv)
    (hLR := fun ℓ r hr ↦ by rw [h0]; exact hLR ℓ r hr)
    (hLψ := fun s s' u1 u2 q q' hs hs' _ hu1 _ hu2 hq hq' ℓ ↦ by
      obtain ⟨t, ht, rfl⟩ := hu1
      obtain ⟨t', ht', rfl⟩ := hu2
      exact hLψ s s' (hbox0 s hs) (hbox0 s' hs') t ht t' ht' q q' hq hq' ℓ)
    (hLu0 := le_rfl) (hLq0 := le_rfl) (hLv0 := hLD0) (hLR0 := hLR0) (hLψ0 := hLψ0)
    (hui := hzero_on _ hui0) (hqi := hzero_on _ hqi0) (hΔu := hΔ0 _ hui0) (hΔq := hΔ0 _ hqi0)
  -- the activity error E_x of (OC12)
  have hNc : (0 : ℝ) ≤ (Fintype.card (Fin N) : ℝ) := Nat.cast_nonneg _
  have hσ : 0 < d.activity.σ := d.activity.σ_pos
  have hLT0 : 0 ≤ (Fintype.card (Fin N) : ℝ) * Lψ / d.activity.σ := by positivity
  have hLnn : (0 : ℝ) ≤ L := L.coe_nonneg
  have hR0 : 0 ≤ R := by linarith
  have he1 : Real.exp (-ν * L) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := mul_nonneg hν.le hLnn; linarith only [this])
  have hP0 : 0 ≤ LD * (Kv * L + b) + LR * min R (lam * R * L) +
      (Fintype.card (Fin N) : ℝ) * (KW * L + b) := by
    have : 0 ≤ min R (lam * R * L) := le_min hR0 (by positivity)
    positivity
  have hPle : (LD * (Kv * L + b) + LR * min R (lam * R * L) +
      (Fintype.card (Fin N) : ℝ) * (KW * L + b)) * (1 - Real.exp (-ν * L)) ≤
      (LD * Kv + LR * lam * R + (Fintype.card (Fin N) : ℝ) * KW) * L +
        (LD + (Fintype.card (Fin N) : ℝ)) * b := by
    have hmin : LR * min R (lam * R * L) ≤ LR * (lam * R * L) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hLR0
    have h1 := mul_le_mul_of_nonneg_left
      (show 1 - Real.exp (-ν * L) ≤ 1 by linarith only [Real.exp_pos (-ν * L)]) hP0
    linarith only [h1, hmin]
  have hT : 2 * b + (Fintype.card (Fin N) : ℝ) * Lψ / d.activity.σ * ((LD * (Kv * L + b) +
      LR * min R (lam * R * L) + (Fintype.card (Fin N) : ℝ) * (KW * L + b)) *
        (1 - Real.exp (-ν * L))) ≤ A0 + A1 * b := by
    have := mul_le_mul_of_nonneg_left hPle hLT0
    rw [hA0, hA1]
    linarith only [this]
  set Ex := (A0 + A1 * b) * Real.exp (ν * kstar * L) with hExdef
  have hEx : ∀ t ∈ Icc (0 : ℝ) t1, ∀ i, |mindActivity (G.state t) i - xb t i| ≤ Ex := by
    intro t ht i
    refine (hcorr t ht i).trans ?_
    simp only [h0, mul_one, add_zero, zero_add, zero_mul]
    rw [hExdef, hk]
    exact mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le
  -- every output read is within E_O of its reference read
  have hread : ∀ t ∈ Icc (0 : ℝ) t1, ∀ i (hx : 0 ≤ xb t i),
      |S.reads.output (physicalReadState i (G.realPath t)) -
        S.reads.output ⟨(xb t i, mindValue s0.val i), hx⟩| ≤ Lx * Ex + Lv * (Kv * L + b) := by
    intro t ht i hx
    have hb' := hbox t ht
    have hin := hbox0 _ hb'.1
    have hv : ∀ b' τ, |mindValue (G.state t) i b' τ - mindValue s0.val i b' τ| ≤ Kv * L + b := by
      intro b' τ
      have := hb'.2.2.2.1 i b' τ
      rw [h0] at this
      have hKt : Kv * t ≤ Kv * L := mul_le_mul_of_nonneg_left (hIL t ht).2 hKv0
      linarith
    have hvn : ‖mindValue (G.state t) i - mindValue s0.val i‖ ≤ Kv * L + b :=
      valueArray_norm_le (by positivity) fun b' τ ↦ by
        rw [Pi.sub_apply, Pi.sub_apply]; exact hv b' τ
    have hO' := hO i (mindActivity (G.state t) i) (xb t i) ((G.realPath t).property.1 i) hx
      (hin.1 i).2 (hxb01 t (hIL t ht) i).2 (mindValue (G.state t) i) (hin.2.2.2 i)
    have h1 : Lx * |mindActivity (G.state t) i - xb t i| ≤ Lx * Ex :=
      mul_le_mul_of_nonneg_left (hEx t ht i) hLx0
    have h2 : Lv * ‖mindValue (G.state t) i - mindValue s0.val i‖ ≤ Lv * (Kv * L + b) :=
      mul_le_mul_of_nonneg_left hvn hLv0
    exact hO'.trans (by linarith only [h1, h2])
  -- the act
  have hrival : ∀ t ∈ Icc (0 : ℝ) t1, ∀ j, j ≠ win → S.reads.guards false (G.realPath t) j < 0 := by
    intro t ht j hj
    cases hoj : S.reads.outputs j with
    | false => rw [guards_false_not_output _ _ _ hoj]; norm_num
    | true =>
      rw [guards_false_output _ _ _ hoj]
      have hx := (hxb01 t (hIL t ht) j).1
      have h1 := (abs_le.mp (hread t ht j hx)).2
      have h2 := hrivals t (hIL t ht) j hj hoj hx
      linarith only [h1, h2, hEO]
  cases he : (Y.search 0).event with
  | none =>
    exfalso
    have ht1L : t1 = L := by simp only [ht1def, he]
    have hL1 : (L : ℝ) ∈ Icc (0 : ℝ) t1 := ⟨hLnn, ht1L.ge⟩
    have hx := (hxb01 L (hIL L hL1) win).1
    have hq : 0 ≤ S.reads.guards false (G.realPath L) win := by
      rw [guards_false_output _ _ _ hout]
      have h1 := (abs_le.mp (hread L hL1 win hx)).1
      have h2 := hwin hx
      linarith only [h1, h2, hEO]
    obtain ⟨s, j, hsj, -⟩ := native_qualified_by (Y.search 0)
      (by rw [Y.initial_release]; exact ⟨hLnn, le_rfl⟩) win hq
    rw [he] at hsj
    cases hsj
  | some p =>
    have hat := (Y.search 0).attained p.1 p.2 he
    rw [Y.initial_release] at hat
    have ht1p : t1 = p.1 := by simp only [ht1def, he]
    have hpI : p.1 ∈ Icc (0 : ℝ) t1 := ⟨hat.1, ht1p.ge⟩
    have hj : p.2 = win := by
      by_contra hne
      have := hrival p.1 hpI p.2 hne
      have h2 : 0 ≤ S.reads.guards false (G.realPath p.1) p.2 := hat.2.2
      linarith only [this, h2]
    refine ⟨p.1, hat.2.1, ?_⟩
    rw [← hj]


/-- 03.19 (OC4) under (OC10)–(OC13), THE REFERENCE WINNER ACTS FIRST, on the actual run with the
exact certificate. See the module header; `u` is the prescribed input, `xb` the held reference,
`win` the reference winner, `A0`, `A1` and `kstar` the constants of (OC12) and `Lx`, `Lv` the
output read's Lipschitz constants in activity and value on the compared box. -/
theorem first_choice_OC4 (experiment : AdmittedExperiment Ω N n T Λ J)
    (s0 : PhysicalState N n T Λ) (hstart : ∀ z, experiment.start.state z = s0)
    (u : ℝ → Fin N → ℝ) (win : Fin N) {L : ℝ≥0}
    {μ KW Kv LD LR Lψ R lam b Lx Lv kstar A0 A1 : ℝ}
    (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hGd : ∀ c, Real.sqrt (loadNormSq (experiment.constant.matrix c)) ≤ Gd c)
    (hL : 0 < (L : ℝ))
    (hz : ∀ i, mindActivity s0.val i ≤ 1 - experiment.data.toPhysicalBrownianData.data.activity.g)
    (hinput : ∀ z, ∀ t ∈ Icc (0 : ℝ) L, (∀ m s i,
      (((experiment.data.toPhysicalBrownianData.globalData z).native L false).search m).event =
        some (s, i) → t ≤ s) →
      (experiment.data.toPhysicalBrownianData.globalData z).input t = u t)
    (xb : ℝ → Fin N → ℝ)
    (hTb : ∀ i, IntervalIntegrable (fun w ↦ normalizedTarget
      experiment.data.toPhysicalBrownianData.data.activity.σ
      experiment.data.toPhysicalBrownianData.data.activity.g
      (assembledInputs experiment.data.toPhysicalBrownianData.data (u w) 0
        (heldState s0.val (xb w))) i) volume 0 L)
    (hxb : ∀ t ∈ Icc (0 : ℝ) L, ∀ i, xb t i =
      expConv experiment.data.toPhysicalBrownianData.data.activity.ν (mindActivity s0.val i)
        (fun w ↦ normalizedTarget experiment.data.toPhysicalBrownianData.data.activity.σ
          experiment.data.toPhysicalBrownianData.data.activity.g
          (assembledInputs experiment.data.toPhysicalBrownianData.data (u w) 0
            (heldState s0.val (xb w))) i) t)
    (hout : experiment.data.toPhysicalBrownianData.reads.outputs win = true)
    (hR1 : 1 ≤ R) (hr0 : ∀ i l, mindTrace s0.val i l ≤ R)
    (hC5 : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      experiment.data.toPhysicalBrownianData.reads.attention (physicalReadState i y) <
        experiment.data.toPhysicalBrownianData.reads.attentionBar)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ t ∈ Icc (0 : ℝ) L, ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalBrownianData.data (u t) q s
        (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ t ∈ Icc (0 : ℝ) L, ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalBrownianData.data (u t) q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hKWL : KW * L ≤ 1 / 2) (hKvL : Kv * L ≤ 1 / 2)
    (hLD : ∀ t ∈ Icc (0 : ℝ) L, ∀ (ℓ : Fin N) (v : Fin n → T → ℝ),
      (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ 1) →
      |experiment.data.toPhysicalBrownianData.data.drive (u t ℓ) 0 v -
        experiment.data.toPhysicalBrownianData.data.drive (u t ℓ) 0 (mindValue s0.val ℓ)| ≤
        LD * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ R) →
      |experiment.data.toPhysicalBrownianData.data.residue r -
        experiment.data.toPhysicalBrownianData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s', InCorridorBox s0.val 1 R 1 1 s → InCorridorBox s0.val 1 R 1 1 s' →
      ∀ t ∈ Icc (0 : ℝ) L, ∀ t' ∈ Icc (0 : ℝ) L, ∀ q q' : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalBrownianData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalBrownianData.data (u t) q s ℓ) -
        experiment.data.toPhysicalBrownianData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalBrownianData.data (u t') q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalBrownianData.data (u t) q s ℓ -
          corridorRaw experiment.data.toPhysicalBrownianData.data (u t') q' s' ℓ|)
    (hLD0 : 0 ≤ LD) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hlam0 : 0 ≤ lam) (hlam : ∀ l, experiment.data.toPhysicalBrownianData.data.rate l ≤ lam)
    (hO : ∀ i (x x' : ℝ) (hx : 0 ≤ x) (hx' : 0 ≤ x'), x ≤ 1 → x' ≤ 1 →
      ∀ v : Fin n → T → ℝ, (∀ b τ, |v b τ - mindValue s0.val i b τ| ≤ 1) →
      |experiment.data.toPhysicalBrownianData.reads.output ⟨(x, v), hx⟩ -
        experiment.data.toPhysicalBrownianData.reads.output ⟨(x', mindValue s0.val i), hx'⟩| ≤
        Lx * |x - x'| + Lv * ‖v - mindValue s0.val i‖)
    (hLx0 : 0 ≤ Lx) (hLv0 : 0 ≤ Lv)
    (hwin : ∀ hx : 0 ≤ xb L win, experiment.data.toPhysicalBrownianData.reads.actionBar + μ ≤
      experiment.data.toPhysicalBrownianData.reads.output ⟨(xb L win, mindValue s0.val win), hx⟩)
    (hrivals : ∀ t ∈ Icc (0 : ℝ) L, ∀ j, j ≠ win →
      experiment.data.toPhysicalBrownianData.reads.outputs j = true → ∀ hx : 0 ≤ xb t j,
      experiment.data.toPhysicalBrownianData.reads.output ⟨(xb t j, mindValue s0.val j), hx⟩ ≤
        experiment.data.toPhysicalBrownianData.reads.actionBar - μ)
    (hk : kstar = Lψ / experiment.data.toPhysicalBrownianData.data.activity.σ *
      ∑ ℓ, ∑ j, |mindRelation s0.val ℓ j|)
    (hA0 : A0 = (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalBrownianData.data.activity.σ * L *
        (LD * Kv + LR * lam * R + (Fintype.card (Fin N) : ℝ) * KW))
    (hA1 : A1 = 2 + (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalBrownianData.data.activity.σ *
        (LD + (Fintype.card (Fin N) : ℝ)))
    (hEO : Lx * ((A0 + A1 * b) *
      Real.exp (experiment.data.toPhysicalBrownianData.data.activity.ν * kstar * L)) +
        Lv * (Kv * L + b) < μ)
    (hb : 0 < b) (hbg : b ≤ experiment.data.toPhysicalBrownianData.data.activity.g / 4) :
    ∃ good : Set Ω, MeasurableSet good ∧
      excursionCertificate b L Gd ≤ experiment.ground.μ.real good ∧
      ∀ z ∈ good, ∃ t ≤ (L : ℝ),
        (((experiment.data.toPhysicalBrownianData.globalData z).native L false).search 0).event =
          some (t, win) := by
  obtain ⟨good, hgm, -, hgμ, hgξ⟩ := admitted_allowance_event experiment (H := L) hL
    (fun _ ↦ b) Gd (fun _ ↦ hb) hGd Set.univ MeasurableSet.univ (εu := 0)
    (by have := experiment.ground.probability; simp)
  exact ⟨good, hgm, (c8_certificate_le experiment.constant.matrix Gd hGd b L).trans hgμ,
    first_choice_OC4_of_event experiment.toNoise s0 hstart u win hL hz hinput xb hTb hxb hout hR1
      hr0 hC5 hKW0 hKv0 hKW hKv hKWL hKvL hLD hLR hLψ hLD0 hLR0 hLψ0 hlam0 hlam hO hLx0 hLv0 hwin
      hrivals hk hA0 hA1 hEO hb hbg good fun z hz s hs c ↦
        hgξ z hz s ⟨hs.1, hs.2.trans (firstActTime_mem _ L).2⟩ c⟩

/-- 03.19 (OC4) on the mind's own noise, with the Claim's loading bound on the box at the prescribed
inputs: on an event of probability at least the certificate, the first native action search records
the reference winner at a time at most L, and up to it the run is on its own noise. -/
theorem first_choice_OC4_own (experiment : StateExperiment Ω N n T Λ J)
    (s0 : PhysicalState N n T Λ) (hstart : ∀ z, experiment.start.state z = s0)
    (u : ℝ → Fin N → ℝ) (win : Fin N) {L : ℝ≥0}
    {μ KW Kv LD LR Lψ R lam b Lx Lv kstar A0 A1 : ℝ}
    (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hL : 0 < (L : ℝ))
    (hz : ∀ i, mindActivity s0.val i ≤ 1 - experiment.data.toPhysicalNoiseData.data.activity.g)
    (hinput : ∀ z, ∀ t ∈ Icc (0 : ℝ) L, (∀ m s i,
      (((experiment.data.toPhysicalNoiseData.globalData z).native L false).search m).event =
        some (s, i) → t ≤ s) →
      (experiment.data.toPhysicalNoiseData.globalData z).input t = u t)
    (xb : ℝ → Fin N → ℝ)
    (hTb : ∀ i, IntervalIntegrable (fun w ↦ normalizedTarget
      experiment.data.toPhysicalNoiseData.data.activity.σ
      experiment.data.toPhysicalNoiseData.data.activity.g
      (assembledInputs experiment.data.toPhysicalNoiseData.data (u w) 0
        (heldState s0.val (xb w))) i) volume 0 L)
    (hxb : ∀ t ∈ Icc (0 : ℝ) L, ∀ i, xb t i =
      expConv experiment.data.toPhysicalNoiseData.data.activity.ν (mindActivity s0.val i)
        (fun w ↦ normalizedTarget experiment.data.toPhysicalNoiseData.data.activity.σ
          experiment.data.toPhysicalNoiseData.data.activity.g
          (assembledInputs experiment.data.toPhysicalNoiseData.data (u w) 0
            (heldState s0.val (xb w))) i) t)
    (hout : experiment.data.toPhysicalNoiseData.reads.outputs win = true)
    (hR1 : 1 ≤ R) (hr0 : ∀ i l, mindTrace s0.val i l ≤ R)
    (hC5 : ∀ y : PhysicalState N n T Λ, InCorridorBox s0.val 1 R 1 1 y.val → ∀ i,
      experiment.data.toPhysicalNoiseData.reads.attention (physicalReadState i y) <
        experiment.data.toPhysicalNoiseData.reads.attentionBar)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ t ∈ Icc (0 : ℝ) L, ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalNoiseData.data (u t) q s
        (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ t ∈ Icc (0 : ℝ) L, ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalNoiseData.data (u t) q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hKWL : KW * L ≤ 1 / 2) (hKvL : Kv * L ≤ 1 / 2)
    (hLD : ∀ t ∈ Icc (0 : ℝ) L, ∀ (ℓ : Fin N) (v : Fin n → T → ℝ),
      (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ 1) →
      |experiment.data.toPhysicalNoiseData.data.drive (u t ℓ) 0 v -
        experiment.data.toPhysicalNoiseData.data.drive (u t ℓ) 0 (mindValue s0.val ℓ)| ≤
        LD * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ R) →
      |experiment.data.toPhysicalNoiseData.data.residue r -
        experiment.data.toPhysicalNoiseData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s', InCorridorBox s0.val 1 R 1 1 s → InCorridorBox s0.val 1 R 1 1 s' →
      ∀ t ∈ Icc (0 : ℝ) L, ∀ t' ∈ Icc (0 : ℝ) L, ∀ q q' : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data (u t) q s ℓ) -
        experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data (u t') q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalNoiseData.data (u t) q s ℓ -
          corridorRaw experiment.data.toPhysicalNoiseData.data (u t') q' s' ℓ|)
    (hLD0 : 0 ≤ LD) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hlam0 : 0 ≤ lam) (hlam : ∀ l, experiment.data.toPhysicalNoiseData.data.rate l ≤ lam)
    (hO : ∀ i (x x' : ℝ) (hx : 0 ≤ x) (hx' : 0 ≤ x'), x ≤ 1 → x' ≤ 1 →
      ∀ v : Fin n → T → ℝ, (∀ b τ, |v b τ - mindValue s0.val i b τ| ≤ 1) →
      |experiment.data.toPhysicalNoiseData.reads.output ⟨(x, v), hx⟩ -
        experiment.data.toPhysicalNoiseData.reads.output ⟨(x', mindValue s0.val i), hx'⟩| ≤
        Lx * |x - x'| + Lv * ‖v - mindValue s0.val i‖)
    (hLx0 : 0 ≤ Lx) (hLv0 : 0 ≤ Lv)
    (hwin : ∀ hx : 0 ≤ xb L win, experiment.data.toPhysicalNoiseData.reads.actionBar + μ ≤
      experiment.data.toPhysicalNoiseData.reads.output ⟨(xb L win, mindValue s0.val win), hx⟩)
    (hrivals : ∀ t ∈ Icc (0 : ℝ) L, ∀ j, j ≠ win →
      experiment.data.toPhysicalNoiseData.reads.outputs j = true → ∀ hx : 0 ≤ xb t j,
      experiment.data.toPhysicalNoiseData.reads.output ⟨(xb t j, mindValue s0.val j), hx⟩ ≤
        experiment.data.toPhysicalNoiseData.reads.actionBar - μ)
    (hk : kstar = Lψ / experiment.data.toPhysicalNoiseData.data.activity.σ *
      ∑ ℓ, ∑ j, |mindRelation s0.val ℓ j|)
    (hA0 : A0 = (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalNoiseData.data.activity.σ * L *
        (LD * Kv + LR * lam * R + (Fintype.card (Fin N) : ℝ) * KW))
    (hA1 : A1 = 2 + (Fintype.card (Fin N) : ℝ) * Lψ /
      experiment.data.toPhysicalNoiseData.data.activity.σ *
        (LD + (Fintype.card (Fin N) : ℝ)))
    (hEO : Lx * ((A0 + A1 * b) *
      Real.exp (experiment.data.toPhysicalNoiseData.data.activity.ν * kstar * L)) +
        Lv * (Kv * L + b) < μ)
    (hb : 0 < b) (hbg : b ≤ experiment.data.toPhysicalNoiseData.data.activity.g / 4)
    (hGd : ∀ c, ∀ x : MindState (Fin N) n T Λ, PhysicalMindState x →
      InCorridorBox s0.val 1 R 1 1 x → ∀ t ∈ Icc (0 : ℝ) L, ∀ q : Fin N → ℝ,
        (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
        ∑ k, (experiment.mind.amplitude (x, u t, q) c k) ^ 2 ≤ Gd c ^ 2)
    (hLE : L ≤ experiment.horizon)
    (hboxR : ∀ x, InCorridorBox s0.val 1 R 1 1 x → ‖x‖ < experiment.radius)
    (huR : ∀ t ∈ Icc (0 : ℝ) L, ‖u t‖ ≤ experiment.inputBound) :
    ∃ good : Set Ω, MeasurableSet good ∧
      excursionCertificate b L Gd ≤ experiment.ground.μ.real good ∧
      ∀ z ∈ good, ∃ t ≤ (L : ℝ),
        (((experiment.data.toPhysicalNoiseData.globalData z).native L false).search 0).event =
          some (t, win) ∧ experiment.OnOwnNoise z t.toNNReal := by
  set S := experiment.data.toPhysicalNoiseData
  have hg1 : S.data.activity.g < 1 := S.data.activity.g_lt_one
  have hcx : ∀ i, max (mindActivity s0.val i) (1 - S.data.activity.g) + 2 * b ≤ 1 := by
    intro i
    rw [max_eq_right (hz i)]
    linarith
  have hcW : KW * L + b < 1 := by linarith
  have hcv : Kv * L + b < 1 := by linarith
  have hKW' : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ u' q : Fin N → ℝ, 0 ≤ u' →
      u' ∈ u '' Icc (0 : ℝ) L → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift S.data u' q s (.inl (i, j))| ≤ KW := by
    rintro s hs u' q _ ⟨t, ht, rfl⟩ hq
    exact hKW s hs t ht q hq
  have hKv' : ∀ s, InCorridorBox s0.val 1 R 1 1 s → ∀ u' q : Fin N → ℝ, 0 ≤ u' →
      u' ∈ u '' Icc (0 : ℝ) L → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift S.data u' q s (.inr (.inr (.inl (i, b, τ))))| ≤ Kv := by
    rintro s hs u' q _ ⟨t, ht, rfl⟩ hq
    exact hKv s hs t ht q hq
  obtain ⟨good, hgm, -, hgμ, hown⟩ := experiment.corridor_own s0 hstart hLE (fun _ ↦ b) Gd
    (fun _ ↦ hb) (by
      rintro c x hx hbx u' - ⟨t, ht, rfl⟩ q hq
      exact hGd c x hx hbx t ht q hq)
    (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) hR1 hr0 hlam hKW0 hKv0 hKW' hKv'
    hcW hcv hcx hboxR (by rintro u' ⟨t, ht, rfl⟩; exact huR t ht)
    (fun z ↦ firstActTime (S.globalData z) L) (fun z ↦ firstActTime_mem _ L) Set.univ
    MeasurableSet.univ (εu := 0) (by have := experiment.ground.probability; simp)
    (fun z _ t ht ↦ ⟨t, ⟨ht.1, ht.2.trans (firstActTime_mem _ L).2⟩,
      (hinput z t ⟨ht.1, ht.2.trans (firstActTime_mem _ L).2⟩
        (firstActTime_before _ L ht)).symm⟩)
  refine ⟨good, hgm, (excursionCertificate_le_event Gd b L).trans hgμ, fun z hz' ↦ ?_⟩
  obtain ⟨t, htL, he⟩ := first_choice_OC4_of_event experiment.toNoise s0 hstart u win hL hz
    hinput xb hTb hxb hout hR1 hr0 hC5 hKW0 hKv0 hKW hKv hKWL hKvL hLD hLR hLψ hLD0 hLR0 hLψ0
    hlam0 hlam hO hLx0 hLv0 hwin hrivals hk hA0 hA1 hEO hb hbg good
    (fun z hz ↦ (hown z hz).2) z hz'
  have h := (hown z hz').1
  have hfa : firstActTime (S.globalData z) L = t := firstActTime_of_event _ L he
  rw [hfa] at h
  exact ⟨t, htL, he, h⟩

end
end MindFormal
