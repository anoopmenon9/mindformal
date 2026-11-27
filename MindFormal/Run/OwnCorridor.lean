import MindFormal.Run.StateOwn
import MindFormal.Run.ScoreCorridor
set_option linter.style.header false

/-!
02.20 (RP5)–(RP7), 11.13 (SI2): **a Claim's box closes on the mind's own noise, with the loading
bounded only on that box.** Let a certificate keep the run's state in a set `B` and its input in a
set `V` up to any time `t` up to which its innovations stay within their allowances (the Claim's box
closure), with `B` strictly inside the truncation's ball and `V` within its clamp. On the event of
`local_allowance_event` the run then stays in `B × V` up to a time `t_*` of each draw: if it stays
there up to `t`, it is on its own noise up to `t` (`onOwnNoise_of_run`), so its loading lies within
the Claim's bounds there and its innovations below their allowances up to `t`
(`local_allowance_event`), strictly, hence a little longer by continuity; and the certificate keeps
it in `B × V` on that longer interval. By induction on the time (`own_of_closure`), up to `t_*` it
is on its own noise and its innovations stay below their allowances. The corridor box of 02.20
closes so (`box_closure`; `corridor_own`).
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-- **Induction on a time interval**: a property of times, true at `0`, closed downward, true at a
time when true before it, and holding a little beyond any time before `T` where it holds, holds at
`T`. -/
theorem nnreal_induction {T : ℝ≥0} {P : ℝ≥0 → Prop} (h0 : P 0)
    (hmono : ∀ s t, s ≤ t → P t → P s) (hclosed : ∀ t ≤ T, (∀ s < t, P s) → P t)
    (hstep : ∀ t < T, P t → ∃ t' > t, P t') : P T := by
  set A : Set ℝ≥0 := {t | t ≤ T ∧ P t}
  have hA0 : (0 : ℝ≥0) ∈ A := ⟨zero_le, h0⟩
  have hbdd : BddAbove A := ⟨T, fun t ht ↦ ht.1⟩
  set σ := sSup A
  have hσT : σ ≤ T := csSup_le ⟨0, hA0⟩ fun t ht ↦ ht.1
  have hPσ : P σ := hclosed σ hσT fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := (lt_csSup_iff hbdd ⟨0, hA0⟩).mp hs
    exact hmono s t hst.le ht.2
  rcases hσT.lt_or_eq with hlt | heq
  · obtain ⟨t', ht', hPt'⟩ := hstep σ hlt hPσ
    have hmem : min t' T ∈ A := ⟨min_le_right _ _, hmono _ _ (min_le_left _ _) hPt'⟩
    exact absurd (le_csSup hbdd hmem) (not_le.mpr (lt_min ht' hlt))
  · rw [← heq]
    exact hPσ

/-- A finite family of continuous coordinates cannot reach its barriers if
its closed prefix bounds imply strict bounds. This is the common continuity
step of `OwnBox.event`, also used when the prefix estimates are integral doses. -/
theorem continuous_prefix_barrier {C : Type*} [Finite C] {T : ℝ≥0}
    (f : ℝ≥0 → C → ℝ) (cap : C → ℝ)
    (hc : ∀ c, Continuous fun t ↦ f t c) (h0 : ∀ c, f 0 c ≤ cap c)
    (hstrict : ∀ t ≤ T, (∀ s ≤ t, ∀ c, f s c ≤ cap c) →
      ∀ s ≤ t, ∀ c, f s c < cap c) : ∀ s ≤ T, ∀ c, f s c < cap c := by
  let Q : ℝ≥0 → Prop := fun t ↦ ∀ s ≤ t, ∀ c, f s c ≤ cap c
  have hQT : Q T := by
    refine nnreal_induction (P := Q) ?_ (fun s t hst hQt r hr c ↦ hQt r (hr.trans hst) c) ?_ ?_
    · intro s hs c
      rw [nonpos_iff_eq_zero.mp hs]
      exact h0 c
    · intro t _ hbefore s hs c
      rcases hs.lt_or_eq with hst | rfl
      · exact hbefore s hst s le_rfl c
      · rcases (zero_le : (0 : ℝ≥0) ≤ s).lt_or_eq with hpos | hzero
        · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
          refine le_of_tendsto ((hc c).tendsto s |>.mono_left nhdsWithin_le_nhds)
            (?_ : ∀ᶠ r in 𝓝[<] s, f r c ≤ cap c)
          filter_upwards [self_mem_nhdsWithin] with r (hr : r < s)
          exact hbefore r hr r le_rfl c
        · rw [← hzero]
          exact h0 c
    · intro t ht hQ
      have hlt := hstrict t ht.le hQ
      have hev : ∀ c, ∀ᶠ r in 𝓝 t, f r c < cap c := fun c ↦
        ((hc c).tendsto t).eventually (gt_mem_nhds (hlt t le_rfl c))
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_all.mpr hev)
      let d : ℝ≥0 := ⟨ε/2, by positivity⟩
      have hd : 0 < d := by change (0 : ℝ) < ε/2; positivity
      refine ⟨t+d, lt_add_of_pos_right t hd, fun s hs c ↦ ?_⟩
      rcases le_or_gt s t with hst | hst
      · exact hQ s hst c
      · apply (hball ?_ c).le
        rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (by exact_mod_cast hst))]
        have : (s : ℝ) ≤ t+ε/2 := by exact_mod_cast hs
        linarith
  exact hstrict T le_rfl hQT

namespace StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (E : StateExperiment Ω N n T Λ J)

open Classical in
/-- **02.20, 11.13: a Claim's box closes on the mind's own noise, with the Claim's loading bound.**
A horizon `H` within the experiment's; allowances `ϖ_c > 0`; a set `B` of states strictly inside the
truncation's ball and a set `V` of inputs within its clamp; `G_c` bounding row `c`'s loading of the
instance's amplitude at every physical state of `B`, every nonnegative input of `V` and every binary
focus; a measurable event `E_u` of mass at least `1 − ε_u`; a time `t_*(z) ∈ [0,H]` of each draw;
and the Claim's closure: on every well-constructed draw of `E_u`, up to every `t ≤ t_*` up to which
every innovation stays within its allowance, the run's state stays in `B` and its input in `V`.
Then on one measurable event inside `E_u` of well-constructed draws with a given property `R` of
almost every draw, of mass at least `1 − min(1, ε_u + Σ_{G_c ≠ 0} 2 exp(−ϖ_c²/(2G_c²H)))`, up to
`t_*` the run is on its own noise, every innovation stays below its allowance, and every bound on a
row's loading over the Claim's box bounds that row's loading along the run at almost every time. -/
theorem own_of_closure {H : ℝ≥0} (hH : H ≤ E.horizon) {εu : ℝ}
    {B : Set (MindState (Fin N) n T Λ)} {V : Set (Fin N → ℝ)}
    (ϖ Gd : CoordinateIndex (Fin N) n T Λ → ℝ) (hϖ : ∀ c, 0 < ϖ c)
    (hGd : ∀ c, ∀ x : MindState (Fin N) n T Λ, PhysicalMindState x → x ∈ B →
      ∀ u : Fin N → ℝ, 0 ≤ u → u ∈ V → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
        ∑ k, (E.mind.amplitude (x, u, q) c k) ^ 2 ≤ Gd c ^ 2)
    (hB : ∀ x ∈ B, ‖x‖ < E.radius) (hV : ∀ u ∈ V, ‖u‖ ≤ E.inputBound)
    (tstar : Ω → ℝ) (htstar : ∀ z, tstar z ∈ Icc (0 : ℝ) H)
    (Eu : Set Ω) (hEu : MeasurableSet Eu) (hEuμ : 1 - εu ≤ E.ground.μ.real Eu)
    (hclose : ∀ z ∈ Eu, E.data.toPhysicalNoiseData.Good z → ∀ t ∈ Icc (0 : ℝ) (tstar z),
      (∀ s ∈ Icc (0 : ℝ) t, ∀ c,
        |(E.data.toPhysicalNoiseData.globalData z).driver s.toNNReal c| ≤ ϖ c) →
      ∀ s ∈ Icc (0 : ℝ) t, (E.data.toPhysicalNoiseData.globalData z).state s ∈ B ∧
        (E.data.toPhysicalNoiseData.globalData z).input s ∈ V)
    {R : Ω → Prop} (hR : ∀ᵐ z ∂E.ground.μ, R z) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ Eu ∧
      (∀ z ∈ good, E.data.toPhysicalNoiseData.Good z ∧ R z) ∧
      1 - min 1 (εu + ∑ c ∈ Finset.univ.filter (fun c ↦ Gd c ≠ 0),
        2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H)))) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, E.OnOwnNoise z (tstar z).toNNReal ∧ (∀ s ∈ Icc (0 : ℝ) (tstar z), ∀ c,
        |(E.data.toPhysicalNoiseData.globalData z).driver s.toNNReal c| < ϖ c) ∧
      ∀ c β, (∀ x : MindState (Fin N) n T Λ, PhysicalMindState x → x ∈ B →
        ∀ u : Fin N → ℝ, 0 ≤ u → u ∈ V → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
          ∑ k, (E.mind.amplitude (x, u, q) c k) ^ 2 ≤ β ^ 2) →
        ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 (tstar z).toNNReal →
          ∑ k, (E.toNoise.noise.coeff.amp (s, z) (E.bridge.finalStage.state s z) c k) ^ 2 ≤
            β ^ 2 := by
  set Q : Ω → Prop := fun z ↦ (∀ t ≤ E.horizon,
      (∀ s ≤ t, ((E.toNoise.data.toPhysicalNoiseData.globalData z).path s).val ∈ B ∧
        (E.toNoise.data.toPhysicalNoiseData.globalData z).input s ∈ V) →
      E.OnOwnNoise z t ∧ ∀ s ≤ t, ‖E.bridge.finalStage.state s z‖ ≤ E.radius ∧
        ‖strictPastInput E.world.world s (E.bridge.finalStage.records z false) z‖ ≤
          E.inputBound) ∧
    (∀ a ≤ E.bridge.horizon, (∀ s ≤ a, PhysicalMindState (E.bridge.finalStage.state s z) ∧
      ((E.bridge.toNoiseData.globalData z).path s).val = E.bridge.finalStage.state s z) →
      ∃ δ > 0, ∀ r : ℝ≥0, (r : ℝ) ≤ a + δ → r ≤ E.bridge.horizon →
        (E.bridge.toNoiseData.globalData z).input r =
          strictPastInput E.bridge.world r (E.bridge.finalStage.records z false) z)
  have hQ : ∀ᵐ z ∂E.ground.μ, Q z ∧ R z :=
    ((E.onOwnNoise_of_run hB hV).and E.bridge.input_eq_of_agree).and hR
  obtain ⟨good, hgm, hgsub, hgQ, hgμ, hgcut⟩ :=
    E.local_allowance_event hH ϖ Gd hϖ Eu hEu hEuμ hQ
  refine ⟨good, hgm, hgsub, fun z hz ↦ ⟨(hgQ z hz).2, (hgQ z hz).1.2⟩, hgμ, fun z hz ↦ ?_⟩
  obtain ⟨⟨⟨hown, hinp⟩, -⟩, hgood⟩ := hgQ z hz
  have hzEu := hgsub hz
  set G := E.data.toPhysicalNoiseData.globalData z
  set Tz : ℝ≥0 := (tstar z).toNNReal
  have hTzH : Tz ≤ H := Real.toNNReal_le_iff_le_coe.mpr (htstar z).2
  have hTz : (Tz : ℝ) = tstar z := Real.coe_toNNReal _ (htstar z).1
  have hstateR : ∀ s : ℝ≥0, G.state s = (G.path s).val := fun s ↦ by
    simp only [PhysicalGlobalData.state, PhysicalGlobalData.realPath, ContinuousMap.coe_mk,
      Real.toNNReal_coe]
  have hdrv : ∀ s : ℝ≥0, ∀ c, G.driver s c = E.toNoise.noise.driverPath s z c :=
    fun s c ↦ E.driver_eq hgood s c
  set P : ℝ≥0 → Prop := fun t ↦ ∀ s ≤ t, (G.path s).val ∈ B ∧ G.input s ∈ V
  -- staying in `B × V` up to `t` gives own noise, with every loading bound on `B × V` along it
  have hregion : ∀ t ≤ Tz, P t → E.OnOwnNoise z t ∧ ∀ c β, (∀ x : MindState (Fin N) n T Λ,
      PhysicalMindState x → x ∈ B → ∀ u : Fin N → ℝ, 0 ≤ u → u ∈ V → ∀ q : Fin N → ℝ,
        (∀ i, q i ∈ ({0, 1} : Set ℝ)) → ∑ k, (E.mind.amplitude (x, u, q) c k) ^ 2 ≤ β ^ 2) →
      ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t →
        ∑ k, (E.toNoise.noise.coeff.amp (s, z) (E.bridge.finalStage.state s z) c k) ^ 2 ≤
          β ^ 2 := by
    intro t ht hBU
    obtain ⟨hon, -⟩ := hown t (ht.trans (hTzH.trans hH)) hBU
    obtain ⟨δ, hδ, hδin⟩ := hinp t (ht.trans (hTzH.trans hH)) hon.1
    refine ⟨hon, fun c β hβ ↦ ?_⟩
    filter_upwards [hon.2] with s hs hsI
    rw [hs hsI]
    obtain ⟨hph, heq⟩ := hon.1 s hsI.2
    refine hβ _ hph ?_ _ ?_ ?_ _ ?_
    · rw [← heq]; exact (hBU s hsI.2).1
    · exact E.world.nonnegative z _ (pathRecord_chronological _ _ _ _ _ _) s s.coe_nonneg
    · have hin := hδin s (by have := hsI.2; linarith [hδ]) (hsI.2.trans
        (ht.trans (hTzH.trans hH)))
      change strictPastInput E.bridge.world s (E.bridge.finalStage.records z false) z ∈ V
      rw [← hin]
      exact (hBU s hsI.2).2
    · intro i
      unfold historyPulse
      split_ifs <;> simp
  -- so the innovations stay below their allowances
  have hinside : ∀ t ≤ Tz, P t → E.OnOwnNoise z t ∧ ∀ s ≤ t, ∀ c, |G.driver s c| < ϖ c := by
    intro t ht hBU
    obtain ⟨hon, hreg⟩ := hregion t ht hBU
    have hload : ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t → ∀ c,
        ∑ k, (E.toNoise.noise.coeff.amp (s, z) (E.bridge.finalStage.state s z) c k) ^ 2 ≤
          Gd c ^ 2 := by
      filter_upwards [ae_all_iff.mpr fun c ↦ hreg c (Gd c) (hGd c)] with s hs hsI c
      exact hs c hsI
    refine ⟨hon, fun s hs c ↦ ?_⟩
    rw [hdrv s c]
    exact hgcut z hz t (ht.trans hTzH) hload s hs c
  -- the certificate keeps the run in `B × V` wherever the innovations stay within allowance
  have hcl : ∀ t1 ≤ Tz, (∀ s ≤ t1, ∀ c, |G.driver s c| ≤ ϖ c) → P t1 := by
    intro t1 ht1 hξ s hs
    have h := hclose z hzEu hgood t1 ⟨t1.coe_nonneg, by rw [← hTz]; exact_mod_cast ht1⟩
      (fun r hr c ↦ hξ _ (Real.toNNReal_le_iff_le_coe.mpr hr.2) c) s
      ⟨s.coe_nonneg, by exact_mod_cast hs⟩
    rw [hstateR] at h
    exact h
  have hP : P Tz := by
    refine nnreal_induction (P := P) ?_ (fun s t hst hPt r hr ↦ hPt r (hr.trans hst)) ?_ ?_
    · refine hcl 0 zero_le fun s hs c ↦ ?_
      rw [nonpos_iff_eq_zero.mp hs, G.driver_zero]
      exact abs_zero.le.trans (hϖ c).le
    · intro t ht hbefore
      refine hcl t ht fun s hs c ↦ ?_
      rcases hs.lt_or_eq with hst | rfl
      · exact ((hinside s (hst.le.trans ht) (hbefore s hst)).2 s le_rfl c).le
      · rcases (zero_le : (0 : ℝ≥0) ≤ s).lt_or_eq with hpos | h0
        · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
          have hcont : Continuous fun r : ℝ≥0 ↦ |G.driver r c| :=
            ((continuous_apply c).comp G.driver.continuous).abs
          refine le_of_tendsto (hcont.tendsto s |>.mono_left nhdsWithin_le_nhds)
            (?_ : ∀ᶠ r in 𝓝[<] s, |G.driver r c| ≤ ϖ c)
          filter_upwards [self_mem_nhdsWithin] with r (hr : r < s)
          exact ((hinside r (hr.le.trans ht) (hbefore r hr)).2 r le_rfl c).le
        · rw [← h0, G.driver_zero]
          exact abs_zero.le.trans (hϖ c).le
    · intro t ht hPt
      obtain ⟨-, hlt⟩ := hinside t ht.le hPt
      -- each innovation stays below its allowance a little beyond `t`
      have hev : ∀ c, ∀ᶠ r in 𝓝 t, |G.driver r c| < ϖ c := fun c ↦
        (((continuous_apply c).comp G.driver.continuous).abs.tendsto t).eventually
          (gt_mem_nhds (hlt t le_rfl c))
      obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_all.mpr hev)
      set d : ℝ≥0 := ⟨ε / 2, by positivity⟩
      have hd : 0 < d := by change (0 : ℝ) < ε / 2; positivity
      set t1 := min (t + d) Tz
      refine ⟨t1, lt_min (lt_add_of_pos_right t hd) ht, hcl t1 (min_le_right _ _) fun s hs c ↦ ?_⟩
      rcases le_or_gt s t with hst | hst
      · exact (hlt s hst c).le
      · refine (hεball ?_ c).le
        rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (by exact_mod_cast hst))]
        have : (s : ℝ) ≤ t + ε / 2 := by exact_mod_cast hs.trans (min_le_left _ _)
        linarith
  obtain ⟨hon, hlt⟩ := hinside Tz le_rfl hP
  exact ⟨hon, fun s hs c ↦ hlt _ (Real.toNNReal_le_iff_le_coe.mpr (hTz ▸ hs.2)) c,
    (hregion Tz le_rfl hP).2⟩

open Classical in
/-- **02.20 (RP5)–(RP7), the corridor box on the mind's own noise, with the Claim's loading bound.**
From a fixed start `s₀`: a horizon `H` within the experiment's; allowances `ϖ_c > 0`, at most `ϖ_x`,
`ϖ_W`, `ϖ_v` on the activity, link and value coordinates; the box (activities in `[0,X]`, traces in
`[0,X_r]`, `X ≤ X_r` and the start's traces at most `X_r`, links within `ρ_W` and values within
`ρ_v` of the start's), the trace rates at most `λ_*`, `K_W, K_v ≥ 0` bounding the II and III drifts
on the box at every input of a region `U` and every binary focus, and the closure inequalities;
`G_c` bounding row `c`'s loading of the instance's amplitude at every physical state of the box,
every nonnegative input of `U` and every binary focus (the Claim's box); the box strictly inside the
truncation's ball and `U` within its clamp; a measurable event `E_u` of mass at least `1 − ε_u`, and
a time `t_*(z) ∈ [0,H]` of each draw up to which the run's input stays in `U` on `E_u`. Then on one
measurable event inside `E_u`, of mass at least `1 − min(1, ε_u + Σ_{G_c ≠ 0} 2
exp(−ϖ_c²/(2G_c²H)))`, up to `t_*` the run is on its own noise and every innovation stays below its
allowance: the box closes (`box_closure`) and `own_of_closure` applies. -/
theorem corridor_own (s0 : PhysicalState N n T Λ) (hstart : ∀ z, E.start.state z = s0)
    {H : ℝ≥0} (hH : H ≤ E.horizon) {X Xr ρW ρv KW Kv ϖx ϖW ϖv lam εu : ℝ}
    {Ureg : Set (Fin N → ℝ)} (ϖ Gd : CoordinateIndex (Fin N) n T Λ → ℝ) (hϖ : ∀ c, 0 < ϖ c)
    (hGd : ∀ c, ∀ x : MindState (Fin N) n T Λ, PhysicalMindState x →
      InCorridorBox s0.val X Xr ρW ρv x → ∀ u : Fin N → ℝ, 0 ≤ u → u ∈ Ureg →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
        ∑ k, (E.mind.amplitude (x, u, q) c k) ^ 2 ≤ Gd c ^ 2)
    (hϖx : ∀ i, ϖ (.inr (.inl i)) ≤ ϖx) (hϖW : ∀ i j, ϖ (.inl (i, j)) ≤ ϖW)
    (hϖv : ∀ i b τ, ϖ (.inr (.inr (.inl (i, b, τ)))) ≤ ϖv)
    (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace s0.val i l ≤ Xr)
    (hlam : ∀ l, E.data.toPhysicalNoiseData.data.rate l ≤ lam) (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift E.data.toPhysicalNoiseData.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift E.data.toPhysicalNoiseData.data u q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hcW : KW * H + ϖW < ρW) (hcv : Kv * H + ϖv < ρv)
    (hcx : ∀ i, max (mindActivity s0.val i)
      (1 - E.data.toPhysicalNoiseData.data.activity.g) + 2 * ϖx ≤ X)
    (hboxR : ∀ x, InCorridorBox s0.val X Xr ρW ρv x → ‖x‖ < E.radius)
    (hUR : ∀ u ∈ Ureg, ‖u‖ ≤ E.inputBound)
    (tstar : Ω → ℝ) (htstar : ∀ z, tstar z ∈ Icc (0 : ℝ) H)
    (Eu : Set Ω) (hEu : MeasurableSet Eu) (hEuμ : 1 - εu ≤ E.ground.μ.real Eu)
    (hEuU : ∀ z ∈ Eu, ∀ s ∈ Icc (0 : ℝ) (tstar z),
      (E.data.toPhysicalNoiseData.globalData z).input s ∈ Ureg) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ Eu ∧
      1 - min 1 (εu + ∑ c ∈ Finset.univ.filter (fun c ↦ Gd c ≠ 0),
        2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H)))) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, E.OnOwnNoise z (tstar z).toNNReal ∧ ∀ s ∈ Icc (0 : ℝ) (tstar z), ∀ c,
        |(E.data.toPhysicalNoiseData.globalData z).driver s.toNNReal c| < ϖ c := by
  obtain ⟨good, hgm, hgsub, -, hgμ, hown⟩ := E.own_of_closure hH
    (B := {x | InCorridorBox s0.val X Xr ρW ρv x}) (V := Ureg) (R := fun _ ↦ True) ϖ Gd hϖ hGd hboxR
    hUR tstar htstar
    Eu hEu hEuμ (by
      intro z hz _ t ht hξ s hs
      set G := E.data.toPhysicalNoiseData.globalData z
      have hG0 : G.state 0 = s0.val := by
        rw [physicalGlobal_state_zero]
        change (E.start.state z).val = s0.val
        rw [hstart z]
      have hr0' : ∀ i l, mindTrace (G.state 0) i l ≤ Xr := by rw [hG0]; exact hr0
      have hcx' : ∀ i, max (mindActivity (G.state 0) i) (1 - G.data.activity.g) + 2 * ϖx ≤ X := by
        rw [hG0]; exact hcx
      have hKW' : ∀ s, InCorridorBox (G.state 0) X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
          u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
          ∀ i j, |assembledDrift G.data u q s (.inl (i, j))| ≤ KW := by rw [hG0]; exact hKW
      have hKv' : ∀ s, InCorridorBox (G.state 0) X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
          u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
          ∀ i b τ, |assembledDrift G.data u q s (.inr (.inr (.inl (i, b, τ))))| ≤ Kv := by
        rw [hG0]; exact hKv
      have hbox := G.box_closure (t1 := t) (H := H) (Ureg := Ureg)
        (ht.2.trans (htstar z).2) hXr hr0' hlam hKW0 hKv0
        (fun r hr ↦ hEuU z hz r ⟨hr.1, hr.2.trans ht.2⟩)
        hKW' hKv' (fun r hr i ↦ (hξ r hr _).trans (hϖx i))
        (fun r hr i j ↦ (hξ r hr _).trans (hϖW i j))
        (fun r hr i b τ ↦ (hξ r hr _).trans (hϖv i b τ)) hcW hcv hcx'
      have h := (hbox s hs).1
      rw [hG0] at h
      exact ⟨h, hEuU z hz s ⟨hs.1, hs.2.trans ht.2⟩⟩) (Eventually.of_forall fun _ ↦ trivial)
  exact ⟨good, hgm, hgsub, hgμ, fun z hz ↦ ⟨(hown z hz).1, (hown z hz).2.1⟩⟩

end StateExperiment

end
end MindFormal
