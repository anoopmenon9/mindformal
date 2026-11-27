import MindFormal.Run.OwnBox
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A prefix-only coefficient certificate. The cut may be the first numerical
answer or any other path-dependent time. It needs no independent noise or
post-cut control: own_allowance_event already pays for every prefix time. -/
theorem pending_box
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    (stop : Ω → ℝ≥0) (hstop : ∀ ω, stop ω ≤ H)
    (stream : Set Ω) (hstream : MeasurableSet stream) (failure : ℝ)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (X Xr rw rv KW Kv bx bW bv lam : ℝ)
    (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, 0 < allowance c)
    (hax : ∀ i, allowance (.inr (.inl i)) ≤ bx)
    (haW : ∀ i j, allowance (.inl (i,j)) ≤ bW)
    (hav : ∀ i b a, allowance (.inr (.inr (.inl (i,b,a)))) ≤ bv)
    (htrace : X ≤ Xr)
    (htrace0 : ∀ ω ∈ stream, ∀ i l, mindTrace (E.start.state ω).val i l ≤ Xr)
    (hrate : ∀ l, E.mind.drift.rate l ≤ lam) (hKW : 0 ≤ KW) (hKv : 0 ≤ Kv)
    (relation : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) (stop ω), ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s (.inl (i,j))| ≤ KW)
    (value : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) (stop ω), ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ Kv)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) (stop ω), ∀ s,
      PhysicalMindState s → InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,q) c j)^2 ≤ loading c^2)
    (hcloseW : KW*H+bW < rw) (hclosev : Kv*H+bv < rv)
    (hclosex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) (stop ω),
        InCorridorBox (E.start.state ω).val X Xr rw rv ((E.supportHistory ω).state t) ∧
        ∀ c, |(E.supportHistory ω).driver t.toNNReal c| ≤ allowance c := by
  obtain ⟨good,hm,hs,_,hp,noise⟩ := E.own_allowance_event hH allowance loading ha
    stream hstream hmass
  refine ⟨good,hm,hs,hp,?_⟩
  intro ω hω
  let G := E.supportHistory ω
  have start_eq := physicalGlobal_state_zero G
  have local_closure (t : ℝ≥0) (ht : t ≤ stop ω)
      (bounds : ∀ s ≤ t, ∀ c, |G.driver s c| ≤ allowance c) :=
    G.box_closure (H := H) (t1 := t)
      (Ureg := {u | ∃ r ∈ Icc (0 : ℝ) t, G.input r=u})
      (by exact_mod_cast ht.trans (hstop ω)) htrace
      (by rw [start_eq]; exact htrace0 ω (hs hω)) hrate hKW hKv
      (fun s hst ↦ ⟨s,hst,rfl⟩)
      (by
        rw [start_eq]
        intro s hb u q _ hu hq i j
        obtain ⟨r,hr,rfl⟩ := hu
        exact relation ω (hs hω) r
          ⟨hr.1,hr.2.trans (by exact_mod_cast ht)⟩ s hb q hq i j)
      (by
        rw [start_eq]
        intro s hb u q _ hu hq i b a
        obtain ⟨r,hr,rfl⟩ := hu
        exact value ω (hs hω) r
          ⟨hr.1,hr.2.trans (by exact_mod_cast ht)⟩ s hb q hq i b a)
      (fun s hst i ↦ (bounds s.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr hst.2) _).trans (hax i))
      (fun s hst i j ↦ (bounds s.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr hst.2) _).trans (haW i j))
      (fun s hst i b a ↦ (bounds s.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr hst.2) _).trans (hav i b a))
      hcloseW hclosev (by rw [start_eq]; exact hclosex ω (hs hω))
  have strict (t : ℝ≥0) (ht : t ≤ stop ω)
      (bounds : ∀ s ≤ t, ∀ c, |G.driver s c| ≤ allowance c) :
      ∀ s ≤ t, ∀ c, |G.driver s c| < allowance c := by
    apply noise ω hω t (ht.trans (hstop ω))
    filter_upwards [] with s hst c
    have hb := (local_closure t ht bounds s
      ⟨s.coe_nonneg,by exact_mod_cast hst.2⟩).1
    rw [start_eq] at hb
    exact amplitude ω (hs hω) s
      ⟨s.coe_nonneg,by exact_mod_cast hst.2.trans ht⟩ _ (G.realPath s).property hb
      _ (G.pulse_mem s) c
  have all := continuous_prefix_barrier (T := stop ω)
    (fun t c ↦ |G.driver t c|) allowance
    (fun c ↦ ((continuous_apply c).comp G.driver.continuous).abs)
    (fun c ↦ by rw [G.driver_zero]; exact abs_zero.le.trans (ha c).le) strict
  intro t ht
  have hb := (local_closure (stop ω) le_rfl
    (fun s hs c ↦ (all s hs c).le) t ht).1
  rw [start_eq] at hb
  exact ⟨hb,fun c ↦ (all t.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr ht.2) c).le⟩

/-- The sharp discounted initial allowance follows from the public convolution
comparison with equal starts; no whole-horizon target bound is required. -/
theorem pending_convolution_error {ν x0 start error0 t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) (f reference error : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 t)
    (hr : IntervalIntegrable reference volume 0 t)
    (he : IntervalIntegrable error volume 0 t)
    (h0 : |x0-start| ≤ error0)
    (bound : ∀ s ∈ Icc 0 t, |f s-reference s| ≤ error s) :
    |expConv ν x0 f t-expConv ν start reference t| ≤
      Real.exp (-ν*t)*error0+ν*∫ s in (0:ℝ)..t, Real.exp (-ν*(t-s))*error s := by
  have hc := expConv_sub_le hν ht hf hr (show |x0-x0| ≤ 0 by simp)
  have hi : (∫ s in (0:ℝ)..t, Real.exp (-ν*(t-s))*|f s-reference s|) ≤
      ∫ s in (0:ℝ)..t, Real.exp (-ν*(t-s))*error s := by
    apply intervalIntegral.integral_mono_on ht
      ((hf.sub hr).abs.continuousOn_mul (by fun_prop))
      (he.continuousOn_mul (by fun_prop))
    intro s hs
    exact mul_le_mul_of_nonneg_left (bound s hs) (Real.exp_pos _).le
  have hid : expConv ν x0 reference t-expConv ν start reference t =
      Real.exp (-ν*t)*(x0-start) := by simp only [expConv]; ring
  have hstart : |expConv ν x0 reference t-expConv ν start reference t| ≤
      Real.exp (-ν*t)*error0 := by
    rw [hid,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
  exact (abs_sub_le (expConv ν x0 f t) (expConv ν x0 reference t)
    (expConv ν start reference t)).trans (by
      have hh := mul_le_mul_of_nonneg_left hi hν.le
      linarith)

end
end MindFormal
