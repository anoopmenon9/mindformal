import MindFormal.Run.ComparisonCertificate
import MindFormal.Chapters.Ch15.NativeMargins
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- PF1.7: only inputs on the original reachable history enter the coefficient
conditions. Every focus mode and every state of the proposed box is retained.
The box and common innovation event are conclusions, not certificate fields. -/
theorem reachable_report_box
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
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
    (relation : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s (.inl (i,j))| ≤ KW)
    (value : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ Kv)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      PhysicalMindState s → InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,q) c j)^2 ≤ loading c^2)
    (hcloseW : KW*H+bW < rw) (hclosev : Kv*H+bv < rv)
    (hclosex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
        InCorridorBox (E.start.state ω).val X Xr rw rv ((E.supportHistory ω).state t) ∧
        ∀ c, |(E.supportHistory ω).driver t.toNNReal c| ≤ allowance c := by
  obtain ⟨good,hm,hs,_,hp,hn⟩ := E.own_allowance_event hH allowance loading ha
    stream hstream hmass
  refine ⟨good,hm,hs,hp,?_⟩
  intro ω hω
  let G := E.supportHistory ω
  have initial : G.state 0 = (E.start.state ω).val := physicalGlobal_state_zero G
  let inputs : Set (Fin N → ℝ) := {u | ∃ t ∈ Icc (0 : ℝ) H, G.input t = u}
  have closed (t : ℝ≥0) (ht : t ≤ H)
      (bounds : ∀ s ≤ t, ∀ c, |G.driver s c| ≤ allowance c) :
      ∀ s ∈ Icc (0 : ℝ) t,
        InCorridorBox (E.start.state ω).val X Xr rw rv (G.state s) := by
    have hc := G.box_closure (H := H) (t1 := t) (Ureg := inputs)
      (by exact_mod_cast ht) htrace (by rw [initial]; exact htrace0 ω (hs hω))
      hrate hKW hKv
      (fun s hst ↦ ⟨s,⟨hst.1,hst.2.trans (by exact_mod_cast ht)⟩,rfl⟩)
      (by rw [initial]; intro s hbox u q _ hu hq; rcases hu with ⟨r,hr,rfl⟩
          exact relation ω (hs hω) r hr s hbox q hq)
      (by rw [initial]; intro s hbox u q _ hu hq; rcases hu with ⟨r,hr,rfl⟩
          exact value ω (hs hω) r hr s hbox q hq)
      (fun s hst i ↦ (bounds s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hst.2) _).trans (hax i))
      (fun s hst i j ↦ (bounds s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hst.2) _).trans (haW i j))
      (fun s hst i b a ↦ (bounds s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hst.2) _).trans (hav i b a))
      hcloseW hclosev (by rw [initial]; exact hclosex ω (hs hω))
    simpa only [initial] using fun s hst ↦ (hc s hst).1
  have strict (t : ℝ≥0) (ht : t ≤ H)
      (bounds : ∀ s ≤ t, ∀ c, |G.driver s c| ≤ allowance c) :
      ∀ s ≤ t, ∀ c, |G.driver s c| < allowance c := by
    apply hn ω hω t ht
    filter_upwards [] with s hst c
    exact amplitude ω (hs hω) s ⟨s.coe_nonneg,by exact_mod_cast hst.2.trans ht⟩ _
      (G.realPath s).property (closed t ht bounds s ⟨s.coe_nonneg,by exact_mod_cast hst.2⟩)
      _ (G.pulse_mem s) c
  have allBounds := continuous_prefix_barrier (fun s c ↦ |G.driver s c|) allowance
    (fun c ↦ ((continuous_apply c).comp G.driver.continuous).abs)
    (fun c ↦ by rw [G.driver_zero]; exact abs_zero.le.trans (ha c).le) strict
  have allWeak : ∀ s ≤ H, ∀ c, |G.driver s c| ≤ allowance c :=
    fun s hst c ↦ (allBounds s hst c).le
  intro t ht
  exact ⟨closed H le_rfl allWeak t ht,
    allWeak t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)⟩

end
end MindFormal
