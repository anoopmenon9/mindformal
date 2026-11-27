import MindFormal.Run.OwnBox
import MindFormal.Run.ReachableLearning.Reference
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
open MathFin.ItoIntegralL2 (timeMeasure)

/-- SR10 without S286's refused all-chronological-history premise. Only
attainable modes on the charged stream are tested. Two applications of the
existing prefix barrier close the state box and then its own innovations. -/
theorem attainable_box (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (hH : H ≤ E.horizon)
    (stream : Set Ω) (hstream : MeasurableSet stream) (failure : ℝ)
    (mass : 1-failure ≤ E.ground.μ.real stream)
    (modes : Ω → ℝ → Set ((Fin N → ℝ)×(Fin N → ℝ)))
    (attained : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H,
      ((E.supportHistory ω).input t,(E.supportHistory ω).pulse t) ∈ modes ω t)
    (X Xr ρW ρv KW Kv bx bW bv : ℝ)
    (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, 0 < allowance c)
    (hax : ∀ i, allowance (.inr (.inl i)) ≤ bx)
    (haW : ∀ i j, allowance (.inl (i,j)) ≤ bW)
    (hav : ∀ i b τ, allowance (.inr (.inr (.inl (i,b,τ)))) ≤ bv)
    (hXr : X ≤ Xr)
    (hr0 : ∀ ω ∈ stream, ∀ i l, mindTrace (E.start.state ω).val i l ≤ Xr)
    (hKW : 0 ≤ KW) (hKv : 0 ≤ Kv)
    (capW : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s, PhysicalMindState s →
      InCorridorBox (E.start.state ω).val X Xr ρW ρv s → ∀ i j,
        |assembledDrift E.mind.drift uq.1 uq.2 s (.inl (i,j))| ≤ KW)
    (capv : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s, PhysicalMindState s →
      InCorridorBox (E.start.state ω).val X Xr ρW ρv s → ∀ i b τ,
        |assembledDrift E.mind.drift uq.1 uq.2 s (.inr (.inr (.inl (i,b,τ))))| ≤ Kv)
    (capNoise : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s, PhysicalMindState s →
      InCorridorBox (E.start.state ω).val X Xr ρW ρv s → ∀ c,
        ∑ j, (E.mind.amplitude (s,uq.1,uq.2) c j)^2 ≤ loading c^2)
    (closeW : KW*H+bW < ρW) (closev : Kv*H+bv < ρv)
    (closex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) H,
          InCorridorBox (E.start.state ω).val X Xr ρW ρv ((E.supportHistory ω).state t) ∧
          (∀ c, |(E.supportHistory ω).driver t.toNNReal c| < allowance c) ∧
          ∀ c, ∑ j, (E.ownLoading ω t c j)^2 ≤ loading c^2 := by
  obtain ⟨good,hm,hs,hg,hp,hnoise⟩ :=
    E.own_allowance_event hH allowance loading ha stream hstream mass
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ⟨hg ω hω,?_⟩⟩
  let G := E.supportHistory ω
  have hstart : G.state 0 = (E.start.state ω).val := physicalGlobal_state_zero G
  let P : ℝ≥0 → Prop := fun t ↦ ∀ s ≤ t, ∀ c, |G.driver s c| ≤ allowance c
  have hbox : ∀ t ≤ H, P t → ∀ s ∈ Icc (0 : ℝ) t,
      InCorridorBox (E.start.state ω).val X Xr ρW ρv (G.state s) := by
    intro t ht hP
    have act (s) (hs' : s ∈ Icc (0 : ℝ) t) (i) :
        mindActivity (G.state s) i ≤ X := by
      have hn := G.activity_near_targetConv i (fun z hz ↦
        (hP z.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hz.2) _).trans (hax i)) s hs'
      have hc := closex ω (hs hω) i
      rw [← hstart] at hc
      change max (mindActivity (G.state 0) i) (1-G.data.activity.g)+2*bx ≤ X at hc
      linarith [(abs_le.mp hn).2,G.targetConv_le i hs'.1]
    have trace (s) (hs' : s ∈ Icc (0 : ℝ) t) (i l) : mindTrace (G.state s) i l ≤ Xr :=
      G.trace_le hs'.1 hXr (by rw [hstart]; exact hr0 ω (hs hω))
        (fun z hz ↦ act z ⟨hz.1,hz.2.trans hs'.2⟩) i l
    let index : ((Fin N×Fin N)⊕(Fin N×Fin n×T)) → CoordinateIndex (Fin N) n T Λ :=
      Sum.elim Sum.inl (fun z ↦ .inr (.inr (.inl z)))
    let radius : ((Fin N×Fin N)⊕(Fin N×Fin n×T)) → ℝ := Sum.elim (fun _ ↦ ρW) (fun _ ↦ ρv)
    let f := fun s : ℝ≥0 ↦ fun c ↦ |G.state s (index c)-G.state 0 (index c)|
    have from_prefix (s : ℝ≥0) (hs' : s ≤ t) (hprefix : ∀ z ≤ s, ∀ c, f z c ≤ radius c)
        (z : ℝ≥0) (hz : z ≤ s) :
        InCorridorBox (E.start.state ω).val X Xr ρW ρv (G.state z) := by
      rw [← hstart]
      have hzT : (z : ℝ) ≤ t := by exact_mod_cast hz.trans hs'
      exact ⟨fun i ↦ ⟨(G.realPath z).property.1 i,act z ⟨z.coe_nonneg,hzT⟩ i⟩,
        fun i l ↦ ⟨(G.realPath z).property.2 i l,trace z ⟨z.coe_nonneg,hzT⟩ i l⟩,
        fun i j ↦ hprefix z hz (.inl (i,j)),fun i b τ ↦ hprefix z hz (.inr (i,b,τ))⟩
    have strict (s : ℝ≥0) (hs' : s ≤ t) (hprefix : ∀ z ≤ s, ∀ c, f z c ≤ radius c) :
        ∀ z ≤ s, ∀ c, f z c < radius c := by
      intro z hz c
      have hzH : (z : ℝ) ≤ H := by exact_mod_cast (hz.trans hs').trans ht
      have coeff (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) z) :=
        from_prefix s hs' hprefix r.toNNReal
          ((Real.toNNReal_le_iff_le_coe.mpr hr.2.le).trans hz)
      rcases c with ⟨i,j⟩ | ⟨i,b,τ⟩
      · have hb := G.coord_bound (.inl (i,j)) rfl z.coe_nonneg (K := KW) (fun r hr ↦ by
          have hh := coeff r hr
          rw [Real.coe_toNNReal r hr.1.le] at hh
          exact capW ω (hs hω) r ⟨hr.1.le,hr.2.le.trans hzH⟩ _
            (attained ω (hs hω) r ⟨hr.1.le,hr.2.le.trans hzH⟩) _ (G.realPath r).property hh i j)
        have hn := (hP z (hz.trans hs') _).trans (haW i j)
        have hk := mul_le_mul_of_nonneg_left hzH hKW
        simp only [Real.toNNReal_coe] at hb
        dsimp [f,index,radius]
        simpa only [Real.toNNReal_coe] using (hb.trans (add_le_add hk hn)).trans_lt closeW
      · have hb := G.coord_bound (.inr (.inr (.inl (i,b,τ)))) rfl z.coe_nonneg (K := Kv) (fun r
        hr ↦ by
          have hh := coeff r hr
          rw [Real.coe_toNNReal r hr.1.le] at hh
          exact capv ω (hs hω) r ⟨hr.1.le,hr.2.le.trans hzH⟩ _
            (attained ω (hs hω) r ⟨hr.1.le,hr.2.le.trans hzH⟩) _ (G.realPath r).property hh i b τ)
        have hn := (hP z (hz.trans hs') _).trans (hav i b τ)
        have hk := mul_le_mul_of_nonneg_left hzH hKv
        simp only [Real.toNNReal_coe] at hb
        dsimp [f,index,radius]
        simpa only [Real.toNNReal_coe] using (hb.trans (add_le_add hk hn)).trans_lt closev
    have hraw := continuous_prefix_barrier f radius
      (fun c ↦ (((continuous_apply _).comp G.state.continuous).comp NNReal.continuous_coe).sub
        continuous_const |>.abs) (fun c ↦ by
          rcases c with ⟨i,j⟩ | ⟨i,b,τ⟩
          · dsimp [f,radius]; simpa using (show 0 ≤ ρW from by
              have h0 := (ha (.inl (i,j))).trans_le (haW i j)
              linarith [mul_nonneg hKW H.coe_nonneg])
          · dsimp [f,radius]; simpa using (show 0 ≤ ρv from by
              have h0 := (ha (.inr (.inr (.inl (i,b,τ))))).trans_le (hav i b τ)
              linarith [mul_nonneg hKv H.coe_nonneg])) strict
    intro s hs'
    have hb := from_prefix t le_rfl (fun z hz c ↦ (hraw z hz c).le) s.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr hs'.2)
    simpa only [Real.coe_toNNReal s hs'.1] using hb
  have strict : ∀ t ≤ H, P t → ∀ s ≤ t, ∀ c, |G.driver s c| < allowance c := by
    intro t ht hP
    apply hnoise ω hω t ht
    exact Eventually.of_forall fun s hs' c ↦ capNoise ω (hs hω) s
      ⟨s.coe_nonneg,by exact_mod_cast hs'.2.trans ht⟩ _
      (attained ω (hs hω) s ⟨s.coe_nonneg,by exact_mod_cast hs'.2.trans ht⟩) _
      (G.realPath s).property (hbox t ht hP s ⟨s.coe_nonneg,by exact_mod_cast hs'.2⟩) c
  have hraw := continuous_prefix_barrier (fun s c ↦ |G.driver s c|) allowance
    (fun c ↦ ((continuous_apply c).comp G.driver.continuous).abs)
    (fun c ↦ by rw [G.driver_zero]; exact abs_zero.le.trans (ha c).le) strict
  have hboxH := hbox H le_rfl (fun s hs' c ↦ (hraw s hs' c).le)
  intro t ht
  exact ⟨hboxH t ht,fun c ↦ hraw t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) c,
    capNoise ω (hs hω) t ht _ (attained ω (hs hω) t ht) _ (G.realPath t).property (hboxH t ht)⟩

end
end MindFormal.ResponsiveConsequences
