import MindFormal.Chapters.Ch06.ResponsiveConsequences.NativeAssembly
import MindFormal.Chapters.Ch06.ResponsiveConsequences.AttainablePassage
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- SR9–SR13 on one event of the original own-noise experiment. The
attainable-mode box closes its original loading, the raw driver bound is
derived, and native_completed derives both histories and the final complete
state bound. Only numerical causal-prefix tests occur among the holds.
Stream and entering failures remain separate; D4 rows have zero price. -/
theorem responsive_event {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    (stream : Set Ω) (εstream εinit : ℝ)
    (streamMass : E.ground.μ.real streamᶜ ≤ εstream)
    (times : Ω → Bool → ℕ → ℝ) (labels : Ω → Bool → ℕ → Fin N)
    (referenceStarts : Ω → PhysicalState N n T Λ)
    (prefixes : Ω → ℕ → ClockHistories N)
    (d0 b L Lu dstream Fmode Lret : ℝ)
    (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hLu : 0 ≤ Lu)
    (hstream : 0 ≤ dstream) (hmode : 0 ≤ Fmode) (hret : 0 ≤ Lret)
    (r : ℕ → ℝ) (Lg Ls : ℝ) (hg : 0 ≤ Lg) (hs : 0 ≤ Ls)
    (event : ℕ → ℝ) (C : ℕ → Bool → ℝ)
    (hC : ∀ j c, 0 ≤ C j c) (hgroup : ∀ j, ∑ c, C j c ≤ event j)
    (initialMass : E.ground.μ.real
      {ω | d0 < ‖(E.start.state ω).val-(referenceStarts ω).val‖} ≤ εinit)
    (modes : Ω → ℝ → Set ((Fin N → ℝ)×(Fin N → ℝ)))
    (attained : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H,
      ((E.supportHistory ω).input t,(E.supportHistory ω).pulse t) ∈ modes ω t)
    (X Xr ρW ρv KW Kv : ℝ)
    (loading : CoordinateIndex (Fin N) n T Λ → ℝ)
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
    (closeW : KW*H+b < ρW) (closev : Kv*H+b < ρv)
    (closex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*b ≤ X)
    (tests : ∀ ω ∈ stream,
      let G := E.supportHistory ω
      let τ := times ω
      let w := labels ω
      let referenceStart := referenceStarts ω
      let Q := prefixes ω
    let Z : PhysicalGlobalData N n T Λ :=
      {G with
        start := referenceStart
        driver := 0
        driver_zero := rfl
        driver_trace := fun _ _ _ ↦ rfl}
    let R := fun j ↦ prefix_reference Z H (Q j)
    let D := G.toFinite H
    let P := fun j ↦ (CoupledPrefix.step^[j]) D.flow.initial
    let A := 2*Real.exp (2*L*H)
    let Γ := 2*Fmode+Lu*Lret
    let z := d0+b+Lu*dstream
    let K := timeCoefficient A Γ event
    let δ := fun j ↦ K j*z
    let err := fun j ↦ A*(1+Γ*K j)*z
    let mismatch := fun j t ↦ Lu*‖D.world.input (((P j).history false).val) t-(R j).input t‖+
      Fmode*‖historyPulse (D.pause true) (((P j).history true).val) t-(R j).mode t‖
    (∀ j, err j < r j) ∧
    (∀ j,
      (∀ c k, k < (P j).count c → (((P j).history c).val.val k).2=Sum.inl (w c k)) →
      (∀ c k, k < (P j).count c → ((Q j c).val.val k)=(τ c k,Sum.inl (w c k))) ∧
      (∀ c k, (P j).count c ≤ k → (Q j c).val.val k=emptyActionSlot (Fin N)) ∧
      (∀ t, (R j).mode t=historyPulse (D.pause true) (Q j true).val t) ∧
      ((∫⁻ t in Ioc (0:ℝ) H, ENNReal.ofReal
        ‖D.world.input (((P j).history false).val) t-(R j).input t‖) ≤
          ENNReal.ofReal (dstream+Lret*prefixTimeError (P j) τ)) ∧
      (∀ t : HorizonTime (H : ℝ), ∀ s, PhysicalMindState s → ‖s-(R j).path t‖ ≤ r j →
        ‖assembledDrift D.data (D.world.input (((P j).history false).val) t)
          (historyPulse (D.pause true) (((P j).history true).val) t) s-
          learningForcing D.data H.coe_nonneg (R j).input (R j).mode (R j).path t‖ ≤
            L*‖s-(R j).path t‖+mismatch j t) ∧
      (∀ c (t : HorizonTime (H : ℝ)) (s : PhysicalState N n T Λ),
        ‖s.val-(R j).path t‖ ≤ r j → ∀ i,
        |D.guard c s i-D.guard c ⟨(R j).path t,(R j).physical t⟩ i| ≤ Lg*‖s.val-(R j).path t‖) ∧
      (∀ c (t : HorizonTime (H : ℝ)) (s : PhysicalState N n T Λ),
        ‖s.val-(R j).path t‖ ≤ r j → ∀ i,
        |D.score c s i-D.score c ⟨(R j).path t,(R j).physical t⟩ i| ≤ Ls*‖s.val-(R j).path t‖) ∧
      (∀ c,
        let k := (P j).count c
        let rbar := referenceRelease D.flow τ c k
        let tbar := τ c k
        let winner := w c k
        (C j c=0 ∧ ∀ t ∈ Icc (max 0 (rbar-δ j)) H, ∀ i,
          D.guard c ((R j).realPath t) i+Lg*err j < 0) ∨
        (C j c=1 ∧ tbar=rbar ∧ rbar+δ j ≤ H ∧
          (∀ t ∈ Icc (max 0 (rbar-δ j)) (rbar+δ j),
            Lg*err j ≤ D.guard c ((R j).realPath t) winner) ∧
          (∀ t ∈ Icc (max 0 (rbar-δ j)) (rbar+δ j), ∀ i, i ≠ winner →
            0 ≤ D.guard c ((R j).realPath t) i+Lg*err j →
              D.score c ((R j).realPath t) i+Ls*err j <
                D.score c ((R j).realPath t) winner-Ls*err j)) ∨
        (∃ m : ℝ, 0 < m ∧ C j c=1+2*Lg/m ∧ rbar ≤ tbar ∧
          let ε := Lg*err j+m*δ j/2
          let rad := 2*ε/m
          0 ≤ tbar-rad ∧ tbar+rad ≤ H ∧
          (∀ t ∈ Ico (max 0 (rbar-δ j)) tbar,
            D.guard c ((R j).realPath t) winner ≤ -m*(tbar-t)) ∧
          (∀ t ∈ Icc tbar (tbar+rad),
            m*(t-tbar) ≤ D.guard c ((R j).realPath t) winner) ∧
          (∀ t ∈ Ico (max 0 (rbar-δ j)) (tbar-rad), ∀ i, i ≠ winner →
            D.guard c ((R j).realPath t) i+ε < 0) ∧
          (∀ t ∈ Icc (tbar-rad) (tbar+rad), ∀ i, i ≠ winner →
            0 ≤ D.guard c ((R j).realPath t) i+Lg*err j →
              Lg*err j ≤ D.guard c ((R j).realPath t) winner ∧
              D.score c ((R j).realPath t) i+Ls*err j <
                D.score c ((R j).realPath t) winner-Ls*err j)))) ∧
    (∀ j, (∀ c k, k < (P j).count c →
      (((P j).history c).val.val k).2=Sum.inl (w c k)) →
      ∀ c k, k < (P j).count c →
      let rbar := if k=0 then 0 else τ c (k-1)+G.pause c
      let g := fun t ↦ G.reads.guards c ((R j).realPath t)
      let f := fun t ↦ G.reads.scores c ((R j).realPath t)
      rbar ≤ τ c k ∧ τ c k ≤ H ∧ 0 ≤ g (τ c k) (w c k) ∧
      (∀ t, rbar ≤ t → t < τ c k → ∀ i, g t i < 0) ∧
      (∀ i, i ≠ w c k → 0 ≤ g (τ c k) i → f (τ c k) i < f (τ c k) (w c k)))) :
    let cap := 2*(2+⌊(H:ℝ)/E.mind.pause false⌋₊+⌊(H:ℝ)/E.mind.pause true⌋₊)+1
    let A := 2*Real.exp (2*L*H)
    let Γ := 2*Fmode+Lu*Lret
    let K := timeCoefficient A Γ event
    let err := A*(1+Γ*K cap)*(d0+b+Lu*dstream)
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-Page.completeFailure H b loading-εstream-εinit ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc (0:ℝ) H,
          InCorridorBox (E.start.state ω).val X Xr ρW ρv ((E.supportHistory ω).state t)) ∧
        let G := E.supportHistory ω
        let Z : PhysicalGlobalData N n T Λ :=
          {G with
            start := referenceStarts ω
            driver := 0
            driver_zero := rfl
            driver_trace := fun _ _ _ ↦ rfl}
        (∀ t ∈ Icc (0:ℝ) H, ‖G.state t-Z.state t‖ ≤ err) ∧
        ∃ j, 0 < j ∧ j ≤ cap ∧
          prefixes ω j=(Z.toFinite H).coupledHistory ∧
          prefixTimeError ((CoupledPrefix.step^[j]) (G.toFinite H).flow.initial) (times ω) ≤
            K cap*(d0+b+Lu*dstream) := by
  classical
  intro cap A Γ K err
  let μ := E.ground.μ
  let : IsProbabilityMeasure μ := E.ground.probability
  let bad := streamᶜ ∪ {ω | d0 < ‖(E.start.state ω).val-(referenceStarts ω).val‖}
  let inner := (toMeasurable μ bad)ᶜ
  have him : MeasurableSet inner := (measurableSet_toMeasurable _ _).compl
  have his (ω) (hω : ω ∈ inner) : ω ∈ stream ∧
      ‖(E.start.state ω).val-(referenceStarts ω).val‖ ≤ d0 := by
    have hn : ω ∉ bad := fun h ↦ hω (subset_toMeasurable μ bad h)
    exact ⟨by simpa [bad] using fun h ↦ hn (Or.inl h),
      le_of_not_gt fun h ↦ hn (Or.inr h)⟩
  have hmass : 1-(εstream+εinit) ≤ μ.real inner := by
    have hbad := (measureReal_union_le (μ := μ) streamᶜ
      {ω | d0 < ‖(E.start.state ω).val-(referenceStarts ω).val‖}).trans
      (add_le_add streamMass initialMass)
    have hc := probReal_add_probReal_compl (μ := μ) him
    have he : μ.real innerᶜ=μ.real bad := by
      simp only [inner,compl_compl,measureReal_def,measure_toMeasurable]
    rw [he] at hc
    linarith
  have noiseCap (ω) (hω : ω ∈ inner) (t) (ht : t ∈ Icc (0:ℝ) H)
      (uq) (huq : uq ∈ modes ω t) (s) (hp : PhysicalMindState s)
      (hb' : InCorridorBox (E.start.state ω).val X Xr ρW ρv s) (c) :
      ∑ j, (E.mind.amplitude (s,uq.1,uq.2) c j)^2 ≤ (Page.completeLoading loading c)^2 := by
    rcases c with ij | (i | (iv | il))
    · exact capNoise ω (his ω hω).1 t ht uq huq s hp hb' _
    · exact capNoise ω (his ω hω).1 t ht uq huq s hp hb' _
    · exact capNoise ω (his ω hω).1 t ht uq huq s hp hb' _
    · simp [E.admission.trace_noise_zero,Page.completeLoading]
  obtain ⟨good,hm,hi,mass,ownbox⟩ := attainable_box E H hH inner him (εstream+εinit)
    hmass modes (fun ω hω ↦ attained ω (his ω hω).1)
    X Xr ρW ρv KW Kv b b b (fun _ ↦ b) (Page.completeLoading loading)
    (fun _ ↦ hb) (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
    hXr (fun ω hω ↦ hr0 ω (his ω hω).1) hKW hKv
    (fun ω hω ↦ capW ω (his ω hω).1)
    (fun ω hω ↦ capv ω (his ω hω).1) noiseCap closeW closev
    (fun ω hω ↦ closex ω (his ω hω).1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity
  have hevent : ∀ j, 0 ≤ event j := fun j ↦
    (Finset.sum_nonneg fun c _ ↦ hC j c).trans (hgroup j)
  have monotoneK := timeCoefficient_mono hA hΓ hevent
  refine ⟨good,hm,fun ω hω ↦ (his ω (hi hω)).1,?_,?_⟩
  · have he : 0 ≤ εstream+εinit := add_nonneg
      (measureReal_nonneg.trans streamMass) (measureReal_nonneg.trans initialMass)
    have hmin (S : ℝ) : min 1 (εstream+εinit+S) ≤ min 1 S+εstream+εinit := by
      rcases le_total S 1 with h | h
      · rw [min_eq_right h]; exact (min_le_right _ _).trans_eq (by ring)
      · rw [min_eq_left h]; linarith [min_le_left (1:ℝ) (εstream+εinit+S)]
    have hh := hmin (∑ c ∈ Finset.univ.filter
      (fun c ↦ Page.completeLoading loading c ≠ 0),
      2*Real.exp (-(b^2/(2*Page.completeLoading loading c^2*H))))
    unfold Page.completeFailure
    linarith
  intro ω hω
  have hωs := (his ω (hi hω)).1
  let G := E.supportHistory ω
  have driver (t : HorizonTime (H:ℝ)) : ‖G.driver ⟨t,t.property.1⟩‖ ≤ b := by
    apply (pi_norm_le_iff_of_nonneg hb.le).mpr
    intro c
    have hh := ((ownbox ω hω).2 t t.property).2.1 c
    change |G.driver ⟨t,t.property.1⟩ c| ≤ b
    have he : (t : ℝ).toNNReal = ⟨t,t.property.1⟩ := by
      apply Subtype.ext
      exact Real.coe_toNNReal _ t.property.1
    rw [he] at hh
    exact hh.le
  obtain ⟨close,next,past⟩ := tests ω hωs
  have native := native_completed H G (times ω) (labels ω) (referenceStarts ω) (prefixes ω)
    d0 b L Lu dstream Fmode Lret hd0 hb.le hL hLu hstream hmode hret
    r Lg Ls hg hs event C hC hgroup (his ω (hi hω)).2 driver close next past
  obtain ⟨j,hj,hcap,_,refhistory,time,_,_,_,state⟩ := native
  have capeq : (G.toFinite H).flow.initial.budget+1=cap := by
    simp only [CoupledPrefix.budget,CoupledPrefix.weight,CoupledPrefix.release,
      CoupledFlow.initial,CoupledFlow.cap,NativeSchedule.initial_release,
      Nat.sub_zero,lt_self_iff_false,ite_false,add_zero]
    change 2*(⌊(H:ℝ)/E.mind.pause false⌋₊+1)+
      2*(⌊(H:ℝ)/E.mind.pause true⌋₊+1)+1=cap
    dsimp [cap]
    omega
  have hjcap : j ≤ cap := by simpa only [capeq] using hcap
  have hK := monotoneK hjcap
  have hz : 0 ≤ d0+b+Lu*dstream := by positivity
  refine ⟨(ownbox ω hω).1,fun t ht ↦ ((ownbox ω hω).2 t ht).1,?_,
    j,hj,hjcap,refhistory,time.trans (mul_le_mul_of_nonneg_right hK hz)⟩
  intro t ht
  apply (state t ht).1.trans
  change A*(1+Γ*K j)*(d0+b+Lu*dstream) ≤ err
  dsimp only [err]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hK hΓ) 1) hA) hz

end
end MindFormal.ResponsiveConsequences
