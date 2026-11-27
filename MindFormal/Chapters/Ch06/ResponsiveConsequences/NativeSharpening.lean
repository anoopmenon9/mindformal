import MindFormal.Chapters.Ch06.ResponsiveConsequences.NativeProbability
import MindFormal.Chapters.Ch06.ResponsiveConsequences.Sharpening
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators

/-- SR12–13: all innovations are scaled by chi in the same primitive mind,
world, start and ground. Numerical prefix certificates derive the native error;
no error or desired event is assumed. The two conclusions keep their distinct
native ceiling / attained sustained-target holds and finite-horizon clearances. -/
theorem native_sharpening {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : ℝ → StateExperiment Ω N n T Λ J)
    (I : EquationInstance N n T Λ J) (B : EquationGround Ω J)
    (world : ℝ → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ)
    (startState : Ω → PhysicalState N n T Λ)
    (mind_fixed : ∀ χ, 0 < χ → (E χ).mind =
      {I with amplitude := fun z c j ↦ χ*I.amplitude z c j})
    (ground_fixed : ∀ χ, 0 < χ → (E χ).ground=B)
    (world_fixed : ∀ χ, 0 < χ → (E χ).world.world=world)
    (start_fixed : ∀ χ, 0 < χ → (E χ).start.state=startState)
    (H : ℝ≥0) (hH0 : 0 < H) (hH : ∀ χ, 0 < χ → H ≤ (E χ).horizon)
    (stream : ℝ → Set Ω) (εstream εinit : ℝ → ℝ)
    (streamMass : ∀ χ, 0 < χ → (E χ).ground.μ.real (stream χ)ᶜ ≤ εstream χ)
    (times : Ω → Bool → ℕ → ℝ) (labels : Ω → Bool → ℕ → Fin N)
    (referenceStarts : Ω → PhysicalState N n T Λ)
    (prefixes : Ω → ℕ → ClockHistories N)
    (d0 b L Lu dstream Fmode Lret : ℝ)
    (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hLu : 0 ≤ Lu)
    (hstream : 0 ≤ dstream) (hmode : 0 ≤ Fmode) (hret : 0 ≤ Lret)
    (r : ℕ → ℝ) (Lg Ls : ℝ) (hg : 0 ≤ Lg) (hs : 0 ≤ Ls)
    (event : ℕ → ℝ) (C : ℕ → Bool → ℝ)
    (hC : ∀ j c, 0 ≤ C j c) (hgroup : ∀ j, ∑ c, C j c ≤ event j)
    (initialMass : ∀ χ, 0 < χ → (E χ).ground.μ.real
      {ω | d0 < ‖((E χ).start.state ω).val-(referenceStarts ω).val‖} ≤ εinit χ)
    (modes : ℝ → Ω → ℝ → Set ((Fin N → ℝ)×(Fin N → ℝ)))
    (attained : ∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ t ∈ Icc (0 : ℝ) H,
      (((E χ).supportHistory ω).input t,((E χ).supportHistory ω).pulse t) ∈ modes χ ω t)
    (X Xr ρW ρv KW Kv : ℝ)
    (loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hXr : X ≤ Xr)
    (hr0 : ∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ i l, mindTrace ((E χ).start.state ω).val i l ≤ Xr)
    (hKW : 0 ≤ KW) (hKv : 0 ≤ Kv)
    (capW : ∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes χ ω t,
      ∀ s, PhysicalMindState s →
      InCorridorBox ((E χ).start.state ω).val X Xr ρW ρv s → ∀ i j,
        |assembledDrift (E χ).mind.drift uq.1 uq.2 s (.inl (i,j))| ≤ KW)
    (capv : ∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes χ ω t,
      ∀ s, PhysicalMindState s →
      InCorridorBox ((E χ).start.state ω).val X Xr ρW ρv s → ∀ i b τ,
        |assembledDrift (E χ).mind.drift uq.1 uq.2 s (.inr (.inr (.inl (i,b,τ))))| ≤ Kv)
    (capNoise : ∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes χ ω t,
      ∀ s, PhysicalMindState s →
      InCorridorBox ((E χ).start.state ω).val X Xr ρW ρv s → ∀ c,
        ∑ j, (I.amplitude (s,uq.1,uq.2) c j)^2 ≤ loading c^2)
    (closeW : KW*H+b < ρW) (closev : Kv*H+b < ρv)
    (closex : ∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ i,
      max (mindActivity ((E χ).start.state ω).val i) (1-(E χ).mind.drift.activity.g)+2*b ≤ X)
    (tests : ∀ χ, 0 < χ → ∀ ω ∈ stream χ,
      let G := (E χ).supportHistory ω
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
      (∀ i, i ≠ w c k → 0 ≤ g (τ c k) i → f (τ c k) i < f (τ c k) (w c k))))
    (εstream_limit : Tendsto εstream (𝓝[>] 0) (𝓝 0))
    (εinit_limit : Tendsto εinit (𝓝[>] 0) (𝓝 0)) :
    let cap := 2*(2+⌊(H:ℝ)/I.pause false⌋₊+⌊(H:ℝ)/I.pause true⌋₊)+1
    let A := 2*Real.exp (2*L*H)
    let Γ := 2*Fmode+Lu*Lret
    let err := A*(1+Γ*timeCoefficient A Γ event cap)*(d0+b+Lu*dstream)
    let Z := fun χ ω ↦
      ({(E χ).supportHistory ω with
        start := referenceStarts ω
        driver := 0
        driver_zero := rfl
        driver_trace := fun _ _ _ ↦ rfl} : PhysicalGlobalData N n T Λ)
    let R := fun χ ω ↦ ResponsivePerturbation.reference (Z χ ω) rfl H
    (∀ χ, 0 < χ → (E χ).mind.drift=I.drift ∧ (E χ).world.world=world ∧
      (E χ).start.state=startState) ∧
    (∀ (i : Fin N) (α : ℝ),
      (∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ t ∈ Icc (0:ℝ) H, (R χ ω).target i t ≤ α) →
      (∀ χ, 0 < χ → ∀ ω ∈ stream χ,
        (R χ ω).path.IccExtend H.property 0 (.inr (.inl i)) < α ∧
        err < (α-(R χ ω).path.IccExtend H.property 0 (.inr (.inl i)))*
          Real.exp (-I.drift.activity.ν*H)) →
      Tendsto (fun χ ↦ B.μ.real {ω | ∃ t ∈ Icc (0:ℝ) H,
        α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))}) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun χ ↦ B.μ.real {ω | ∃ t ∈ Icc (0:ℝ) H,
        α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))}ᶜ) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ (i : Fin N) (α access Tlow dx : ℝ), 0 ≤ access → 0 < dx → 0 ≤ α →
      α+dx < Tlow → err ≤ dx →
      (access+Real.log (Tlow/(Tlow-α-dx))/I.drift.activity.ν ≤ H) →
      (∀ χ, 0 < χ → ∀ ω ∈ stream χ, ∀ t ∈ Ioc access
        (access+Real.log (Tlow/(Tlow-α-dx))/I.drift.activity.ν), Tlow ≤ (R χ ω).target i t) →
      Tendsto (fun χ ↦ B.μ.real {ω | ∃ t ∈ Icc (0:ℝ) H,
        α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))}) (𝓝[>] 0) (𝓝 1)) := by
  classical
  intro cap A Γ err Z R
  let : IsProbabilityMeasure B.μ := B.probability
  have drift_eq (χ) (hχ : 0 < χ) : (E χ).mind.drift=I.drift := by
    rw [mind_fixed χ hχ]
    rfl
  have native (χ) (hχ : 0 < χ) :
      ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream χ ∧
        1-Page.completeFailure H b (fun c ↦ χ*loading c)-εstream χ-εinit χ ≤ B.μ.real good ∧
        ∀ ω ∈ good, ∀ t ∈ Icc (0:ℝ) H,
          ‖((E χ).supportHistory ω).state t-(Z χ ω).state t‖ ≤ err := by
    have capN (ω) (hω : ω ∈ stream χ) (t) (ht : t ∈ Icc (0:ℝ) H)
        (uq) (huq : uq ∈ modes χ ω t) (s) (hp : PhysicalMindState s)
        (hb' : InCorridorBox ((E χ).start.state ω).val X Xr ρW ρv s) (c) :
        ∑ j, ((E χ).mind.amplitude (s,uq.1,uq.2) c j)^2 ≤ (χ*loading c)^2 := by
      rw [mind_fixed χ hχ]
      simp only [mul_pow,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (capNoise χ hχ ω hω t ht uq huq s hp hb' c) (sq_nonneg χ)
    obtain ⟨good,hm,hsub,mass,hgood⟩ := responsive_event (E χ) H (hH χ hχ)
      (stream χ) (εstream χ) (εinit χ) (streamMass χ hχ)
      times labels referenceStarts prefixes d0 b L Lu dstream Fmode Lret hd0 hb hL hLu
      hstream hmode hret r Lg Ls hg hs event C hC hgroup (initialMass χ hχ)
      (modes χ) (attained χ hχ) X Xr ρW ρv KW Kv (fun c ↦ χ*loading c)
      hXr (hr0 χ hχ) hKW hKv (capW χ hχ) (capv χ hχ) capN closeW closev
      (closex χ hχ) (tests χ hχ)
    refine ⟨good,hm,hsub,?_,?_⟩
    · simpa only [ground_fixed χ hχ] using mass
    intro ω hω t ht
    have hh := (hgood ω hω).2.2.1 t ht
    have hpause : (E χ).mind.pause=I.pause := by rw [mind_fixed χ hχ]
    simpa only [hpause] using hh
  have price := ((complete_failure_limit (show 0 < (H:ℝ) from hH0) hb loading).add
    εstream_limit).add εinit_limit
  refine ⟨fun χ hχ ↦ ⟨drift_eq χ hχ,world_fixed χ hχ,start_fixed χ hχ⟩,?_,?_⟩
  · intro i α ceiling clearance
    have upper (χ) (hχ : 0 < χ) : B.μ.real {ω | ∃ t ∈ Icc (0:ℝ) H,
        α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))} ≤
          Page.completeFailure H b (fun c ↦ χ*loading c)+εstream χ+εinit χ := by
      obtain ⟨good,hm,hs,mass,hg⟩ := native χ hχ
      have inc : {ω | ∃ t ∈ Icc (0:ℝ) H,
          α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))} ⊆ goodᶜ := by
        rintro ω ⟨t,ht,hit⟩ hω
        have gap := ceiling_gap (R χ ω) i α (clearance χ hχ ω (hs hω)).1
          (ceiling χ hχ ω (hs hω)) t ht
        have bound := (norm_le_pi_norm
          (((E χ).supportHistory ω).state t-(Z χ ω).state t) (.inr (.inl i))).trans (hg ω hω t ht)
        rw [ResponsivePerturbation.reference_state _ _ _ _ ht] at gap
        have hν : (Z χ ω).data.activity.ν=I.drift.activity.ν :=
          congrArg (fun d ↦ d.activity.ν) (drift_eq χ hχ)
        rw [hν] at gap
        have clear := (clearance χ hχ ω (hs hω)).2
        have hh := (abs_le.mp (by simpa only [Pi.sub_apply,Real.norm_eq_abs] using bound)).2
        linarith
      have hc := probReal_add_probReal_compl (μ := B.μ) hm
      exact (measureReal_mono inc).trans (by linarith)
    have hit : Tendsto (fun χ ↦ B.μ.real {ω | ∃ t ∈ Icc (0:ℝ) H,
        α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))}) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using price)
      · exact Eventually.of_forall fun _ ↦ measureReal_nonneg
      · filter_upwards [self_mem_nhdsWithin] with χ hχ
        exact upper χ hχ
    refine ⟨hit,?_⟩
    have hc := (tendsto_const_nhds (x := (1:ℝ))).sub hit
    apply (show Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (1:ℝ)) from by simpa using hc).congr'
    filter_upwards [self_mem_nhdsWithin] with χ hχ
    have hm : MeasurableSet {ω | ∃ t ∈ Icc (0:ℝ) H,
        α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))} := hit_measurable (E χ) H i α
    have hh := probReal_add_probReal_compl (μ := B.μ) hm
    simp only [Set.mem_Icc] at hh ⊢
    linarith only [hh]
  · intro i α access Tlow dx ha hdx hα hT room deadline sustained
    have lower (χ) (hχ : 0 < χ) :
        1-(Page.completeFailure H b (fun c ↦ χ*loading c)+εstream χ+εinit χ) ≤
          B.μ.real {ω | ∃ t ∈ Icc (0:ℝ) H,
            α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))} := by
      obtain ⟨good,hm,hs,mass,hg⟩ := native χ hχ
      have inc : good ⊆ {ω | ∃ t ∈ Icc (0:ℝ) H,
          α ≤ ((E χ).supportHistory ω).state t (.inr (.inl i))} := by
        intro ω hω
        let t := access+Real.log (Tlow/(Tlow-α-dx))/I.drift.activity.ν
        have ht : t ∈ Icc (0:ℝ) H := by
          refine ⟨add_nonneg ha (div_nonneg (Real.log_nonneg ?_) I.activity.ν_pos.le),deadline⟩
          exact (one_le_div (by linarith : 0 < Tlow-α-dx)).mpr (by linarith)
        have hν : (Z χ ω).data.activity.ν=I.drift.activity.ν :=
          congrArg (fun d ↦ d.activity.ν) (drift_eq χ hχ)
        have he : Tlow-(α+dx)=Tlow-α-dx := by ring
        have arrived := reference_arrival (R χ ω) i (Tlow := Tlow) (level := α+dx)
          ha (by linarith) hT
          (by simpa only [he,hν] using deadline)
          (by simpa only [he,hν] using sustained χ hχ ω (hs hω))
        have arrived' : α+dx ≤ (R χ ω).path.IccExtend H.property t (.inr (.inl i)) := by
          simpa only [he,hν] using arrived
        rw [ResponsivePerturbation.reference_state _ _ _ _ ht] at arrived'
        have bound := (norm_le_pi_norm
          (((E χ).supportHistory ω).state t-(Z χ ω).state t) (.inr (.inl i))).trans (hg ω hω t ht)
        have hh := (abs_le.mp (by simpa only [Pi.sub_apply,Real.norm_eq_abs] using bound)).1
        refine ⟨t,ht,?_⟩
        linarith
      have mass' : 1-(Page.completeFailure H b (fun c ↦ χ*loading c)+εstream χ+εinit χ) ≤
          B.μ.real good := by linarith only [mass]
      exact mass'.trans (measureReal_mono inc)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub price) tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with χ hχ
      exact lower χ hχ
    · exact Eventually.of_forall fun _ ↦ measureReal_le_one

end
end MindFormal.ResponsiveConsequences
