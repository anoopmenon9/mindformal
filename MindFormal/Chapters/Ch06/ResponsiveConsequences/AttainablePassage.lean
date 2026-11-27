import MindFormal.Chapters.Ch06.ResponsiveConsequences.AttainableBox
import MindFormal.Chapters.Ch06.ResponsiveConsequences.EnvelopePassage
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The local innovation estimate used after the attainable-mode enclosure
has been proved. All path premises here are discharged in the theorem below. -/
theorem coordinate_tail_on (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (hH : H ≤ E.horizon) (hpos : 0 < H)
    (good : Set Ω) (own : ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω)
    (c : CoordinateIndex (Fin N) n T Λ) (loading d : ℝ)
    (hd : 0 < d) (hload : loading ≠ 0)
    (cap : ∀ ω ∈ good, ∀ s ∈ Icc (0 : ℝ) H,
      ∑ j, (E.ownLoading ω s c j)^2 ≤ loading^2) :
    E.ground.μ.real {ω | ω ∈ good ∧ ∃ t ∈ Icc (0 : ℝ) H,
      d ≤ |(E.supportHistory ω).driver t.toNNReal c|} ≤
      2*Real.exp (-d^2/(2*(loading^2*H))) := by
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hτ : IsStoppingTime E.ground.filtration (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) :=
    isStoppingTime_const _ 0
  have hσ : IsStoppingTime E.ground.filtration (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := by
    intro t; simp
  have hb := E.ownDuration_exp_bound c hτ hσ H
    (A := univ) MeasurableSet.univ hd (G := loading) (by positivity)
  simp only [probReal_univ,mul_one] at hb
  apply (measureReal_mono (μ := E.ground.μ) ?_).trans hb
  rintro ω ⟨hω,t,ht,he⟩
  refine ⟨mem_univ _,?_,?_⟩
  · refine ⟨t.toNNReal,(Real.toNNReal_le_iff_le_coe.mpr ht.2).trans hH,?_⟩
    have hz : E.ownPath 0 ω c = 0 := by
      rw [← E.own_driver_eq (own ω hω)]
      exact congrFun (E.supportHistory ω).driver_zero c
    have hst : stoppedProcess (fun t ω ↦ E.ownPath t ω c)
        (fun _ : Ω ↦ (0 : WithTop ℝ≥0)+H) t.toNNReal ω = E.ownPath t.toNNReal ω c := by
      simp only [zero_add,stoppedProcess]
      rw [min_eq_left (by exact_mod_cast Real.toNNReal_le_iff_le_coe.mpr ht.2)]
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
      rfl
    have hs0 : stoppedProcess (fun t ω ↦ E.ownPath t ω c)
        (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) t.toNNReal ω = 0 := by
      change stoppedProcess _ (fun _ : Ω ↦ (⊥ : WithTop ℝ≥0)) _ _ = _
      rw [stoppedProcess_const_bot]
      exact hz
    simp only [stoppedProcess_const_top]
    rw [hst,hs0,sub_zero,← E.own_driver_eq (own ω hω)]
    exact he
  · exact Eventually.of_forall fun s htime ↦ by
      have hsH : s ≤ H := WithTop.coe_le_coe.mp (by simpa only [zero_add] using htime.2.1)
      exact cap ω hω s ⟨s.coe_nonneg,by exact_mod_cast hsH⟩

/-- A proved enclosure and own-loading cap imply the two finite passage
bounds. The public attainable certificate below derives these premises. -/
theorem enclosed_passage (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (hH : H ≤ E.horizon) (hpos : 0 < H)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) (error : ℝ)
    (hp : 1-error ≤ E.ground.μ.real enclosure)
    (own : ∀ ω ∈ enclosure, E.own.data.toPhysicalNoiseData.Good ω)
    (i : Fin N) (loading : ℝ) (hload : loading ≠ 0)
    (cap : ∀ ω ∈ enclosure, ∀ s ∈ Icc (0 : ℝ) H,
      ∑ j, (E.ownLoading ω s (.inr (.inl i)) j)^2 ≤ loading^2)
    (lo hi : ℝ → ℝ) (x0 α d : ℝ) (hd : 0 < d)
    (start : ∀ ω ∈ enclosure, mindActivity (E.start.state ω).val i = x0)
    (hint : ∀ t ∈ Icc (0 : ℝ) H,
      IntervalIntegrable lo volume 0 t ∧ IntervalIntegrable hi volume 0 t)
    (bounds : ∀ ω ∈ enclosure, ∀ t ∈ Icc (0 : ℝ) H,
      lo t ≤ (E.supportHistory ω).target i t ∧ (E.supportHistory ω).target i t ≤ hi t) :
    let ν := E.mind.drift.activity.ν
    let V0 := (Real.exp (2*ν*H)-1)/(2*ν)
    let price := error+2*Real.exp (-d^2/(8*loading^2*V0))
    let hit := {ω | ∃ t ∈ Icc (0 : ℝ) H, α ≤ (E.supportHistory ω).x t i}
    ((∀ t ∈ Icc (0 : ℝ) H, expConv ν x0 hi t ≤ α-d) →
      E.ground.μ.real hit ≤ min 1 price) ∧
    ((∃ t ∈ Icc (0 : ℝ) H, α+d ≤ expConv ν x0 lo t) →
      max 0 (1-price) ≤ E.ground.μ.real hit) := by
  classical
  intro ν V0 price hit
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hbad := coordinate_tail_on E hH hpos enclosure own (.inr (.inl i)) loading
    (d/2) (by positivity) hload cap
  let bad := {ω | ω ∈ enclosure ∧ ∃ t ∈ Icc (0 : ℝ) H,
    d/2 ≤ |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))|}
  let tail := 2*Real.exp (-(d/2)^2/(2*(loading^2*H)))
  have hb : E.ground.μ.real bad ≤ tail := hbad
  obtain ⟨good,hgm,hsub,hgood,hmass⟩ := finite_certificate_event E.ground.μ enclosure hm hp
    (fun _ : Unit ↦ bad) (fun _ ↦ tail) (fun _ ↦ hb) (Q := fun _ ↦ True) (ae_of_all _ fun _ ↦
      trivial)
  have hν : 0 < ν := E.mind.drift.activity.ν_pos
  have hV : (H : ℝ) ≤ V0 := by
    dsimp [V0]
    apply (le_div_iff₀ (mul_pos (by norm_num) hν)).mpr
    nlinarith [Real.add_one_le_exp (2*ν*H)]
  have htprice : error+tail ≤ price := by
    have hden : 0 < 8*loading^2*(H : ℝ) := by positivity
    have hden' : 8*loading^2*(H : ℝ) ≤
        8*loading^2*V0 :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    have he : -(d^2/(8*loading^2*(H : ℝ))) ≤
        -(d^2/(8*loading^2*V0)) :=
      neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg d) hden hden')
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num : (0:ℝ) ≤ 2)
    have heq : -(d/2)^2/(2*(loading^2*(H : ℝ))) =
        -(d^2/(8*loading^2*(H : ℝ))) := by ring
    dsimp [price,tail]
    rw [heq]
    simpa only [neg_div,add_comm] using add_le_add_left hh error
  have mass : 1-min 1 price ≤ E.ground.μ.real good := by
    simp only [Finset.univ_unique,Finset.sum_singleton] at hmass
    exact (sub_le_sub_left (min_le_min_left 1 htprice) 1).trans hmass
  have compare (ω) (hω : ω ∈ enclosure) (t) (ht : t ∈ Icc (0 : ℝ) H) :
      expConv ν x0 lo t ≤ (E.supportHistory ω).targetConv i t ∧
      (E.supportHistory ω).targetConv i t ≤ expConv ν x0 hi t := by
    let G := E.supportHistory ω
    have hx : mindActivity (G.state 0) i = x0 := by
      rw [physicalGlobal_state_zero]; exact start ω hω
    change expConv _ x0 lo t ≤ expConv _ (mindActivity (G.state 0) i) (G.target i) t ∧
      expConv _ (mindActivity (G.state 0) i) (G.target i) t ≤ expConv _ x0 hi t
    rw [hx]
    exact ⟨expConv_mono E.mind.drift.activity.ν_pos ht.1 le_rfl
        (hint t ht).1 (G.target_integrable i ht.1)
        (fun s hs ↦ (bounds ω hω s ⟨hs.1,hs.2.trans ht.2⟩).1),
      expConv_mono E.mind.drift.activity.ν_pos ht.1 le_rfl
        (G.target_integrable i ht.1) (hint t ht).2
        (fun s hs ↦ (bounds ω hω s ⟨hs.1,hs.2.trans ht.2⟩).2)⟩
  have path_error (ω) (hω : ω ∈ good) (t) (ht : t ∈ Icc (0 : ℝ) H) :
      |(E.supportHistory ω).x t i-(E.supportHistory ω).targetConv i t| < d := by
    let G := E.supportHistory ω
    have hstrict (s) (hs' : s ∈ Icc (0 : ℝ) H) :
        |G.driver s.toNNReal (.inr (.inl i))| < d/2 := by
      by_contra hn
      exact (hgood ω hω).2 () ⟨hsub hω,s,hs',le_of_not_gt hn⟩
    have hc : Continuous (fun s : ℝ ↦ |G.driver s.toNNReal (.inr (.inl i))|) :=
      (((continuous_apply _).comp G.driver.continuous).comp continuous_real_toNNReal).abs
    obtain ⟨s,hs',hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr H.coe_nonneg) hc.continuousOn
    have hh := G.activity_near_targetConv i (fun z hz ↦ hmax hz) t ht
    exact hh.trans_lt (by linarith [hstrict s hs'])
  refine ⟨?_,?_⟩
  · intro upper
    have incl : hit ⊆ goodᶜ := by
      rintro ω ⟨t,ht,ha⟩ hω
      have he := (abs_lt.mp (path_error ω hω t ht)).2
      have hu := (compare ω (hsub hω) t ht).2
      linarith [upper t ht]
    have hc := probReal_add_probReal_compl (μ := E.ground.μ) hgm
    exact le_min measureReal_le_one ((measureReal_mono incl).trans (by
      have hm1 : min 1 price ≤ price := min_le_right _ _
      linarith))
  · rintro ⟨t,ht,lower⟩
    have incl : good ⊆ hit := by
      intro ω hω
      refine ⟨t,ht,?_⟩
      have he := (abs_lt.mp (path_error ω hω t ht)).1
      have hl := (compare ω (hsub hω) t ht).1
      linarith
    exact max_le measureReal_nonneg
      (((sub_le_sub_left (min_le_right 1 price) 1).trans mass).trans (measureReal_mono incl))

/-- SR10–11 on the charged attainable-history class, with no all-history
or all-binary-mode strengthening. The enclosure is derived before passage. -/
theorem attainable_passage (E : StateExperiment Ω N n T Λ J)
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
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X)
    (hpos : 0 < H) :
    let error := min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H))))
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-error ≤ E.ground.μ.real good ∧
      (∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
        InCorridorBox (E.start.state ω).val X Xr ρW ρv ((E.supportHistory ω).state t)) ∧
      ∀ (i : Fin N), loading (.inr (.inl i)) ≠ 0 →
      ∀ (lo hi : ℝ → ℝ) (x0 α d : ℝ), 0 < d →
      (∀ ω ∈ stream, mindActivity (E.start.state ω).val i = x0) →
      (∀ t ∈ Icc (0 : ℝ) H,
        IntervalIntegrable lo volume 0 t ∧ IntervalIntegrable hi volume 0 t) →
      (∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
        ∀ s, PhysicalMindState s → InCorridorBox (E.start.state ω).val X Xr ρW ρv s →
        lo t ≤ normalizedTarget E.mind.drift.activity.σ E.mind.drift.activity.g
          (assembledInputs E.mind.drift uq.1 uq.2 s) i ∧
        normalizedTarget E.mind.drift.activity.σ E.mind.drift.activity.g
          (assembledInputs E.mind.drift uq.1 uq.2 s) i ≤ hi t) →
      let ν := E.mind.drift.activity.ν
      let V0 := (Real.exp (2*ν*H)-1)/(2*ν)
      let price := error+2*Real.exp (-d^2/(8*loading (.inr (.inl i))^2*V0))
      let hit := {ω | ∃ t ∈ Icc (0 : ℝ) H, α ≤ (E.supportHistory ω).x t i}
      ((∀ t ∈ Icc (0 : ℝ) H, expConv ν x0 hi t ≤ α-d) →
        E.ground.μ.real hit ≤ min 1 price) ∧
      ((∃ t ∈ Icc (0 : ℝ) H, α+d ≤ expConv ν x0 lo t) →
        max 0 (1-price) ≤ E.ground.μ.real hit) := by
  intro error
  obtain ⟨good,hm,hs,hp,hg⟩ := attainable_box E H hH stream hstream failure mass
    modes attained X Xr ρW ρv KW Kv bx bW bv allowance loading ha hax haW hav
    hXr hr0 hKW hKv capW capv capNoise closeW closev closex
  refine ⟨good,hm,hs,hp,fun ω hω t ht ↦ ((hg ω hω).2 t ht).1,?_⟩
  intro i hload lo hi x0 α d hd start hint bounds
  apply enclosed_passage E hH hpos good hm error hp (fun ω hω ↦ (hg ω hω).1)
    i (loading (.inr (.inl i))) hload (fun ω hω t ht ↦ ((hg ω hω).2 t ht).2.2 _)
    lo hi x0 α d hd (fun ω hω ↦ start ω (hs hω)) hint
  intro ω hω t ht
  exact bounds ω (hs hω) t ht _ (attained ω (hs hω) t ht) _
    ((E.supportHistory ω).realPath t).property ((hg ω hω).2 t ht).1

end
end MindFormal.ResponsiveConsequences
