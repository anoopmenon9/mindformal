import MindFormal.Chapters.Ch13.DescribedCashInstrument
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

variable (E : StateExperiment Ω N n T Λ J) (M : ℕ)
    (endTime : ℝ≥0) (hend : endTime ≤ E.horizon)
    (H : Fin M → ℝ≥0) (cap : ℕ → ℝ≥0) (hcap0 : cap 0=0)
    (hcap : ∀ k : Fin M, cap k+H k ≤ endTime)
    (hstep : ∀ k : Fin M, cap k+H k ≤ cap (k+1))
    (R : ∀ k, Ω → FrozenReference E.mind.drift (H k))
    (A : Fin M → Set Ω) (hA : ∀ k, MeasurableSet (A k))
    (ε : Fin M → ℝ) (hε : ∀ k, 1-ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ)
    (range : Fin M → ℝ≥0) (hrange : ∀ k, 0 < range k)
    (hd0 : ∀ k, 0 ≤ d0 k) (hb : ∀ k, 0 < b k) (hL : ∀ k, 0 ≤ L k)
    (hresidual : ∀ k, 0 ≤ residual k) (hinputBill : ∀ k, 0 ≤ inputBill k)
    (hinitial : ∀ h : 0 < M, ∀ ω ∈ A ⟨0,h⟩,
      ‖(E.supportHistory ω).state 0-(R ⟨0,h⟩ ω).start.val‖ ≤ d0 ⟨0,h⟩)
    (hcarry : ∀ k : Fin M, ∀ hk : k.val+1 < M, ∀ ω ∈ A ⟨k.val+1,hk⟩,
      ∀ t : HorizonTime (H k),
      (queryCutValue E (k.val+1) ω : ℝ)=(queryCutValue E k ω : ℝ)+t →
      ∀ x : PhysicalState N n T Λ,
      ‖x.val-(R k ω).path t‖ ≤ errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
      ‖x.val-(R ⟨k.val+1,hk⟩ ω).start.val‖ ≤ d0 ⟨k.val+1,hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ k, ∀ ω ∈ A k, IntervalIntegrable (m k ω) volume 0 (H k : ℝ))
    (hbudget : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      (∫ s in (0 : ℝ)..(t : ℝ),m k ω s) ≤ residual k+inputBill k)
    (hlocal : ∀ k, ∀ ω ∈ A k, ∀ hist, ChronologicalHistory hist →
      ∀ t : HorizonTime (H k), ∀ x : PhysicalState N n T Λ,
      ‖x.val-(R k ω).path t‖ ≤ room k → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) →
      ‖assembledDrift E.mind.drift
        (strictPastInput E.world.world ((queryCutValue E k ω : ℝ)+t) hist ω) q x.val-
        frozenForcing E.mind.drift (H k).coe_nonneg (R k ω).input (R k ω).mode (R k ω).path t‖ ≤
        L k*‖x.val-(R k ω).path t‖+m k ω t)
    (hgeometry : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      room k+‖(R k ω).path t-(R k ω).start.val‖+d0 k < range k)
    (G : Fin M → innovationIndex N n T → ℝ)
    (hV : ∀ k i, 0 < G k i)
    (hloading : ∀ k, ∀ ω ∈ A k,
      ∀ s0 : PhysicalState N n T Λ, ‖s0.val-(R k ω).start.val‖ ≤ d0 k →
      ∀ x : ℝ≥0 → PhysicalState N n T Λ,
      ∀ hist : ℝ≥0 → FiniteActionHistory (Fin N), (∀ s, ChronologicalHistory (hist s)) →
      ∀ q : ℝ≥0 → Fin N → ℝ, (∀ s i, q s i ∈ ({0,1} : Set ℝ)) → ∀ i,
      (∫⁻ s in Ioc 0 E.horizon,
        if (queryCutValue E k ω : WithTop ℝ≥0) < s ∧
          (s : WithTop ℝ≥0) ≤ (queryCutValue E k ω : WithTop ℝ≥0)+H k ∧
          ‖(x s).val-s0.val‖ ≤ range k
        then ∑ j, ‖E.mind.amplitude
          ((x s).val,strictPastInput E.world.world s (hist s) ω,q s) (innovationRow i) j‖ₑ^2
        else 0 ∂timeMeasure) ≤ ENNReal.ofReal (G k i))
    (hroom : ∀ k, errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ k, 0 ≤ LO k)
    (hread : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k), ∀ x : PhysicalState N n T Λ,
      ‖x.val-(R k ω).path t‖ ≤ room k → ∀ i,
      |E.mind.reads.scores false x i-referenceScore E (R k ω) t i| ≤
        LO k*‖x.val-(R k ω).path t‖)

local notation "Es" k:max => errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)
local notation "Err" k:max => LO k * Es k
local notation "Qstage" k:max => min 1 (ε k+excursionBill (b k) (G k) (H k))

include E M endTime hend H cap hcap0 hcap hstep R A hA ε hε d0 b L residual inputBill room
  range hrange hd0 hb hL hresidual hinputBill hinitial hcarry m hm hbudget hlocal hgeometry G hV
  hloading hroom LO hLO hread

/- Every finite, possibly adaptive, catalogue is answered by the original
native race. Only answers outside the complete comparator's error band are
forced; answers within the band may take either binary value. -/
variable {C : Type*}
    (port : Fin M → Fin 2 ↪ Fin N) (cell : Fin M → C)
    (amount : Fin M → Ω → ℝ) (F : C → Ω → ℝ → ℝ) (Q : C → Ω → ℝ)
    (e : C → ℝ) (χ : Fin M → Ω → ℝ)
    (hχ : ∀ k ω, 0 < χ k ω)
    (hports : ∀ k i, E.mind.reads.outputs (port k i)=true)
    (hcontrast : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      referenceScore E (R k ω) t (port k 0)-referenceScore E (R k ω) t (port k 1)=
        χ k ω*(Q (cell k) ω-F (cell k) ω (amount k ω)))
    (hband : ∀ k, ∀ ω ∈ A k, 2*(LO k * errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) ≤ χ k ω*e (cell k))
    (hdeadline : ∀ k, ∀ ω ∈ A k, E.mind.reads.actionBar ≤
      max (referenceScore E (R k ω) ⟨H k,by positivity,le_rfl⟩ (port k 0))
        (referenceScore E (R k ω) ⟨H k,by positivity,le_rfl⟩ (port k 1))-(LO k * errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)))
    (hoffmenu : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      ∀ i, i ≠ port k 0 → i ≠ port k 1 → E.mind.reads.outputs i=true →
        referenceScore E (R k ω) t i+(LO k * errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) < E.mind.reads.actionBar)
    (heligible : ∀ k : Fin M, queryPause E k ≤ (H k : ℝ))

include port cell amount F Q e χ hχ hports hcontrast hband hdeadline hoffmenu heligible

/-- A catalogue may mix positive-slope point inverses and verified inverse
intervals. The point branch derives its exact outer tests by the mean value
theorem on the complete comparator; the interval branch permits multiple
roots. Native thin-band answers remain valid and a missing bracket censors. -/
theorem cash_margins_price_native
    (B : Set Ω) (hB : MeasurableSet B) (εinstrument : ℝ)
    (hBprob : 1-εinstrument ≤ E.ground.μ.real B)
    (decode : C → Ω → (Fin M → Fin N ⊕ Unit) → Option ℝ)
    (lo hi : C → Ω → ℝ) (grid tolerance : C → ℝ) (represented : C → Ω → Set ℝ) (point : C → Bool)
    (hleft : ∀ k ω, point (cell k)=false → amount k ω < lo (cell k) ω →
      F (cell k) ω (amount k ω) < Q (cell k) ω-e (cell k))
    (hright : ∀ k ω, point (cell k)=false → hi (cell k) ω < amount k ω →
      Q (cell k) ω+e (cell k) < F (cell k) ω (amount k ω))
    (hsound : ∀ ω ∈ B, ∀ word : Fin M → Fin N ⊕ Unit, ∀ c r,
      decode c ω word=some r →
      ∃ a b : Fin M, cell a=c ∧ cell b=c ∧ amount a ω ≤ amount b ω ∧
        (word a=Sum.inl (port a 0)) ≠ (word b=Sum.inl (port b 0)) ∧
        amount b ω-amount a ω+tolerance c ≤ grid c ∧
        r ∈ Icc (amount a ω-tolerance c) (amount b ω+tolerance c) ∧ r ∈ represented c ω)
    (htotal : ∀ ω ∈ B, ∀ word : Fin M → Fin N ⊕ Unit, ∀ c,
      (∃ a b : Fin M, cell a=c ∧ cell b=c ∧ amount a ω ≤ amount b ω ∧
        word a=Sum.inl (port a 0) ∧ word b=Sum.inl (port b 1)) →
      ∃ r, decode c ω word=some r)
    (sign : C → ℝ) (hsign : ∀ c, |sign c|=1)
    (root slope : C → Ω → ℝ)
    (Ilo Ihi : C → Ω → ℝ)
    (hpoint : ∀ c ω, point c=true →
      lo c ω=root c ω-e c/slope c ω ∧ hi c ω=root c ω+e c/slope c ω)
    (hpointData : ∀ c ω, point c=true →
      root c ω ∈ Icc (Ilo c ω) (Ihi c ω) ∧ F c ω (root c ω)=Q c ω ∧
      0 < slope c ω ∧ 0 ≤ e c ∧ ContinuousOn (F c ω) (Icc (Ilo c ω) (Ihi c ω)) ∧
      DifferentiableOn ℝ (F c ω) (Ioo (Ilo c ω) (Ihi c ω)) ∧
      ∀ x ∈ Ioo (Ilo c ω) (Ihi c ω), slope c ω ≤ deriv (F c ω) x)
    (hamount : ∀ k ω, point (cell k)=true → amount k ω ∈ Icc (Ilo (cell k) ω) (Ihi (cell k) ω)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B ∧
      1-min 1 (∑ k,Qstage k)-εinstrument ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∀ k : Fin M, (∃ t, ∃ j : Fin 2,
          E.supportRecord endTime false k ω=(t,Sum.inl (port k j))) ∧
          (F (cell k) ω (amount k ω) < Q (cell k) ω-e (cell k) →
            (E.supportRecord endTime false k ω).2=Sum.inl (port k 0)) ∧
          (Q (cell k) ω+e (cell k) < F (cell k) ω (amount k ω) →
            (E.supportRecord endTime false k ω).2=Sum.inl (port k 1))) ∧
        (∀ c r, decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2)=some r →
          r ∈ Icc (lo c ω-grid c) (hi c ω+grid c) ∩ represented c ω ∧
          (point c=true →
            |sign c*r-sign c*root c ω| ≤ e c/slope c ω+grid c)) ∧
        (∀ c, (∃ a b : Fin M, cell a=c ∧ cell b=c ∧ amount a ω ≤ amount b ω ∧
          F c ω (amount a ω) < Q c ω-e c ∧ Q c ω+e c < F c ω (amount b ω)) →
          ∃ r, decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2)=some r) := by
  have hl : ∀ k ω, amount k ω < lo (cell k) ω →
      F (cell k) ω (amount k ω) < Q (cell k) ω-e (cell k) := by
    intro k ω hk
    cases hp : point (cell k) with
    | false => exact hleft k ω hp hk
    | true =>
      obtain ⟨hr,hq,hs,he,hc,hd,hv⟩ := hpointData (cell k) ω hp
      rw [(hpoint (cell k) ω hp).1] at hk
      exact (slope_outer (F (cell k) ω) hr hq hs he hc hd hv).1 _ (hamount k ω hp) hk
  have hh : ∀ k ω, hi (cell k) ω < amount k ω →
      Q (cell k) ω+e (cell k) < F (cell k) ω (amount k ω) := by
    intro k ω hk
    cases hp : point (cell k) with
    | false => exact hright k ω hp hk
    | true =>
      obtain ⟨hr,hq,hs,he,hc,hd,hv⟩ := hpointData (cell k) ω hp
      rw [(hpoint (cell k) ω hp).2] at hk
      exact (slope_outer (F (cell k) ω) hr hq hs he hc hd hv).2 _ (hamount k ω hp) hk
  obtain ⟨good,hm,hgoodB,hp,hg⟩ := cash_instrument_price_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    port cell amount F Q e χ hχ hports hcontrast hband hdeadline hoffmenu heligible
    B hB εinstrument hBprob decode lo hi grid tolerance represented hl hh hsound htotal sign hsign root slope
  refine ⟨good,hm,hgoodB,hp,?_⟩
  intro ω hω
  have hn := hg ω hω
  refine ⟨hn.1,?_,hn.2.2⟩
  intro c r hr
  have hc := hn.2.1 c r hr
  exact ⟨hc.1,fun hp ↦ hc.2 (hpoint c ω hp)⟩


/-- L55: the native price/inverse-interval certificate uses only price controls.
The side of a mean is applied separately by the original directional wrapper. -/
theorem cash_margins_native
    (B : Set Ω) (hB : MeasurableSet B) (εinstrument : ℝ)
    (hBprob : 1-εinstrument ≤ E.ground.μ.real B)
    (decode : C → Ω → (Fin M → Fin N ⊕ Unit) → Option ℝ)
    (lo hi : C → Ω → ℝ) (grid tolerance : C → ℝ) (represented : C → Ω → Set ℝ) (point : C → Bool)
    (hleft : ∀ k ω, point (cell k)=false → amount k ω < lo (cell k) ω →
      F (cell k) ω (amount k ω) < Q (cell k) ω-e (cell k))
    (hright : ∀ k ω, point (cell k)=false → hi (cell k) ω < amount k ω →
      Q (cell k) ω+e (cell k) < F (cell k) ω (amount k ω))
    (hsound : ∀ ω ∈ B, ∀ word : Fin M → Fin N ⊕ Unit, ∀ c r,
      decode c ω word=some r →
      ∃ a b : Fin M, cell a=c ∧ cell b=c ∧ amount a ω ≤ amount b ω ∧
        (word a=Sum.inl (port a 0)) ≠ (word b=Sum.inl (port b 0)) ∧
        amount b ω-amount a ω+tolerance c ≤ grid c ∧
        r ∈ Icc (amount a ω-tolerance c) (amount b ω+tolerance c) ∧ r ∈ represented c ω)
    (htotal : ∀ ω ∈ B, ∀ word : Fin M → Fin N ⊕ Unit, ∀ c,
      (∃ a b : Fin M, cell a=c ∧ cell b=c ∧ amount a ω ≤ amount b ω ∧
        word a=Sum.inl (port a 0) ∧ word b=Sum.inl (port b 1)) →
      ∃ r, decode c ω word=some r)
    (sign : C → ℝ) (hsign : ∀ c, |sign c|=1)
    (root slope : C → Ω → ℝ) (mean : C → Ω → ℝ)
    (seeking : C → Bool)
    (hdirection : ∀ c ω r, r ∈ Icc (lo c ω-grid c) (hi c ω+grid c) ∩ represented c ω →
      (seeking c=true → mean c ω < sign c*r) ∧
      (seeking c=false → sign c*r < mean c ω))
    (Ilo Ihi : C → Ω → ℝ)
    (hpoint : ∀ c ω, point c=true →
      lo c ω=root c ω-e c/slope c ω ∧ hi c ω=root c ω+e c/slope c ω)
    (hpointData : ∀ c ω, point c=true →
      root c ω ∈ Icc (Ilo c ω) (Ihi c ω) ∧ F c ω (root c ω)=Q c ω ∧
      0 < slope c ω ∧ 0 ≤ e c ∧ ContinuousOn (F c ω) (Icc (Ilo c ω) (Ihi c ω)) ∧
      DifferentiableOn ℝ (F c ω) (Ioo (Ilo c ω) (Ihi c ω)) ∧
      ∀ x ∈ Ioo (Ilo c ω) (Ihi c ω), slope c ω ≤ deriv (F c ω) x)
    (hamount : ∀ k ω, point (cell k)=true → amount k ω ∈ Icc (Ilo (cell k) ω) (Ihi (cell k) ω)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B ∧
      1-min 1 (∑ k,Qstage k)-εinstrument ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∀ k : Fin M, (∃ t, ∃ j : Fin 2,
          E.supportRecord endTime false k ω=(t,Sum.inl (port k j))) ∧
          (F (cell k) ω (amount k ω) < Q (cell k) ω-e (cell k) →
            (E.supportRecord endTime false k ω).2=Sum.inl (port k 0)) ∧
          (Q (cell k) ω+e (cell k) < F (cell k) ω (amount k ω) →
            (E.supportRecord endTime false k ω).2=Sum.inl (port k 1))) ∧
        (∀ c r, decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2)=some r →
          r ∈ Icc (lo c ω-grid c) (hi c ω+grid c) ∩ represented c ω ∧
          (point c=true →
            |sign c*r-sign c*root c ω| ≤ e c/slope c ω+grid c) ∧
          (seeking c=true → mean c ω < sign c*r) ∧
          (seeking c=false → sign c*r < mean c ω)) ∧
        (∀ c, (∃ a b : Fin M, cell a=c ∧ cell b=c ∧ amount a ω ≤ amount b ω ∧
          F c ω (amount a ω) < Q c ω-e c ∧ Q c ω+e c < F c ω (amount b ω)) →
          ∃ r, decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2)=some r) := by
  obtain ⟨good,hm,hgoodB,hp,hg⟩ := cash_margins_price_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    port cell amount F Q e χ hχ hports hcontrast hband hdeadline hoffmenu heligible
    B hB εinstrument hBprob decode lo hi grid tolerance represented point hleft hright hsound htotal sign hsign root slope
    Ilo Ihi hpoint hpointData hamount
  refine ⟨good,hm,hgoodB,hp,?_⟩
  intro ω hω
  have hn := hg ω hω
  refine ⟨hn.1,?_,hn.2.2⟩
  intro c r hr
  have hc := hn.2.1 c r hr
  exact ⟨hc.1,hc.2,(hdirection c ω r hc.1).1,(hdirection c ω r hc.1).2⟩

/-- The four signs are inferred from the entire actual native catalogue.
The independently verified endpoint coverage gives a returned amount in
all four cells; no point cash equivalent or native response is assumed. -/
theorem cash_fourfold_native
    (B : Set Ω) (hB : MeasurableSet B) (εinstrument : ℝ)
    (hBprob : 1-εinstrument ≤ E.ground.μ.real B)
    (decode : C → Ω → (Fin M → Fin N ⊕ Unit) → Option ℝ)
    (lo hi : C → Ω → ℝ) (grid tolerance : C → ℝ) (represented : C → Ω → Set ℝ) (point : C → Bool)
    (hleft : ∀ k ω, point (cell k)=false → amount k ω < lo (cell k) ω →
      F (cell k) ω (amount k ω) < Q (cell k) ω-e (cell k))
    (hright : ∀ k ω, point (cell k)=false → hi (cell k) ω < amount k ω →
      Q (cell k) ω+e (cell k) < F (cell k) ω (amount k ω))
    (hsound : ∀ ω ∈ B, ∀ word : Fin M → Fin N ⊕ Unit, ∀ c r,
      decode c ω word=some r →
      ∃ a b : Fin M, cell a=c ∧ cell b=c ∧ amount a ω ≤ amount b ω ∧
        (word a=Sum.inl (port a 0)) ≠ (word b=Sum.inl (port b 0)) ∧
        amount b ω-amount a ω+tolerance c ≤ grid c ∧
        r ∈ Icc (amount a ω-tolerance c) (amount b ω+tolerance c) ∧ r ∈ represented c ω)
    (htotal : ∀ ω ∈ B, ∀ word : Fin M → Fin N ⊕ Unit, ∀ c,
      (∃ a b : Fin M, cell a=c ∧ cell b=c ∧ amount a ω ≤ amount b ω ∧
        word a=Sum.inl (port a 0) ∧ word b=Sum.inl (port b 1)) →
      ∃ r, decode c ω word=some r)
    (sign : C → ℝ) (hsign : ∀ c, |sign c|=1)
    (root slope : C → Ω → ℝ) (mean : C → Ω → ℝ)
    (seeking : C → Bool)
    (hdirection : ∀ c ω r, r ∈ Icc (lo c ω-grid c) (hi c ω+grid c) ∩ represented c ω →
      (seeking c=true → mean c ω < sign c*r) ∧
      (seeking c=false → sign c*r < mean c ω))
    (Ilo Ihi : C → Ω → ℝ)
    (hpoint : ∀ c ω, point c=true →
      lo c ω=root c ω-e c/slope c ω ∧ hi c ω=root c ω+e c/slope c ω)
    (hpointData : ∀ c ω, point c=true →
      root c ω ∈ Icc (Ilo c ω) (Ihi c ω) ∧ F c ω (root c ω)=Q c ω ∧
      0 < slope c ω ∧ 0 ≤ e c ∧ ContinuousOn (F c ω) (Icc (Ilo c ω) (Ihi c ω)) ∧
      DifferentiableOn ℝ (F c ω) (Ioo (Ilo c ω) (Ihi c ω)) ∧
      ∀ x ∈ Ioo (Ilo c ω) (Ihi c ω), slope c ω ≤ deriv (F c ω) x)
    (hamount : ∀ k ω, point (cell k)=true → amount k ω ∈ Icc (Ilo (cell k) ω) (Ihi (cell k) ω))
    (fourCell : Bool → Bool → C)
    (hfourSign : ∀ loss rare, sign (fourCell loss rare)=if loss then -1 else 1)
    (hfourSeeking : ∀ loss rare, seeking (fourCell loss rare)=Bool.xor loss rare)
    (hbracket : ∀ loss rare, ∀ ω ∈ B,
      ∃ a b : Fin M, cell a=fourCell loss rare ∧ cell b=fourCell loss rare ∧
        amount a ω ≤ amount b ω ∧
        F (fourCell loss rare) ω (amount a ω) < Q (fourCell loss rare) ω-e (fourCell loss rare) ∧
        Q (fourCell loss rare) ω+e (fourCell loss rare) < F (fourCell loss rare) ω (amount b ω)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k)-εinstrument ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ loss rare : Bool, ∃ r,
        decode (fourCell loss rare) ω (fun k ↦ (E.supportRecord endTime false k ω).2)=some r ∧
        r ∈ Icc (lo (fourCell loss rare) ω-grid (fourCell loss rare))
          (hi (fourCell loss rare) ω+grid (fourCell loss rare)) ∩ represented (fourCell loss rare) ω ∧
        (if loss then (if rare then (-1 : ℝ) else 1) else (if rare then 1 else -1))*
          ((if loss then -r else r)-mean (fourCell loss rare) ω) > 0 := by
  classical
  have := E.ground.probability
  obtain ⟨good,hm,hgoodB,hp,hg⟩ := cash_margins_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    port cell amount F Q e χ hχ hports hcontrast hband hdeadline hoffmenu heligible
    B hB εinstrument hBprob decode lo hi grid tolerance represented point hleft hright hsound htotal sign hsign root slope mean seeking hdirection
    Ilo Ihi hpoint hpointData hamount
  refine ⟨good,hm,hp,?_⟩
  intro ω hω loss rare
  have hn := hg ω hω
  obtain ⟨r,hr⟩ := hn.2.2 (fourCell loss rare) (hbracket loss rare ω (hgoodB hω))
  have hc := hn.2.1 (fourCell loss rare) r hr
  refine ⟨r,hr,hc.1,?_⟩
  have hd := hc.2.2
  have hs := hfourSign loss rare
  have hk := hfourSeeking loss rare
  cases loss <;> cases rare
  · have hh := hd.2 (by simpa using hk)
    rw [hs] at hh
    norm_num at hh ⊢
    linarith
  · have hh := hd.1 (by simpa using hk)
    rw [hs] at hh
    norm_num at hh ⊢
    linarith
  · have hh := hd.1 (by simpa using hk)
    rw [hs] at hh
    norm_num at hh ⊢
    linarith
  · have hh := hd.2 (by simpa using hk)
    rw [hs] at hh
    norm_num at hh ⊢
    linarith

end
end MindFormal.DescribedChoice
