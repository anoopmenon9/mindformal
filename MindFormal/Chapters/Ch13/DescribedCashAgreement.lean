import MindFormal.Chapters.Ch13.DescribedCashMargins
import MindFormal.Chapters.Ch13.DescribedLocalAgreement
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {N n : ℕ} {T Λ J : Type*}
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

omit hend cap hcap0 hcap hstep R A hA hε d0 L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry m hm hbudget hlocal hgeometry hV hloading hroom LO hLO hread χ hχ hports hcontrast hband hdeadline hoffmenu heligible in
/-- An unchanged comparator answers the direct mean query consistently
with every bracketed signed cash equivalent outside the same complete band.
The same joint entering-clock and continuation law also gives the exact
same response distribution at a separately presented query. -/
theorem cash_agreement_price_of_event
    (B : Set Ω) (εinstrument : ℝ)
    (decode : C → Ω → (Fin M → Fin N ⊕ Unit) → Option ℝ)
    (lo hi : C → Ω → ℝ) (grid : C → ℝ) (represented : C → Ω → Set ℝ) (point : C → Bool)
    (hleft : ∀ k ω, point (cell k)=false → amount k ω < lo (cell k) ω →
      F (cell k) ω (amount k ω) < Q (cell k) ω-e (cell k))
    (hright : ∀ k ω, point (cell k)=false → hi (cell k) ω < amount k ω →
      Q (cell k) ω+e (cell k) < F (cell k) ω (amount k ω))
    (sign : C → ℝ)
    (root slope : C → Ω → ℝ) (mean : C → Ω → ℝ)
    (Ilo Ihi : C → Ω → ℝ)
    (hpoint : ∀ c ω, point c=true →
      lo c ω=root c ω-e c/slope c ω ∧ hi c ω=root c ω+e c/slope c ω)
    (hpointData : ∀ c ω, point c=true →
      root c ω ∈ Icc (Ilo c ω) (Ihi c ω) ∧ F c ω (root c ω)=Q c ω ∧
      0 < slope c ω ∧ 0 ≤ e c ∧ ContinuousOn (F c ω) (Icc (Ilo c ω) (Ihi c ω)) ∧
      DifferentiableOn ℝ (F c ω) (Ioo (Ilo c ω) (Ihi c ω)) ∧
      ∀ x ∈ Ioo (Ilo c ω) (Ihi c ω), slope c ω ≤ deriv (F c ω) x)
    (hamount : ∀ k ω, point (cell k)=true → amount k ω ∈ Icc (Ilo (cell k) ω) (Ihi (cell k) ω))
    (meanSlot : C → Fin M) (meanMagnitude : C → Ω → ℝ)
    (hmeanCell : ∀ c, cell (meanSlot c)=c)
    (hmeanAmount : ∀ c ω, amount (meanSlot c) ω=meanMagnitude c ω)
    (hmeanSign : ∀ c ω, mean c ω=sign c*meanMagnitude c ω)
    (loss : C → Bool) (hconvention : ∀ c, sign c=if loss c then -1 else 1)
    (hgrid : ∀ c, 0 ≤ grid c)
    (hclear : ∀ c, ∀ ω ∈ B, meanMagnitude c ω < lo c ω-grid c ∨ hi c ω+grid c < meanMagnitude c ω)
    (hbracket : ∀ c, ∀ ω ∈ B, ∃ a b : Fin M, cell a=c ∧ cell b=c ∧ amount a ω ≤ amount b ω ∧
      F c ω (amount a ω) < Q c ω-e c ∧ Q c ω+e c < F c ω (amount b ω))
    (E' : StateExperiment Ω' N n T Λ J) (directCell : C) (directIndex : ℕ)
    (hreads : E'.mind.reads=E.mind.reads)
    (hlaw : E.ground.μ.map (queryObservation E endTime (meanSlot directCell))=
      E'.ground.μ.map (queryObservation E' endTime directIndex))
    (price_event : ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B ∧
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
          ∃ r, decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2)=some r)) :
    E.ground.μ.map (E.supportRecord endTime false (meanSlot directCell))=
      E'.ground.μ.map (E'.supportRecord endTime false directIndex) ∧
    (∀ c ω (I : Set ℝ) r, StrictMonoOn (F c ω) I → r ∈ I → meanMagnitude c ω ∈ I →
      F c ω r=Q c ω →
      (0 < sign c*(Q c ω-F c ω (meanMagnitude c ω)) ↔ mean c ω < sign c*r) ∧
      (sign c*(Q c ω-F c ω (meanMagnitude c ω)) < 0 ↔ sign c*r < mean c ω)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k)-εinstrument ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ c, ∃ r,
        decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2)=some r ∧
        (mean c ω < sign c*r ↔
          (E.supportRecord endTime false (meanSlot c) ω).2=
            Sum.inl (port (meanSlot c) (if loss c then 1 else 0))) := by
  classical
  refine ⟨local_agreement_law E E' endTime (meanSlot directCell) directIndex hreads hlaw,?_,?_⟩
  · intro c ω I r hm hr hmean hq
    rw [hmeanSign]
    apply monotone_mean_agreement (F c ω) I (Q c ω) r (meanMagnitude c ω) (sign c)
      hm hr hmean hq
    cases hc : loss c
    · exact Or.inl (by simpa only [hc,Bool.false_eq_true,ite_false] using hconvention c)
    · exact Or.inr (by simpa only [hc,ite_true] using hconvention c)
  obtain ⟨good,hm,hgoodB,hp,hg⟩ := price_event
  refine ⟨good,hm,hp,?_⟩
  intro ω hω c
  have hn := hg ω hω
  obtain ⟨r,hr⟩ := hn.2.2 c (hbracket c ω (hgoodB hω))
  have hc := (hn.2.1 c r hr).1.1
  have hpos : F c ω (meanMagnitude c ω) < Q c ω-e c →
      (E.supportRecord endTime false (meanSlot c) ω).2=Sum.inl (port (meanSlot c) 0) := by
    intro hh
    apply (hn.1 (meanSlot c)).2.1
    simpa only [hmeanCell,hmeanAmount] using hh
  have hneg : Q c ω+e c < F c ω (meanMagnitude c ω) →
      (E.supportRecord endTime false (meanSlot c) ω).2=Sum.inl (port (meanSlot c) 1) := by
    intro hh
    apply (hn.1 (meanSlot c)).2.2
    simpa only [hmeanCell,hmeanAmount] using hh
  have h01 : port (meanSlot c) 0 ≠ port (meanSlot c) 1 := by
    intro hh
    have hh := (port (meanSlot c)).injective hh
    norm_num at hh
  refine ⟨r,hr,?_⟩
  rw [hmeanSign,hconvention]
  rcases hclear c ω (hgoodB hω) with hl | hh
  · have htest : F c ω (meanMagnitude c ω) < Q c ω-e c := by
      have ht : amount (meanSlot c) ω < lo (cell (meanSlot c)) ω := by
        rw [hmeanAmount,hmeanCell]
        linarith [hgrid c]
      cases hpointC : point c with
      | false =>
        have hh := hleft (meanSlot c) ω (by simpa only [hmeanCell] using hpointC) ht
        simpa only [hmeanCell,hmeanAmount] using hh
      | true =>
        obtain ⟨hroot,hq,hs,he,hcont,hdiff,hderiv⟩ := hpointData c ω hpointC
        have ht' : meanMagnitude c ω < root c ω-e c/slope c ω := by
          rw [hmeanAmount,hmeanCell,(hpoint c ω hpointC).1] at ht
          exact ht
        have hmem := hamount (meanSlot c) ω (by simpa only [hmeanCell] using hpointC)
        exact (slope_outer (F c ω) hroot hq hs he hcont hdiff hderiv).1 _
          (by simpa only [hmeanCell,hmeanAmount] using hmem) ht'
    rw [hpos htest]
    have hmr : meanMagnitude c ω < r := hl.trans_le hc.1
    cases hloss : loss c <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul]
    · simp [hmr]
    · simp [h01,not_lt_of_ge hmr.le]
  · have htest : Q c ω+e c < F c ω (meanMagnitude c ω) := by
      have ht : hi (cell (meanSlot c)) ω < amount (meanSlot c) ω := by
        rw [hmeanAmount,hmeanCell]
        linarith [hgrid c]
      cases hpointC : point c with
      | false =>
        have hh := hright (meanSlot c) ω (by simpa only [hmeanCell] using hpointC) ht
        simpa only [hmeanCell,hmeanAmount] using hh
      | true =>
        obtain ⟨hroot,hq,hs,he,hcont,hdiff,hderiv⟩ := hpointData c ω hpointC
        have ht' : root c ω+e c/slope c ω < meanMagnitude c ω := by
          rw [hmeanAmount,hmeanCell,(hpoint c ω hpointC).2] at ht
          exact ht
        have hmem := hamount (meanSlot c) ω (by simpa only [hmeanCell] using hpointC)
        exact (slope_outer (F c ω) hroot hq hs he hcont hdiff hderiv).2 _
          (by simpa only [hmeanCell,hmeanAmount] using hmem) ht'
    rw [hneg htest]
    have hmr : r < meanMagnitude c ω := hc.2.trans_lt hh
    cases hloss : loss c <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul]
    · simp [h01.symm,not_lt_of_ge hmr.le]
    · simp [hmr]


/-- L55: the same native price certificate gives agreement on each certified
preparation. Its mean may lie on either side separately; no fixed risk direction is used. -/
theorem cash_agreement_price_native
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
    (Ilo Ihi : C → Ω → ℝ)
    (hpoint : ∀ c ω, point c=true →
      lo c ω=root c ω-e c/slope c ω ∧ hi c ω=root c ω+e c/slope c ω)
    (hpointData : ∀ c ω, point c=true →
      root c ω ∈ Icc (Ilo c ω) (Ihi c ω) ∧ F c ω (root c ω)=Q c ω ∧
      0 < slope c ω ∧ 0 ≤ e c ∧ ContinuousOn (F c ω) (Icc (Ilo c ω) (Ihi c ω)) ∧
      DifferentiableOn ℝ (F c ω) (Ioo (Ilo c ω) (Ihi c ω)) ∧
      ∀ x ∈ Ioo (Ilo c ω) (Ihi c ω), slope c ω ≤ deriv (F c ω) x)
    (hamount : ∀ k ω, point (cell k)=true → amount k ω ∈ Icc (Ilo (cell k) ω) (Ihi (cell k) ω))
    (meanSlot : C → Fin M) (meanMagnitude : C → Ω → ℝ)
    (hmeanCell : ∀ c, cell (meanSlot c)=c)
    (hmeanAmount : ∀ c ω, amount (meanSlot c) ω=meanMagnitude c ω)
    (hmeanSign : ∀ c ω, mean c ω=sign c*meanMagnitude c ω)
    (loss : C → Bool) (hconvention : ∀ c, sign c=if loss c then -1 else 1)
    (hgrid : ∀ c, 0 ≤ grid c)
    (hclear : ∀ c, ∀ ω ∈ B, meanMagnitude c ω < lo c ω-grid c ∨ hi c ω+grid c < meanMagnitude c ω)
    (hbracket : ∀ c, ∀ ω ∈ B, ∃ a b : Fin M, cell a=c ∧ cell b=c ∧ amount a ω ≤ amount b ω ∧
      F c ω (amount a ω) < Q c ω-e c ∧ Q c ω+e c < F c ω (amount b ω))
    (E' : StateExperiment Ω' N n T Λ J) (directCell : C) (directIndex : ℕ)
    (hreads : E'.mind.reads=E.mind.reads)
    (hlaw : E.ground.μ.map (queryObservation E endTime (meanSlot directCell))=
      E'.ground.μ.map (queryObservation E' endTime directIndex)) :
    E.ground.μ.map (E.supportRecord endTime false (meanSlot directCell))=
      E'.ground.μ.map (E'.supportRecord endTime false directIndex) ∧
    (∀ c ω (I : Set ℝ) r, StrictMonoOn (F c ω) I → r ∈ I → meanMagnitude c ω ∈ I →
      F c ω r=Q c ω →
      (0 < sign c*(Q c ω-F c ω (meanMagnitude c ω)) ↔ mean c ω < sign c*r) ∧
      (sign c*(Q c ω-F c ω (meanMagnitude c ω)) < 0 ↔ sign c*r < mean c ω)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k)-εinstrument ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ c, ∃ r,
        decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2)=some r ∧
        (mean c ω < sign c*r ↔
          (E.supportRecord endTime false (meanSlot c) ω).2=
            Sum.inl (port (meanSlot c) (if loss c then 1 else 0))) := by
  apply cash_agreement_price_of_event E M endTime H ε b G
    port cell amount F Q e B εinstrument decode lo hi grid represented point
    hleft hright sign root slope mean Ilo Ihi hpoint hpointData hamount
    meanSlot meanMagnitude hmeanCell hmeanAmount hmeanSign loss hconvention
    hgrid hclear hbracket E' directCell directIndex hreads hlaw
  obtain ⟨good,hm,hgoodB,hp,hg⟩ := cash_margins_price_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    port cell amount F Q e χ hχ hports hcontrast hband hdeadline hoffmenu heligible
    B hB εinstrument hBprob decode lo hi grid tolerance represented point
    hleft hright hsound htotal sign hsign root slope
    Ilo Ihi hpoint hpointData hamount
  exact ⟨good,hm,hgoodB,hp,hg⟩


/-- L55: the same native price certificate gives agreement on each certified
preparation. Its mean may lie on either side separately; no fixed risk direction is used. -/
theorem cash_agreement_native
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
    (meanSlot : C → Fin M) (meanMagnitude : C → Ω → ℝ)
    (hmeanCell : ∀ c, cell (meanSlot c)=c)
    (hmeanAmount : ∀ c ω, amount (meanSlot c) ω=meanMagnitude c ω)
    (hmeanSign : ∀ c ω, mean c ω=sign c*meanMagnitude c ω)
    (loss : C → Bool) (hconvention : ∀ c, sign c=if loss c then -1 else 1)
    (hgrid : ∀ c, 0 ≤ grid c)
    (hclear : ∀ c, ∀ ω ∈ B, meanMagnitude c ω < lo c ω-grid c ∨ hi c ω+grid c < meanMagnitude c ω)
    (hbracket : ∀ c, ∀ ω ∈ B, ∃ a b : Fin M, cell a=c ∧ cell b=c ∧ amount a ω ≤ amount b ω ∧
      F c ω (amount a ω) < Q c ω-e c ∧ Q c ω+e c < F c ω (amount b ω))
    (E' : StateExperiment Ω' N n T Λ J) (directCell : C) (directIndex : ℕ)
    (hreads : E'.mind.reads=E.mind.reads)
    (hlaw : E.ground.μ.map (queryObservation E endTime (meanSlot directCell))=
      E'.ground.μ.map (queryObservation E' endTime directIndex)) :
    E.ground.μ.map (E.supportRecord endTime false (meanSlot directCell))=
      E'.ground.μ.map (E'.supportRecord endTime false directIndex) ∧
    (∀ c ω (I : Set ℝ) r, StrictMonoOn (F c ω) I → r ∈ I → meanMagnitude c ω ∈ I →
      F c ω r=Q c ω →
      (0 < sign c*(Q c ω-F c ω (meanMagnitude c ω)) ↔ mean c ω < sign c*r) ∧
      (sign c*(Q c ω-F c ω (meanMagnitude c ω)) < 0 ↔ sign c*r < mean c ω)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k)-εinstrument ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ c, ∃ r,
        decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2)=some r ∧
        (mean c ω < sign c*r ↔
          (E.supportRecord endTime false (meanSlot c) ω).2=
            Sum.inl (port (meanSlot c) (if loss c then 1 else 0))) := by
  apply cash_agreement_price_of_event E M endTime H ε b G
    port cell amount F Q e B εinstrument decode lo hi grid represented point
    hleft hright sign root slope mean Ilo Ihi hpoint hpointData hamount
    meanSlot meanMagnitude hmeanCell hmeanAmount hmeanSign loss hconvention
    hgrid hclear hbracket E' directCell directIndex hreads hlaw
  obtain ⟨good,hm,hgoodB,hp,hg⟩ := cash_margins_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    port cell amount F Q e χ hχ hports hcontrast hband hdeadline hoffmenu heligible
    B hB εinstrument hBprob decode lo hi grid tolerance represented point
    hleft hright hsound htotal sign hsign root slope mean seeking hdirection
    Ilo Ihi hpoint hpointData hamount
  refine ⟨good,hm,hgoodB,hp,?_⟩
  intro ω hω
  have hn := hg ω hω
  refine ⟨hn.1,?_,hn.2.2⟩
  intro c r hr
  have hc := hn.2.1 c r hr
  exact ⟨hc.1,hc.2.1⟩

end
end MindFormal.DescribedChoice
