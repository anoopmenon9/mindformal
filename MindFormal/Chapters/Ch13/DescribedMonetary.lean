import MindFormal.Chapters.Ch13.DescribedReports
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

variable 
    (lower upper : Fin M → Ω → ℝ) (hlower : ∀ k ω, 0 ≤ lower k ω)
    (hwindow : ∀ k ω, lower k ω ≤ upper k ω) (hupper : ∀ k ω, upper k ω ≤ H k)
    (hpause : ∀ k : Fin M, ∀ ω, queryPause E k ≤ upper k ω)
    (word : Ω → Fin M → Fin N)
    (houtput : ∀ k, ∀ ω ∈ A k, E.mind.reads.outputs (word ω k)=true)
    (hbefore : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      queryPause E k ≤ (t : ℝ) → (t : ℝ) < lower k ω →
      ∀ i, E.mind.reads.outputs i=true → referenceScore E (R k ω) t i+(LO k * errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) < E.mind.reads.actionBar)
    (hqual : ∀ k, ∀ ω ∈ A k, E.mind.reads.actionBar ≤ referenceScore E (R k ω)
      ⟨upper k ω,(hlower k ω).trans (hwindow k ω),hupper k ω⟩ (word ω k)-(LO k * errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)))
    (horder : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k), (t : ℝ) ∈ Icc (lower k ω) (upper k ω) →
      ∀ i, i ≠ word ω k → E.mind.reads.outputs i=true →
      E.mind.reads.actionBar ≤ referenceScore E (R k ω) t i+(LO k * errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) →
        referenceScore E (R k ω) t i+(LO k * errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) < referenceScore E (R k ω) t (word ω k)-(LO k * errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)))
include lower upper hlower hwindow hupper hpause word houtput hbefore hqual horder

/-- The calibrated first choice and the separately acquired later numerical
reports are joint native observations on the same retained full state.
Their decoded gap pays both quantization and the complete retention bill. -/
theorem reversal_native {K : Type*}
    (slot : K → Fin M) (read : K → PhysicalState N n T Λ → ℝ)
    (price : K → ℝ → ℝ) (baseline : K → Ω → ℝ)
    (decode : K → Ω → (Fin M → Fin N ⊕ Unit) → ℝ)
    (εreport referenceRetention LR LJ : K → ℝ)
    (hLR : ∀ c, 0 ≤ LR c) (hLJ : ∀ c, 0 ≤ LJ c)
    (href : ∀ c, ∀ ω ∈ A (slot c), ∀ t : HorizonTime (H (slot c)),
      |read c ⟨(R (slot c) ω).path t,(R (slot c) ω).physical t⟩-baseline c ω| ≤ referenceRetention c)
    (hreadLocal : ∀ c, ∀ ω ∈ A (slot c), ∀ t : HorizonTime (H (slot c)),
      ∀ x : PhysicalState N n T Λ, ‖x.val-(R (slot c) ω).path t‖ ≤ room (slot c) →
      |read c x-read c ⟨(R (slot c) ω).path t,(R (slot c) ω).physical t⟩| ≤
        LR c*‖x.val-(R (slot c) ω).path t‖)
    (hquantize : ∀ c, ∀ ω ∈ A (slot c), ∀ t : HorizonTime (H (slot c)),
      ∀ x : PhysicalState N n T Λ, ‖x.val-(R (slot c) ω).path t‖ ≤ room (slot c) →
      |decode c ω (fun k ↦ Sum.inl (word ω k))-price c (read c x)| ≤ εreport c)
    (hmap : ∀ c ω y, |y-baseline c ω| ≤ referenceRetention c+LR c*Es (slot c) →
      |price c y-price c (baseline c ω)| ≤ LJ c*|y-baseline c ω|)
    (separate : K → K → Prop)
    (hgap : ∀ a b, separate a b → ∀ ω,
      εreport a+LJ a*(referenceRetention a+LR a*Es (slot a))+
        (εreport b+LJ b*(referenceRetention b+LR b*Es (slot b))) <
          price b (baseline b ω)-price a (baseline a ω))
    (hM : 0 < M) (highProbability : Fin N)
    (hfirst : ∀ ω, word ω ⟨0,hM⟩=highProbability)
    (reportP reportDollar : K) (_hlater : 0 < (slot reportP).val ∧ 0 < (slot reportDollar).val)
    (hseparate : separate reportP reportDollar) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∃ t ∈ Icc ((queryCutValue E 0 ω : ℝ)+lower ⟨0,hM⟩ ω)
          ((queryCutValue E 0 ω : ℝ)+upper ⟨0,hM⟩ ω),
          E.supportRecord endTime false 0 ω=(t,Sum.inl highProbability)) ∧
        (∀ c, |decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2)-
          price c (baseline c ω)| ≤ εreport c+LJ c*(referenceRetention c+LR c*Es (slot c))) ∧
        price reportDollar (baseline reportDollar ω)-price reportP (baseline reportP ω)-
          ((εreport reportP+LJ reportP*(referenceRetention reportP+LR reportP*Es (slot reportP)))+(εreport reportDollar+LJ reportDollar*(referenceRetention reportDollar+LR reportDollar*Es (slot reportDollar)))) ≤
            decode reportDollar ω (fun k ↦ (E.supportRecord endTime false k ω).2)-
              decode reportP ω (fun k ↦ (E.supportRecord endTime false k ω).2) ∧
        decode reportP ω (fun k ↦ (E.supportRecord endTime false k ω).2) <
          decode reportDollar ω (fun k ↦ (E.supportRecord endTime false k ω).2) := by
  obtain ⟨good,hm,hp,hg⟩ := report_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    lower upper hlower hwindow hupper hpause word houtput hbefore hqual horder
    slot read price baseline decode εreport referenceRetention LR LJ hLR hLJ href hreadLocal
    hquantize hmap separate hgap
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  have hn := hg ω hω
  have hc := hn.1 ⟨0,hM⟩
  rw [hfirst ω] at hc
  refine ⟨hc,hn.2.1,?_,hn.2.2 reportP reportDollar hseparate⟩
  have ha := (abs_le.mp (hn.2.1 reportP)).2
  have hb := (abs_le.mp (hn.2.1 reportDollar)).1
  linarith

/-- The independently calibrated amount map is equalized against the
complete comparator. Its inverse is proved unique and the actual native
report has the full signed report-plus-retention error, including a loss
avoidance bid's positive payment magnitude and negative cash equivalent. -/
theorem inverse_report_native {K : Type*}
    (slot : K → Fin M) (read : K → PhysicalState N n T Λ → ℝ)
    (price : K → ℝ → ℝ) (baseline : K → Ω → ℝ)
    (decode : K → Ω → (Fin M → Fin N ⊕ Unit) → ℝ)
    (εreport referenceRetention LR LJ : K → ℝ)
    (hLR : ∀ c, 0 ≤ LR c) (hLJ : ∀ c, 0 ≤ LJ c)
    (href : ∀ c, ∀ ω ∈ A (slot c), ∀ t : HorizonTime (H (slot c)),
      |read c ⟨(R (slot c) ω).path t,(R (slot c) ω).physical t⟩-baseline c ω| ≤ referenceRetention c)
    (hreadLocal : ∀ c, ∀ ω ∈ A (slot c), ∀ t : HorizonTime (H (slot c)),
      ∀ x : PhysicalState N n T Λ, ‖x.val-(R (slot c) ω).path t‖ ≤ room (slot c) →
      |read c x-read c ⟨(R (slot c) ω).path t,(R (slot c) ω).physical t⟩| ≤
        LR c*‖x.val-(R (slot c) ω).path t‖)
    (hquantize : ∀ c, ∀ ω ∈ A (slot c), ∀ t : HorizonTime (H (slot c)),
      ∀ x : PhysicalState N n T Λ, ‖x.val-(R (slot c) ω).path t‖ ≤ room (slot c) →
      |decode c ω (fun k ↦ Sum.inl (word ω k))-price c (read c x)| ≤ εreport c)
    (hmap : ∀ c ω y, |y-baseline c ω| ≤ referenceRetention c+LR c*Es (slot c) →
      |price c y-price c (baseline c ω)| ≤ LJ c*|y-baseline c ω|)
    (separate : K → K → Prop)
    (hgap : ∀ a b, separate a b → ∀ ω,
      εreport a+LJ a*(referenceRetention a+LR a*Es (slot a))+
        (εreport b+LJ b*(referenceRetention b+LR b*Es (slot b))) <
          price b (baseline b ω)-price a (baseline a ω))
    (F : K → Ω → ℝ → ℝ) (Q : K → Ω → ℝ) (I : K → Set ℝ)
    (hmono : ∀ c ω, StrictMonoOn (F c ω) (I c))
    (hregion : ∀ c ω, price c (baseline c ω) ∈ I c)
    (hequalize : ∀ c ω, F c ω (price c (baseline c ω))=Q c ω)
    (sign : K → ℝ) (hsign : ∀ c, |sign c|=1)
    (hnonnegative : ∀ c ω w, 0 ≤ decode c ω w) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∀ k : Fin M, ∃ t ∈ Icc ((queryCutValue E k ω : ℝ)+lower k ω)
          ((queryCutValue E k ω : ℝ)+upper k ω),
          E.supportRecord endTime false k ω=(t,Sum.inl (word ω k))) ∧
        ∀ c,
          (∃! x, x ∈ I c ∧ F c ω x=Q c ω) ∧
          (∀ x ∈ I c, F c ω x=Q c ω → x=price c (baseline c ω)) ∧
          0 ≤ decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2) ∧
          |sign c*decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2)-
            sign c*price c (baseline c ω)| ≤
              εreport c+LJ c*(referenceRetention c+LR c*Es (slot c)) := by
  obtain ⟨good,hm,hp,hg⟩ := report_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    lower upper hlower hwindow hupper hpause word houtput hbefore hqual horder
    slot read price baseline decode εreport referenceRetention LR LJ hLR hLJ href hreadLocal
    hquantize hmap separate hgap
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  have hn := hg ω hω
  refine ⟨hn.1,?_⟩
  intro c
  have hu : ∀ x ∈ I c, F c ω x=Q c ω → x=price c (baseline c ω) := by
    intro x hx hq
    exact (hmono c ω).injOn hx (hregion c ω) (hq.trans (hequalize c ω).symm)
  refine ⟨⟨price c (baseline c ω),⟨hregion c ω,hequalize c ω⟩,
    fun x hx ↦ hu x hx.1 hx.2⟩,hu,hnonnegative c ω _,?_⟩
  rw [← mul_sub,abs_mul,hsign c,one_mul]
  exact hn.2.1 c

end
end MindFormal.DescribedChoice
