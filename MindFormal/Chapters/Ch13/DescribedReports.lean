import MindFormal.Chapters.Ch13.DescribedApplications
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

/-- The independently learned numerical response is decoded from the actual
native word. Quantization is checked on hypothetical physical states; the
word, contemporary read accuracy, retention and resulting price gap are
derived on the full original continuation. -/
theorem report_native {K : Type*}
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
          price b (baseline b ω)-price a (baseline a ω)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∀ k : Fin M, ∃ t ∈ Icc ((queryCutValue E k ω : ℝ)+lower k ω)
          ((queryCutValue E k ω : ℝ)+upper k ω),
          E.supportRecord endTime false k ω=(t,Sum.inl (word ω k))) ∧
        (∀ c, |decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2)-
          price c (baseline c ω)| ≤
          εreport c+LJ c*(referenceRetention c+LR c*Es (slot c))) ∧
        (∀ a b, separate a b →
          decode a ω (fun k ↦ (E.supportRecord endTime false k ω).2) <
            decode b ω (fun k ↦ (E.supportRecord endTime false k ω).2)) := by
  obtain ⟨good,hgm,hprob,hg⟩ := policy_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    lower upper hlower hwindow hupper hpause word houtput hbefore hqual horder
  refine ⟨good,hgm,hprob,?_⟩
  intro ω hω
  have hn := hg ω hω
  have hword : (fun k : Fin M ↦ (E.supportRecord endTime false k ω).2)=
      (fun k ↦ Sum.inl (word ω k)) := by
    funext k
    obtain ⟨t,_,he⟩ := (hn k).2.2
    exact congrArg Prod.snd he
  have hprice (c : K) : |decode c ω (fun k ↦ (E.supportRecord endTime false k ω).2)-
      price c (baseline c ω)| ≤ εreport c+LJ c*(referenceRetention c+LR c*Es (slot c)) := by
    obtain ⟨t,ht,he⟩ := (hn (slot c)).2.2
    have ht0 : (queryCutValue E (slot c) ω : ℝ) ≤ t := by linarith [ht.1,hlower (slot c) ω]
    have htH : t ≤ (queryCutValue E (slot c) ω : ℝ)+H (slot c) := by linarith [ht.2,hupper (slot c) ω]
    let u : HorizonTime (H (slot c)) := ⟨t-queryCutValue E (slot c) ω,by constructor <;> linarith⟩
    have htime : (queryCutValue E (slot c) ω : ℝ)+(u : ℝ)=t := by dsimp [u]; ring
    have hp := (hn (slot c)).2.1 u
    rw [htime] at hp
    let x := (E.supportHistory ω).realPath t
    have hr := hreadLocal c ω (hn (slot c)).1 u x hp.2.le
    have hb := href c ω (hn (slot c)).1 u
    have hretain : |read c x-baseline c ω| ≤ referenceRetention c+LR c*Es (slot c) := by
      have hn := abs_sub_le (read c x)
        (read c ⟨(R (slot c) ω).path u,(R (slot c) ω).physical u⟩) (baseline c ω)
      have hl := mul_le_mul_of_nonneg_left hp.1 (hLR c)
      change LR c*‖x.val-(R (slot c) ω).path u‖ ≤ _ at hl
      linarith
    have hq := hquantize c ω (hn (slot c)).1 u x hp.2.le
    rw [← hword] at hq
    have hm := hmap c ω (read c x) hretain
    have hl := mul_le_mul_of_nonneg_left hretain (hLJ c)
    exact (abs_sub_le _ (price c (read c x)) _).trans (add_le_add hq (hm.trans hl))
  refine ⟨fun k ↦ (hn k).2.2,hprice,?_⟩
  intro a b hab
  have ha := (abs_le.mp (hprice a)).2
  have hb := (abs_le.mp (hprice b)).1
  linarith [hgap a b hab ω]

end
end MindFormal.DescribedChoice
