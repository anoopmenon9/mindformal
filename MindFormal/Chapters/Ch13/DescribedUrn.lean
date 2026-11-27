import MindFormal.Chapters.Ch13.DescribedApplications
import MindFormal.Chapters.Ch13.DescribedUrnAlgebra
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
    (port : Fin M → Fin 2 ↪ Fin N)
    (lower upper : Fin M → Ω → ℝ) (hlower : ∀ k ω, 0 ≤ lower k ω)
    (hwindow : ∀ k ω, lower k ω ≤ upper k ω) (hupper : ∀ k ω, upper k ω ≤ H k)
    (hpause : ∀ k : Fin M, ∀ ω, queryPause E k ≤ upper k ω)
    (hports : ∀ k i, E.mind.reads.outputs (port k i)=true)
    (hbefore : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      queryPause E k ≤ (t : ℝ) → (t : ℝ) < lower k ω →
      ∀ i, E.mind.reads.outputs i=true → referenceScore E (R k ω) t i+
        LO k*errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < E.mind.reads.actionBar)
    (hqual : ∀ k, ∀ ω ∈ A k, E.mind.reads.actionBar ≤ referenceScore E (R k ω)
      ⟨upper k ω,(hlower k ω).trans (hwindow k ω),hupper k ω⟩ (port k 0)-
        LO k*errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (hoffmenu : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      ∀ i, i ≠ port k 0 → i ≠ port k 1 → E.mind.reads.outputs i=true →
        referenceScore E (R k ω) t i+
          LO k*errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < E.mind.reads.actionBar)
    (χ : Fin M → Ω → ℝ)
    (routeError : Fin M → Ω → Fin 2 → ℝ)
    (lead scale : ∀ k, Ω → HorizonTime (H k) → ℝ)
include port lower upper hlower hwindow hupper hpause hports hbefore hqual hoffmenu χ routeError lead scale
/-- A finite urn family on the complete pool. The local route residual,
unequal starts, qualified release, all off-menu outputs, native pulses and
returned inputs are retained. Only verified reference conditions are data. -/
theorem urn_native (delta : Fin M → Ω → ℝ)
    (hroute : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      referenceScore E (R k ω) t (port k 0)-referenceScore E (R k ω) t (port k 1)=
        lead k ω t+scale k ω t*(χ k ω*delta k ω+routeError k ω 0-routeError k ω 1)/(E.mind.activity.σ+∑ c,assembledInputs E.mind.drift ((R k ω).input t) ((R k ω).mode t) ((R k ω).path t) c))
    (hmargin : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      (t : ℝ) ∈ Icc (lower k ω) (upper k ω) →
      E.mind.reads.actionBar ≤ referenceScore E (R k ω) t (port k 1)+Err k →
      2*Err k < lead k ω t+scale k ω t*(χ k ω*delta k ω+routeError k ω 0-routeError k ω 1)/(E.mind.activity.σ+∑ c,assembledInputs E.mind.drift ((R k ω).input t) ((R k ω).mode t) ((R k ω).path t) c)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k : Fin M,
        ω ∈ A k ∧
        (∀ t : HorizonTime (H k),
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ ≤ Es k ∧
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ < room k) ∧
        ∃ t ∈ Icc ((queryCutValue E k ω : ℝ)+lower k ω) ((queryCutValue E k ω : ℝ)+upper k ω),
          E.supportRecord endTime false k ω=(t,Sum.inl (port k 0)) := by
  apply policy_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    lower upper hlower hwindow hupper hpause (fun _ k ↦ port k 0)
    (fun k _ _ ↦ hports k 0) hbefore hqual
  intro k ω hω t ht i hi hout hq
  by_cases he : i=port k 1
  · subst i
    have hr := hroute k ω hω t
    have hm := hmargin k ω hω t ht hq
    linarith
  · exact False.elim ((not_lt_of_ge hq) (hoffmenu k ω hω t i hi he hout))

/-- The route's signed complete comparison and both finite native answers,
with all source-dependent margins and the same original continuation. -/
theorem fragmentation_native
    (x g W unitScale : Fin M → Ω → ℝ) (parts : Fin M → ℕ)
    (hparts : ∀ k, 1 < parts k) (hg : ∀ k ω, 0 < g k ω)
    (hW : ∀ k ω, 0 < W k ω) (hunit : ∀ k ω, 0 < unitScale k ω)
    (hactive : ∀ k, ∀ ω ∈ A k, g k ω < x k ω)
    (hroute : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      referenceScore E (R k ω) t (port k 0)-referenceScore E (R k ω) t (port k 1)=
        lead k ω t+scale k ω t*(χ k ω*(splitCharge (x k ω) (g k ω) (W k ω) (unitScale k ω) (parts k))+routeError k ω 0-routeError k ω 1)/(E.mind.activity.σ+∑ c,assembledInputs E.mind.drift ((R k ω).input t) ((R k ω).mode t) ((R k ω).path t) c))
    (hmargin : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      (t : ℝ) ∈ Icc (lower k ω) (upper k ω) →
      E.mind.reads.actionBar ≤ referenceScore E (R k ω) t (port k 1)+Err k →
      2*Err k < lead k ω t+scale k ω t*(χ k ω*(splitCharge (x k ω) (g k ω) (W k ω) (unitScale k ω) (parts k))+routeError k ω 0-routeError k ω 1)/(E.mind.activity.σ+∑ c,assembledInputs E.mind.drift ((R k ω).input t) ((R k ω).mode t) ((R k ω).path t) c)) :
    (∀ k, ∀ ω ∈ A k, 0 < splitCharge (x k ω) (g k ω) (W k ω) (unitScale k ω) (parts k)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k : Fin M,
        ω ∈ A k ∧
        (∀ t : HorizonTime (H k),
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ ≤ Es k ∧
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ < room k) ∧
        ∃ t ∈ Icc ((queryCutValue E k ω : ℝ)+lower k ω) ((queryCutValue E k ω : ℝ)+upper k ω),
          E.supportRecord endTime false k ω=(t,Sum.inl (port k 0)) := by
  constructor
  · intro k ω hω
    exact ((fragmentation (x k ω) (g k ω) (W k ω) (unitScale k ω) (parts k)
      (Nat.le_of_lt (hparts k)) (hg k ω) (hW k ω) (hunit k ω)).2.2.1).mpr ⟨hparts k,hactive k ω hω⟩
  · exact urn_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
      d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
      m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
      port lower upper hlower hwindow hupper hpause hports hbefore hqual hoffmenu
      χ routeError lead scale
      (fun k ω ↦ splitCharge (x k ω) (g k ω) (W k ω) (unitScale k ω) (parts k)) hroute hmargin

/-- PI5b.6 and its unsymmetrized finite-pair version: the entry's
composition-weight interval (with its positive denominator cleared) derives
the negative comparison. Both complementary queries keep their own residual,
fragmentation, unequal weights and native continuation margins. -/
theorem shortfall_native
    {K : Type*} [Fintype K]
    (weight rho gain loss : Fin M → Ω → K → ℝ)
    (complement : Fin M → Bool) (fragment : Fin M → Ω → ℝ)
    (_hw : ∀ k ω j, 0 ≤ weight k ω j) (_hweight : ∀ k ω, ∑ j,weight k ω j=1)
    (_hrho : ∀ k ω j, rho k ω j ∈ Icc (0 : ℝ) 1)
    (_hgain : ∀ k ω j, 0 < gain k ω j) (_hloss : ∀ k ω j, 0 < loss k ω j)
    (_hfragment : ∀ k ω, 0 ≤ fragment k ω)
    (hinterval : ∀ k, ∀ ω ∈ A k,
      if complement k then
        (∑ j,weight k ω j*gain k ω j)-fragment k ω <
          ∑ j,weight k ω j*rho k ω j*(gain k ω j+loss k ω j)
      else (∑ j,weight k ω j*rho k ω j*(gain k ω j+loss k ω j)) <
        (∑ j,weight k ω j*loss k ω j)+fragment k ω)
    (hroute : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      referenceScore E (R k ω) t (port k 0)-referenceScore E (R k ω) t (port k 1)=
        lead k ω t+scale k ω t*(χ k ω*(fragment k ω-∑ j,weight k ω j*(if complement k then (1-rho k ω j)*gain k ω j-rho k ω j*loss k ω j else rho k ω j*gain k ω j-(1-rho k ω j)*loss k ω j))+routeError k ω 0-routeError k ω 1)/(E.mind.activity.σ+∑ c,assembledInputs E.mind.drift ((R k ω).input t) ((R k ω).mode t) ((R k ω).path t) c))
    (hmargin : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      (t : ℝ) ∈ Icc (lower k ω) (upper k ω) →
      E.mind.reads.actionBar ≤ referenceScore E (R k ω) t (port k 1)+Err k →
      2*Err k < lead k ω t+scale k ω t*(χ k ω*(fragment k ω-∑ j,weight k ω j*(if complement k then (1-rho k ω j)*gain k ω j-rho k ω j*loss k ω j else rho k ω j*gain k ω j-(1-rho k ω j)*loss k ω j))+routeError k ω 0-routeError k ω 1)/(E.mind.activity.σ+∑ c,assembledInputs E.mind.drift ((R k ω).input t) ((R k ω).mode t) ((R k ω).path t) c)) :
    (∀ k, ∀ ω ∈ A k, 0 < fragment k ω-∑ j,weight k ω j*(if complement k then (1-rho k ω j)*gain k ω j-rho k ω j*loss k ω j else rho k ω j*gain k ω j-(1-rho k ω j)*loss k ω j)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k : Fin M,
        ω ∈ A k ∧
        (∀ t : HorizonTime (H k),
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ ≤ Es k ∧
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ < room k) ∧
        ∃ t ∈ Icc ((queryCutValue E k ω : ℝ)+lower k ω) ((queryCutValue E k ω : ℝ)+upper k ω),
          E.supportRecord endTime false k ω=(t,Sum.inl (port k 0)) := by
  constructor
  · intro k ω hω
    have hh := hinterval k ω hω
    have he :
        (∑ j,weight k ω j*(if complement k then
          (1-rho k ω j)*gain k ω j-rho k ω j*loss k ω j
          else rho k ω j*gain k ω j-(1-rho k ω j)*loss k ω j))=
        if complement k then (∑ j,weight k ω j*gain k ω j)-
          ∑ j,weight k ω j*rho k ω j*(gain k ω j+loss k ω j)
        else (∑ j,weight k ω j*rho k ω j*(gain k ω j+loss k ω j))-
          ∑ j,weight k ω j*loss k ω j := by
      cases hc : complement k <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      all_goals
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
    rw [he]
    cases hc : complement k <;> simp only [hc,Bool.false_eq_true,ite_false,ite_true] at hh ⊢ <;> linarith
  · exact urn_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
      d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
      m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
      port lower upper hlower hwindow hupper hpause hports hbefore hqual hoffmenu
      χ routeError lead scale
      (fun k ω ↦ fragment k ω-∑ j,weight k ω j*(if complement k then (1-rho k ω j)*gain k ω j-rho k ω j*loss k ω j else rho k ω j*gain k ω j-(1-rho k ω j)*loss k ω j)) hroute hmargin

/-- The route's signed complete comparison and both finite native answers,
with all source-dependent margins and the same original continuation. -/
theorem owned_native
    {K : Type*} [Fintype K]
    (loss : ℝ → ℝ) (weight deduction : Fin M → Ω → K → ℝ)
    (mean fragment comparative : Fin M → Ω → ℝ)
    (_hw : ∀ k ω j, 0 ≤ weight k ω j) (_hweight : ∀ k ω, ∑ j,weight k ω j=1)
    (_hdeduction : ∀ k ω j, 0 ≤ deduction k ω j)
    (_hmean : ∀ k ω, ∑ j,weight k ω j*deduction k ω j=mean k ω)
    (hcost : ∀ k, ∀ ω ∈ A k,
      fragment k ω+comparative k ω < loss (mean k ω)-∑ j,weight k ω j*loss (deduction k ω j))
    (hroute : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      referenceScore E (R k ω) t (port k 0)-referenceScore E (R k ω) t (port k 1)=
        lead k ω t+scale k ω t*(χ k ω*(loss (mean k ω)-∑ j,weight k ω j*loss (deduction k ω j)-fragment k ω-comparative k ω)+routeError k ω 0-routeError k ω 1)/(E.mind.activity.σ+∑ c,assembledInputs E.mind.drift ((R k ω).input t) ((R k ω).mode t) ((R k ω).path t) c))
    (hmargin : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      (t : ℝ) ∈ Icc (lower k ω) (upper k ω) →
      E.mind.reads.actionBar ≤ referenceScore E (R k ω) t (port k 1)+Err k →
      2*Err k < lead k ω t+scale k ω t*(χ k ω*(loss (mean k ω)-∑ j,weight k ω j*loss (deduction k ω j)-fragment k ω-comparative k ω)+routeError k ω 0-routeError k ω 1)/(E.mind.activity.σ+∑ c,assembledInputs E.mind.drift ((R k ω).input t) ((R k ω).mode t) ((R k ω).path t) c)) :
    (∀ k, ∀ ω ∈ A k, 0 < loss (mean k ω)-∑ j,weight k ω j*loss (deduction k ω j)-fragment k ω-comparative k ω) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k : Fin M,
        ω ∈ A k ∧
        (∀ t : HorizonTime (H k),
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ ≤ Es k ∧
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ < room k) ∧
        ∃ t ∈ Icc ((queryCutValue E k ω : ℝ)+lower k ω) ((queryCutValue E k ω : ℝ)+upper k ω),
          E.supportRecord endTime false k ω=(t,Sum.inl (port k 0)) := by
  constructor
  · intro k ω hω
    linarith [hcost k ω hω]
  · exact urn_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
      d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
      m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
      port lower upper hlower hwindow hupper hpause hports hbefore hqual hoffmenu
      χ routeError lead scale
      (fun k ω ↦ loss (mean k ω)-∑ j,weight k ω j*loss (deduction k ω j)-fragment k ω-comparative k ω) hroute hmargin

end
end MindFormal.DescribedChoice
