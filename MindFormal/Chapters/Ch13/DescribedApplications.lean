import MindFormal.Chapters.Ch13.DescribedSequence
import MindFormal.Chapters.Ch13.DescribedReference
import MindFormal.Chapters.Ch13.DescribedProducts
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

/-- PI4.1--2 on a finite family of the two descriptions. The same bonus
and money scale are used throughout each preparation, and every later query
starts at the preceding original act. Both strict score margins and the
raised deadline are checked in the reference, not supplied as native facts. -/
theorem allais_native
    (port : Fin M → Fin 2 ↪ Fin N) (frame : Fin M → Bool)
    (χ bonus : Ω → ℝ) (offset target : Fin M → Ω → ℝ)
    (_hχ : ∀ ω, 0 < χ ω)
    (hports : ∀ k i, E.mind.reads.outputs (port k i)=true)
    (hscore : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k), ∀ i : Fin 2,
      referenceScore E (R k ω) t (port k i)=
        referenceActivity E.mind.activity.ν (target k ω) 0 t+
          offset k ω+allaisValue (χ ω) (bonus ω) (frame k) i)
    (hmargin : ∀ k, ∀ ω ∈ A k,
      2*Err k < if frame k then 9*χ ω else bonus ω-9*χ ω)
    (hdeadline : ∀ k, ∀ ω ∈ A k,
      E.mind.reads.actionBar-offset k ω-allaisValue (χ ω) (bonus ω) (frame k) 0+Err k ≤
        referenceActivity E.mind.activity.ν (target k ω) 0 (H k))
    (hoffmenu : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      ∀ i, i ≠ port k 0 → i ≠ port k 1 → E.mind.reads.outputs i=true →
        referenceScore E (R k ω) t i+Err k < E.mind.reads.actionBar)
    (heligible : ∀ k : Fin M, queryPause E k ≤ (H k : ℝ)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k : Fin M,
        (∀ t : HorizonTime (H k),
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ ≤ Es k ∧
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ < room k) ∧
        ∃ t ∈ Icc (queryCutValue E k ω : ℝ) ((queryCutValue E k ω : ℝ)+H k),
          E.supportRecord endTime false k ω=(t,Sum.inl (port k 0)) := by
  classical
  have hg := native_sequence E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    (fun _ _ ↦ 0) (fun k _ ↦ H k) (fun _ _ ↦ le_rfl) (fun k _ ↦ (H k).coe_nonneg)
    (fun _ _ ↦ le_rfl) (fun k _ ↦ heligible k)
    (fun k _ ↦ {port k 0}) (fun k _ ↦ port k 0) (fun k _ _ ↦ hports k 0)
    (by intro k ω hω t _ ht; exact False.elim ((not_lt_of_ge t.property.1) ht))
    (by
      intro k ω hω
      rw [hscore k ω hω _ 0]
      linarith [hdeadline k ω hω])
    (by
      intro k ω hω t _ i hi ho hqi
      have hi0 : i ≠ port k 0 := by simpa only [mem_singleton_iff] using hi
      by_cases hi1 : i=port k 1
      · subst i
        refine ⟨port k 0,hports k 0,?_⟩
        rw [hscore k ω hω t 1,hscore k ω hω t 0]
        have hmarg := hmargin k ω hω
        cases hf : frame k <;>
          simp only [hf,Bool.false_eq_true,ite_false,ite_true,allaisValue,
            Fin.isValue,one_ne_zero] at hmarg ⊢ <;> linarith
      · exact False.elim ((not_lt_of_ge hqi) (hoffmenu k ω hω t i hi0 hi1 ho)))
  obtain ⟨good,hgm,hprob,hg⟩ := hg
  refine ⟨good,hgm,hprob,?_⟩
  intro ω hω k
  obtain ⟨_,hp,t,ht,w,hw,he⟩ := hg ω hω k
  have hw' : w=port k 0 := hw
  subst w
  exact ⟨hp,t,by simpa only [add_zero] using ht,he⟩


/-- Primitive window tests for an arbitrary finite learned code word give
agreement of every letter of the actual native record with that word.
All preparation, read and coefficient conditions are those of the original
full continuation, not a second report process. -/
theorem policy_native
    (lower upper : Fin M → Ω → ℝ) (hlower : ∀ k ω, 0 ≤ lower k ω)
    (hwindow : ∀ k ω, lower k ω ≤ upper k ω) (hupper : ∀ k ω, upper k ω ≤ H k)
    (hpause : ∀ k : Fin M, ∀ ω, queryPause E k ≤ upper k ω)
    (word : Ω → Fin M → Fin N)
    (houtput : ∀ k, ∀ ω ∈ A k, E.mind.reads.outputs (word ω k)=true)
    (hbefore : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      queryPause E k ≤ (t : ℝ) → (t : ℝ) < lower k ω →
      ∀ i, E.mind.reads.outputs i=true → referenceScore E (R k ω) t i+Err k < E.mind.reads.actionBar)
    (hqual : ∀ k, ∀ ω ∈ A k, E.mind.reads.actionBar ≤ referenceScore E (R k ω)
      ⟨upper k ω,(hlower k ω).trans (hwindow k ω),hupper k ω⟩ (word ω k)-Err k)
    (horder : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k), (t : ℝ) ∈ Icc (lower k ω) (upper k ω) →
      ∀ i, i ≠ word ω k → E.mind.reads.outputs i=true →
      E.mind.reads.actionBar ≤ referenceScore E (R k ω) t i+Err k →
        referenceScore E (R k ω) t i+Err k < referenceScore E (R k ω) t (word ω k)-Err k) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k : Fin M, ω ∈ A k ∧
        (∀ t : HorizonTime (H k),
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ ≤ Es k ∧
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ < room k) ∧
        ∃ t ∈ Icc ((queryCutValue E k ω : ℝ)+lower k ω) ((queryCutValue E k ω : ℝ)+upper k ω),
          E.supportRecord endTime false k ω=(t,Sum.inl (word ω k)) := by
  obtain ⟨good,hgm,hprob,hg⟩ := native_sequence E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    lower upper hlower hwindow hupper hpause (fun k ω ↦ {word ω k}) (fun k ω ↦ word ω k)
    houtput hbefore hqual (by
      intro k ω hω t ht i hi ho hqi
      refine ⟨word ω k,houtput k ω hω,horder k ω hω t ht i ?_ ho hqi⟩
      simpa only [mem_singleton_iff] using hi)
  refine ⟨good,hgm,hprob,?_⟩
  intro ω hω k
  obtain ⟨ha,hp,t,ht,w,hw,he⟩ := hg ω hω k
  have hw' : w=word ω k := hw
  subst w
  exact ⟨ha,hp,t,ht,he⟩

/-- The raised/lowered product test is converted to native choices on every
query of the original finite continuation. Clipping and a release after
the first raised hit retain their separate source conditions. -/
theorem product_native
    (port : Fin M → Fin 2 ↪ Fin N) (target need : Fin M → Ω → Fin 2 → ℝ)
    (hν : 0 < E.mind.activity.ν)
    (hports : ∀ k i, E.mind.reads.outputs (port k i)=true)
    (hscore : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k), ∀ i : Fin 2,
      referenceScore E (R k ω) t (port k i)=
        referenceActivity E.mind.activity.ν (target k ω i) 0 t+
          E.mind.reads.actionBar-need k ω i)
    (hneed : ∀ k, ∀ ω ∈ A k, ∀ i, Err k < need k ω i)
    (hdeadline : ∀ k, ∀ ω ∈ A k, need k ω 0+Err k ≤
      referenceActivity E.mind.activity.ν (target k ω 0) 0 (H k))
    (hproduct : ∀ k, ∀ ω ∈ A k, 0 < target k ω 1 →
      (need k ω 0+Err k)*target k ω 1 < (need k ω 1-Err k)*target k ω 0)
    (hrelease : ∀ k, ∀ ω ∈ A k,
      raisedHit E.mind.activity.ν (target k ω) (need k ω) (Err k) < queryPause E k →
      need k ω 1-Err k ≤ referenceActivity E.mind.activity.ν (target k ω 1) 0 (queryPause E k) →
      referenceActivity E.mind.activity.ν (target k ω 1) 0 (queryPause E k)-need k ω 1+Err k <
        referenceActivity E.mind.activity.ν (target k ω 0) 0 (queryPause E k)-need k ω 0-Err k)
    (hoffmenu : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      ∀ i, i ≠ port k 0 → i ≠ port k 1 → E.mind.reads.outputs i=true →
        referenceScore E (R k ω) t i+Err k < E.mind.reads.actionBar)
    (heligible : ∀ k : Fin M, queryPause E k ≤ (H k : ℝ)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k : Fin M, ω ∈ A k ∧
        (∀ t : HorizonTime (H k),
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ ≤ Es k ∧
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ < room k) ∧
        ∃ t ∈ Icc (queryCutValue E k ω : ℝ) ((queryCutValue E k ω : ℝ)+H k),
          E.supportRecord endTime false k ω=(t,Sum.inl (port k 0)) := by
  classical
  have he (k : Fin M) : 0 ≤ Err k := by
    have h0 := hd0 k
    have hb0 := (hb k).le
    have hr0 := hresidual k
    have hi0 := hinputBill k
    have hl0 := hLO k
    unfold errorSize
    positivity
  have hpa (k : Fin M) : 0 ≤ queryPause E k := by
    unfold queryPause
    split_ifs
    · exact le_rfl
    · exact (E.own.data.toPhysicalNoiseData.pause_pos false).le
  have hc (k : Fin M) (ω : Ω) : ∃ l u : ℝ,
      0 ≤ l ∧ l ≤ u ∧ u ≤ H k ∧ queryPause E k ≤ u ∧
      (ω ∈ A k →
        (∀ t ∈ Icc (0 : ℝ) (H k), queryPause E k ≤ t → t < l → False) ∧
        need k ω 0+Err k ≤ referenceActivity E.mind.activity.ν (target k ω 0) 0 u ∧
        ∀ t ∈ Icc l u, need k ω 1-Err k ≤ referenceActivity E.mind.activity.ν (target k ω 1) 0 t →
          referenceActivity E.mind.activity.ν (target k ω 1) 0 t-need k ω 1+Err k <
            referenceActivity E.mind.activity.ν (target k ω 0) 0 t-need k ω 0-Err k) := by
    by_cases ha : ω ∈ A k
    · obtain ⟨l,u,hl,hw,hu,hp,hb,hq,ho⟩ := product_controls E.mind.activity.ν (H k)
        (queryPause E k) (target k ω) (need k ω) (Err k) hν (he k) (hneed k ω ha)
        (hpa k) (heligible k) (hdeadline k ω ha) (hproduct k ω ha) (hrelease k ω ha)
      exact ⟨l,u,hl,hw,hu,hp,fun _ ↦ ⟨hb,hq,ho⟩⟩
    · exact ⟨0,H k,le_rfl,(H k).coe_nonneg,le_rfl,heligible k,fun ha' ↦ (ha ha').elim⟩
  choose lower upper hl hw hu hp hc using hc
  obtain ⟨good,hgm,hprob,hg⟩ := policy_native E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    lower upper hl hw hu hp (fun _ k ↦ port k 0) (fun k _ _ ↦ hports k 0)
    (by intro k ω ha t hr ht i hi; exact ((hc k ω ha).1 t t.property hr ht).elim)
    (by intro k ω ha; rw [hscore k ω ha _ 0]; linarith [(hc k ω ha).2.1])
    (by
      intro k ω ha t ht i hi0 hi hq
      by_cases hi1 : i=port k 1
      · subst i
        rw [hscore k ω ha t 1] at hq ⊢
        rw [hscore k ω ha t 0]
        have hh := (hc k ω ha).2.2 t ht (by linarith)
        linarith
      · exact ((not_lt_of_ge hq) (hoffmenu k ω ha t i hi0 hi1 hi)).elim)
  refine ⟨good,hgm,hprob,?_⟩
  intro ω hω k
  obtain ⟨ha,hpath,t,ht,hr⟩ := hg ω hω k
  exact ⟨ha,hpath,t,⟨by linarith [ht.1,hl k ω],by linarith [ht.2,hu k ω]⟩,hr⟩

end
end MindFormal.DescribedChoice
