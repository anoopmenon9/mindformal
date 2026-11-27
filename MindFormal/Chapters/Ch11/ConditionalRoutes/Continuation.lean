import MindFormal.Chapters.Ch11.ConditionalRoutes.Acquisition
import MindFormal.Chapters.Ch11.ConditionalRoutes.Activity

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! The same full run continues through the ready blank and the query.
All provisional relation faces close by the parent's continuity induction. -/
namespace MindFormal.ConditionalRoutes.Acquired
noncomputable section
open Set MeasureTheory PageFamily Page
open scoped NNReal

def QueryAt (negative : Bool) (z : MindState Content 2 Unit Unit) : Prop :=
  (∀ i j, |mindRelation z i j| < queryCap) ∧
  (∀ i j, -readError ≤ mindRelation z i j) ∧
  learned-readError ≤ mindRelation z endorse (premise negative) ∧
  (∀ j ∈ queryMask (!negative), |mindRelation z endorse j| ≤ readError) ∧
  (∀ j, |mindRelation z decline j| ≤ readError)

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B)
  (negative task : Bool) (ω : Ω)

local notation "E" => experimentWorld parameters B hB horizon (world B negative task)
local notation "G" => StateExperiment.supportHistory (experimentWorld parameters B hB horizon (world B negative task)) ω

theorem query_continuation
    (hi : ∀ t ∈ Icc (0 : ℝ) horizon, (G).input t = strictPastInput (world B negative task).world t
      ((((G).toFinite horizon).coupledHistory false).val) ω)
    (hxnoise : ∀ s ∈ Icc (0 : ℝ) horizon, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseLevel)
    (hwnoise : ∀ s ∈ Icc (0 : ℝ) horizon, ∀ i j,
      |(G).driver s.toNNReal (.inl (i,j))| ≤ noiseLevel)
    (hprefix : ∀ t ∈ Icc (0 : ℝ) ready, ∀ i j,
      |mindRelation ((G).state t) i j| < relationCap)
    (hacq : AcquiredAt negative ((G).state ready)) :
    (∀ t ∈ Icc (ready : ℝ) deadline, QueryAt negative ((G).state t)) ∧
    (∀ i, mindActivity ((G).state ready) i ≤ 1/100000000000000) ∧
    (∀ t ∈ Icc (ready : ℝ) deadline, ∀ i, i ∉ queryMask task →
      mindActivity ((G).state t) i ≤ 1/1000000) := by
  have hDH : (deadline : ℝ) ≤ horizon := by norm_num [deadline,ready,queryLength,horizon]
  have hRT : (ready : ℝ) ≤ deadline := by norm_num [deadline,queryLength]
  have hRH : (ready : ℝ) ≤ horizon := hRT.trans hDH
  have hDH' {s : ℝ} (hs : s ∈ Icc (0 : ℝ) deadline) : s ∈ Icc (0 : ℝ) horizon :=
    ⟨hs.1,hs.2.trans hDH⟩
  have hx := role_activity_trace_caps parameters B hB horizon (world B negative task) ω
    (by norm_num [noiseLevel] : 0 ≤ noiseLevel) acquisition_numbers.2.2.1.le
    (fun s hs ↦ hxnoise s (hDH' hs))
  have hn {a s : ℝ} (ha : a ∈ Icc (0 : ℝ) horizon) (hs : s ∈ Icc (0 : ℝ) horizon) i :
      |(G).driver s.toNNReal (.inr (.inl i))-(G).driver a.toNNReal (.inr (.inl i))| ≤ 2*noiseLevel :=
    (abs_sub _ _).trans ((add_le_add (hxnoise s hs i) (hxnoise a ha i)).trans_eq (by ring))
  have hinput {s : ℝ} (hs : s ∈ Ioc (ready : ℝ) deadline) : (G).input s = queryVector task := by
    rw [hi s ⟨ready.coe_nonneg.trans hs.1.le,hs.2.trans hDH⟩]
    exact world_query B negative task hs _ ω
  have hcap := role_query_cap parameters B hB horizon (world B negative task) ω ready queryLength rfl
    (X := 1) (Kw := relationCap) (Q := queryCap) (bx := noiseLevel) (bw := 2*noiseLevel)
    (by norm_num [queryCap]) (by norm_num [noiseLevel]) (by norm_num [noiseLevel])
    acquisition_numbers.2.2.1.le
    (fun s hs ↦ hxnoise s (hDH' hs)) (by
      intro s hs i j
      have hs0 : 0 ≤ s := ready.coe_nonneg.trans hs.1
      have hh := (abs_sub _ _).trans (add_le_add
        (hwnoise s ⟨hs0,hs.2.trans hDH⟩ i j)
        (hwnoise ready ⟨ready.coe_nonneg,hRH⟩ i j))
      simpa only [Real.toNNReal_coe,two_mul] using hh)
    (by
      intro s hs i
      rw [hinput hs]
      unfold queryVector
      split_ifs <;> norm_num [parameters,PageRole.parameters]) hacq.2.2.2.2 acquisition_numbers.2.2.2.1
  have hrows : ∀ t ∈ Icc (ready : ℝ) deadline, QueryAt negative ((G).state t) := by
    intro t ht
    have hJ : roleQueryChange parameters 1 queryCap (t-ready) (2*noiseLevel) ≤
        roleQueryChange parameters 1 queryCap queryLength (2*noiseLevel) := by
      unfold roleQueryChange
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_left _ (roleQueryRate_nonneg parameters (by norm_num) (by norm_num [queryCap]))
      have hh := ht.2
      simp only [deadline,NNReal.coe_add] at hh
      linarith
    have hchange i j := (hcap t ht i j).2.trans hJ
    have hbill := acquisition_numbers.2.2.2.2
    refine ⟨fun i j ↦ (hcap t ht i j).1,?_,?_,?_,?_⟩
    · intro i j
      linarith [(abs_le.mp (hchange i j)).1,hacq.2.1 i j]
    · linarith [(abs_le.mp (hchange endorse (premise negative))).1,hacq.1]
    · intro j hj
      have hh := abs_sub_le (mindRelation ((G).state t) endorse j)
        (mindRelation ((G).state ready) endorse j) 0
      simp only [sub_zero] at hh
      exact (hh.trans (add_le_add (hchange endorse j) (hacq.2.2.1 j hj))).trans (by linarith)
    · intro j
      have hh := abs_sub_le (mindRelation ((G).state t) decline j)
        (mindRelation ((G).state ready) decline j) 0
      simp only [sub_zero] at hh
      exact (hh.trans (add_le_add (hchange decline j) (hacq.2.2.2.1 j))).trans (by linarith)
  have hblank := role_blank_bound parameters B hB horizon (world B negative task) ω
    (a := (blank : ℝ)) (t := (ready : ℝ)) (X := 1) (K := relationCap)
    (bx := noiseLevel) (b := 2*noiseLevel)
    (by norm_num [blank]) (by norm_num [blank,ready]) (by norm_num [relationCap])
    (by norm_num [noiseLevel]) (by norm_num [noiseLevel]) acquisition_numbers.2.2.1.le
    (by norm_num [relationCap,parameters,PageRole.parameters])
    (fun s hs ↦ hxnoise s ⟨hs.1,hs.2.trans hRH⟩)
    (fun s hs i ↦ hn ⟨blank.coe_nonneg,by norm_num [blank,horizon]⟩ ⟨blank.coe_nonneg.trans hs.1,hs.2.trans hRH⟩ i)
    (fun s hs i j ↦ (hprefix s ⟨blank.coe_nonneg.trans hs.1.le,hs.2⟩ i j).le)
    (by
      intro s hs i
      rw [hi s ⟨blank.coe_nonneg.trans hs.1.le,hs.2.trans hRH⟩]
      exact world_blank B negative task hs _ ω i)
  have hstart i : mindActivity ((G).state ready) i ≤ 1/100000000000000 :=
    (hblank i).trans blank_number
  refine ⟨hrows,hstart,?_⟩
  intro t ht i hiabs
  have hupper := activity_upper B hB negative task ω i ready.coe_nonneg ht.1
    (show 0 ≤ roleLeftTarget parameters 1 queryCap by
      norm_num [roleLeftTarget,parameters,PageRole.parameters,queryCap])
    (by norm_num [noiseLevel] : 0 ≤ 2*noiseLevel) (hstart i)
    (by
      intro s hs
      have hsD : s ∈ Icc (0 : ℝ) deadline := ⟨ready.coe_nonneg.trans hs.1.le,hs.2.trans ht.2⟩
      change normalizedTarget parameters.activity.σ parameters.activity.g
        (assembledInputs (canonicalPresenceData (mind parameters).drift) ((G).input s) ((G).pulse s) ((G).state s)) i ≤ _
      rw [hinput ⟨hs.1,hs.2.trans ht.2⟩]
      exact absent_target ((G).state s) ((G).pulse s) ((G).realPath s).property
        (fun j ↦ (hx s hsD j).1.2) (fun j ↦ (hx s hsD j).2.2)
        (fun k j ↦ ((hrows s ⟨hs.1.le,hs.2.trans ht.2⟩).1 k j).le) ((G).pulse_mem s) task i hiabs)
    (fun s hs ↦ hn ⟨ready.coe_nonneg,hRH⟩ ⟨ready.coe_nonneg.trans hs.1,hs.2.trans (ht.2.trans hDH)⟩ i)
  exact hupper.trans (by norm_num [roleLeftTarget,parameters,PageRole.parameters,queryCap,noiseLevel])

end
end MindFormal.ConditionalRoutes.Acquired
