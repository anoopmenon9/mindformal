import MindFormal.Example.A617Judgment.LinkRead
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.LinkStrength
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {z strong : Bool} {r : Native z strong hB} (L : r.Regulator)
  {ω : Ω} (R : SharpRealization (complete L) () ω)

theorem cue_lower (hinit : R.path.state 0 = start z strong)
    (hn : ∀ c (t : ℝ≥0), t ≤ 1 / 2 → |R.path.driver t c| ≤ 1 / 1000000000)
    {t : ℝ} (ht : t ∈ Icc 0 (1 / 2 : ℝ)) :
    299 / 1000 ≤ mindActivity (R.path.state t) 2 := by
  have hb := sharp_activity_bounds R.path 2 ht.1
    (fun s hs ↦ hn _ _ (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2)))
    (a:=0) (b:=1) (fun s _ ↦ ⟨(R.path.target_bounds 2 s).1,by
      have hh := (R.path.target_bounds 2 s).2
      rw [R.data] at hh
      norm_num [complete,PreparedNative.complete,
        PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
        mind,EquationInstance.drift,RationalMind.toInstance,data,ReadWitness.data] at hh
      linarith⟩)
  have hν : R.path.data.activity.ν = 1 := by
    rw [R.data]
    norm_num [complete,PreparedNative.complete,
      PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
      mind,EquationInstance.drift,RationalMind.toInstance,data,ReadWitness.data]
  rw [hν,hinit] at hb
  norm_num [RedundantPrice.held,mindActivity,start] at hb
  have he := Real.add_one_le_exp (-t)
  change 299 / 1000 ≤ R.path.state t (.inr (.inl 2))
  nlinarith [ht.2]

theorem bank_ranges (h : (comparison L).Certified ω)
    (hc : ∀ t ∈ Icc 0 (1 / 2 : ℝ),
      (∀ i j, |mindRelation ((complete L).observed.path () t.toNNReal ω) i j -
        mindRelation ((complete L).observed.path () 0 ω) i j| ≤
        (1 / 1000000) * t + 1 / 1000000000) ∧
      (∀ i b a, |mindValue ((complete L).observed.path () t.toNNReal ω) i b a -
        mindValue ((complete L).observed.path () 0 ω) i b a| ≤
        (1 / 1000000) * t + 1 / 1000000000))
    {t : ℝ} (ht : t ∈ Icc 0 (1 / 2 : ℝ)) :
    (∀ i j, |mindRelation (R.path.state t) i j - (links z strong i j : ℝ)| ≤
      1 / 1000000) ∧
    (∀ i b, |mindValue (R.path.state t) i b ()| ≤ 1 / 1000000) := by
  have hs : (complete L).observed.path () 0 ω = start z strong := h.stream
  constructor
  · intro i j
    have hh := (hc t ht).1 i j
    rw [hs,← R.state t] at hh
    change |mindRelation (R.path.state t) i j - (links z strong i j : ℝ)| ≤ _ at hh
    exact hh.trans (by nlinarith [ht.2])
  · intro i b
    have hh := (hc t ht).2 i b ()
    rw [hs,← R.state t] at hh
    change |mindValue (R.path.state t) i b () - 0| ≤ _ at hh
    simpa only [sub_zero] using hh.trans (by nlinarith [ht.2])

theorem activity_margins (hinit : R.path.state 0 = start z strong)
    (hn : ∀ c (t : ℝ≥0), t ≤ 1 / 2 → |R.path.driver t c| ≤ 1 / 1000000000)
    (htarget : ∀ t ∈ Icc 0 (1 / 2 : ℝ),
      (low strong : ℝ) ≤ R.path.target (winner z strong) t ∧
      R.path.target (loser z strong) t ≤ (high strong : ℝ)) :
    1 / 200 < mindActivity (R.path.state (1 / 2)) (winner z strong) -
      mindActivity (R.path.state (1 / 2)) (loser z strong) ∧
    1 / 200 < mindActivity (R.path.state (1 / 2)) (winner z strong) := by
  have hν : R.path.data.activity.ν = 1 := by
    rw [R.data]
    norm_num [complete,PreparedNative.complete,
      PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
      mind,EquationInstance.drift,RationalMind.toInstance,data,ReadWitness.data]
  have hw := sharp_activity_bounds R.path (winner z strong) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun s hs ↦ hn _ _ (Real.toNNReal_le_iff_le_coe.mpr hs.2))
    (a:=(low strong : ℝ)) (b:=1) (fun s hs ↦ ⟨(htarget s hs).1,by
      have hh := (R.path.target_bounds (winner z strong) s).2
      rw [R.data] at hh
      norm_num [complete,PreparedNative.complete,
        PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
        mind,EquationInstance.drift,RationalMind.toInstance,data,ReadWitness.data] at hh
      linarith⟩)
  have hl := sharp_activity_bounds R.path (loser z strong)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun s hs ↦ hn _ _ (Real.toNNReal_le_iff_le_coe.mpr hs.2))
    (a:=0) (b:=(high strong : ℝ)) (fun s hs ↦
      ⟨(R.path.target_bounds (loser z strong) s).1,(htarget s hs).2⟩)
  rw [hν,hinit] at hw hl
  have he : Real.exp (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.exp_neg, ← one_div]
    have hh : (4 / 3 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    convert one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4 / 3) hh using 1
    norm_num
  have hz₀ : mindActivity (start z strong) (winner z strong) = 0 := by
    cases z <;> cases strong <;> norm_num [mindActivity,start,winner,old,fresh]
  have hz₁ : mindActivity (start z strong) (loser z strong) = 0 := by
    cases z <;> cases strong <;> norm_num [mindActivity,start,loser,old,fresh]
  rw [hz₀] at hw
  rw [hz₁] at hl
  cases strong <;> norm_num [RedundantPrice.held,low,high] at hw hl ⊢ <;>
    constructor <;> nlinarith [hw.1,hl.2]

theorem score_eq (h : (comparison L).Certified ω) (i : Fin 4) :
    (actual L).nativeScore (1 / 2) ω () false (1 / 2) i =
      mindActivity ((actual L).path () (1 / 2) ω) i +
      mindValue ((actual L).path () (1 / 2) ω) i 0 () := by
  unfold ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ (by norm_num)]
  have hn := ((h.box (1 / 2) (by norm_num)).1 i).1
  norm_num [actual,PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
    mind,RationalMind.toInstance,data,ReadWitness.data,PhysicalNativeReads.scores,
    physicalReadState,linearRead_apply,RationalMind.readMap,mindActivity,mindValue,
    physicalRetract,retractPath,processPath,Real.toNNReal_div]
  exact hn

theorem native_answer (h : (comparison L).Certified ω)
    (hm : 1 / 200 < mindActivity ((actual L).path () (1 / 2) ω) (winner z strong) -
      mindActivity ((actual L).path () (1 / 2) ω) (loser z strong) ∧
      1 / 200 < mindActivity ((actual L).path () (1 / 2) ω) (winner z strong))
    (hv : ∀ i b, |mindValue ((actual L).path () (1 / 2) ω) i b ()| ≤ 1 / 1000000) :
    ((actual L).records (1 / 2) ω () false).val.val 0 =
      ((1 / 2 : ℝ),Sum.inl (winner z strong)) := by
  have hr : (actual L).nativeRelease (1 / 2) ω () false 0 = 1 / 2 := by
    rw [ObservedContinuation.nativeRelease,
      ((actual L).nativeSchedule (1 / 2) ω () false).initial_release]
    norm_num [actual,PrimitiveGroup.NativeContinuation.Regulator.observed,primitive]
  have hscore : 0 < (actual L).nativeScore (1 / 2) ω () false (1 / 2) (winner z strong) := by
    rw [score_eq L h]
    linarith [(abs_le.mp (hv (winner z strong) 0)).1]
  have hguard (i : Fin 4) : (actual L).nativeGuard (1 / 2) ω () false (1 / 2) i =
      if i=0 ∨ i=1 then (actual L).nativeScore (1 / 2) ω () false (1 / 2) i else -1 := by
    unfold ObservedContinuation.nativeGuard ObservedContinuation.nativeScore
    rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ (by norm_num)]
    fin_cases i <;>
      norm_num [actual,PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
        mind,RationalMind.toInstance,data,ReadWitness.data,PhysicalNativeReads.guards,
        PhysicalNativeReads.scores]
  have hw01 : winner z strong = 0 ∨ winner z strong = 1 := by
    cases z <;> cases strong <;> decide
  have hg : 0 ≤ (actual L).nativeGuard (1 / 2) ω () false (1 / 2) (winner z strong) := by
    rw [hguard,ite_eq_left hw01]
    exact hscore.le
  have hd (j : Fin 4) (hj : 0 ≤ (actual L).nativeGuard (1 / 2) ω () false (1 / 2) j)
      (hne : j ≠ winner z strong) :
      (actual L).nativeScore (1 / 2) ω () false (1 / 2) j <
        (actual L).nativeScore (1 / 2) ω () false (1 / 2) (winner z strong) := by
    have hj01 : j=0 ∨ j=1 := by
      by_contra hn
      rw [hguard,ite_eq_right hn] at hj
      linarith
    have heq : j = loser z strong := by
      cases z <;> cases strong <;> simp_all [winner,loser,old,fresh]
    subst j
    rw [score_eq L h,score_eq L h]
    linarith [(abs_le.mp (hv (winner z strong) 0)).1,
      (abs_le.mp (hv (loser z strong) 0)).2]
  have he : ((actual L).nativeSearch (1 / 2) ω () false 0).event =
      some ((1 / 2 : ℝ),winner z strong) := by
    rw [← hr]
    apply (native_release_iff _ (by rw [hr]; norm_num) (winner z strong)).mpr
    refine ⟨?_,?_,?_⟩
    · rw [hr]; exact hg
    · intro j hj
      rw [hr] at hj ⊢
      by_cases heq : j = winner z strong
      · rw [heq]
      · exact (hd j hj heq).le
    · intro j hj hs
      rw [hr] at hj hs
      by_cases heq : j = winner z strong
      · rw [heq]
      · exact False.elim ((ne_of_lt (hd j hj heq)) hs)
  rw [(actual L).native_record_slot,he]

end
end MindFormal.A617Judgment.LinkStrength
