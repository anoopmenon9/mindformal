import MindFormal.Example.A640SharedReports.PairFamily

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω:Type*} [mΩ:MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {ℱ:Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {floors:Fin 2→Bool} {P Q:Bool} {epsilon noise:ℝ} {he:0<epsilon} {hn:0<noise}
  {B:(Fin 2×Sources)→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {r:PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) floors P Q he hn) hB}

theorem training_highA (L:r.Regulator) (a:Fin 2) (ω:Ω):
    59/1000<refX (reference L false a ω) 1 0:=by
  let R:=reference L false a ω
  have hH:(1:ℝ) ≤ deadline:=by change (1:ℝ) ≤ 100028/100000;norm_num
  have bank:=acquisition_training R rfl hH (fun s hs ↦ training_input L false a ω hs)
  have hb:=(stopped_training_bounds R rfl hH (fun s hs ↦ training_input L false a ω hs)
    (t:=1) ⟨by norm_num,le_rfl⟩ (fun s hs i j ↦ (bank.1 s hs i j).le)).2.1
    1 ⟨by norm_num,le_rfl⟩ 0
  have he:Real.exp (-1000000*(1:ℝ)) ≤ 2/5:=
    (Real.exp_le_exp.mpr (by norm_num : -(1000000:ℝ)*1 ≤ -1)).trans A617Judgment.exp_neg_one_upper
  linarith [(abs_le.mp hb).1]

theorem before_exportB (L:r.Regulator) (a:Fin 2) (ω:Ω):
    ∀ s∈Icc (0:ℝ) prepareEnd,∀ i,refX (reference L true a ω) s i ≤ 13/1000:=by
  let R:=reference L true a ω
  have hH:(1:ℝ) ≤ deadline:=by change (1:ℝ) ≤ 100028/100000;norm_num
  have hp:prepareEnd ≤ (deadline:ℝ):=by change prepareEnd ≤ (100028/100000:ℝ);norm_num [prepareEnd]
  have bank:=b_training_bank R rfl hH (fun s hs ↦ training_input L true a ω hs)
  have train:=stopped_b_training R rfl hH (fun s hs ↦ training_input L true a ω hs)
    (t:=1) ⟨by norm_num,le_rfl⟩ (fun s hs i j ↦ (bank.1 s hs i j).le)
  have pool:=preparation_blank_pool R rfl hp
    (fun i ↦ (training_end L true a ω).1 i |>.1)
    (fun i ↦ (training_end L true a ω).1 i |>.2)
    (training_end L true a ω).2 (fun s hs ↦ blank_input L true a ω hs)
  have blank:=ref_activity_cap R (a:=1) (h:=1/5000) (by norm_num) (by norm_num) hp
    (fun _ ↦ 13/1000) (fun i ↦ ((le_abs_self _).trans (train 1 ⟨by norm_num,le_rfl⟩ i).1).trans (by norm_num))
    (by
      intro s hs i
      have hb:=held_target_error R rfl ⟨by linarith [hs.1],hs.2.le.trans hp⟩
        (by norm_num : (0:ℝ) ≤ 1/50000) 0
        (blank_input L true a ω hs) (by
          have hh:=pool (s-1) ⟨by linarith [hs.1],by linarith [hs.2]⟩
          simpa only [add_sub_cancel] using hh) i
      norm_num [normalizedTarget,pool] at hb
      linarith [(abs_le.mp hb).2])
  intro s hs i
  by_cases hs1:s ≤ 1
  · exact ((le_abs_self _).trans (train s ⟨hs.1,hs1⟩ i).1).trans (by norm_num)
  · have hh:=blank (s-1) ⟨by linarith,by dsimp [prepareEnd] at hs;linarith [hs.2]⟩ i
    simpa only [add_sub_cancel] using hh

theorem export_highB (L:r.Regulator) (a:Fin 2) (ω:Ω):
    1/10<refX (reference L true a ω) (prepareEnd+1/250000) 1:=by
  have hy:(1/8-1/10000000:ℝ) ≤ exportTarget true P Q false 1:=by
    cases P <;> cases Q <;> norm_num [exportTarget,normalizedTarget,pool,
      A640SharedReports.Pair.exportWord,Fin.sum_univ_three]
  have hl:=response_lower (ref_activity_nonnegative (reference L true a ω) prepareEnd 1) hy
    (by norm_num : (1/2500:ℝ) ≤ 1/8-1/10000000)
    (exp_nat_micro 4) (by norm_num : (2/5:ℝ)^4 ≤ 1)
  have hb:=(pre_bounds L true a ω (1/250000) ⟨by norm_num,by norm_num⟩ 1).1
  norm_num at hl
  linarith

namespace Certified
variable {L:r.Regulator} {ω:Ω} (C:Certified L ω)
include C

theorem coordinate_error (a:Fin 2) (floor:Bool) (hf:floors a=floor) {t:ℝ}
    (ht:t∈Icc (0:ℝ) deadline) (i:Fin 3):
    |mindActivity (r.path a t.toNNReal ω) i-refX (reference L floor a ω) t i| ≤ 1/200000000:=
  (norm_le_pi_norm (r.path a t.toNNReal ω-refState (reference L floor a ω) t)
    (.inr (.inl i))).trans (C.error_at a floor hf ht)

theorem focus_guard (a:Fin 2) {t:ℝ} (ht:t∈Icc (0:ℝ) deadline) (i:Fin 3):
    (complete L).observed.nativeGuard deadline ω a true t i=
      mindActivity (r.path a t.toNNReal ω) i-1/25:=by
  unfold ObservedContinuation.nativeGuard
  rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ ht]
  simp only [complete,BoundedNative.complete,PrimitiveGroup.NativeContinuation.Regulator.observed]
  simp [retractPath,processPath,physicalRetract_of_physical (C.physical a _),
    group,mind,withFunctions,RationalMind.toInstance,groupData,data,PhysicalNativeReads.guards,
    physicalReadState,RationalMind.readMap,linearRead]
  linarith

/-- A native focus occurs during the acquired training history. -/
theorem focusA (a:Fin 2) (ha:floors a=false):
    ∃ t i,t∈Icc (0:ℝ) 1 ∧ (r.records deadline ω a true).val.val 0=(t,Sum.inl i):=by
  let E:=(complete L).observed
  have hrel:E.nativeRelease deadline ω a true 0=0:=by
    rw [ObservedContinuation.nativeRelease,(E.nativeSchedule deadline ω a true).initial_release]
    change max (0:ℝ) 0=0
    norm_num
  have htime:(1:ℝ)∈Icc (0:ℝ) deadline:=⟨by norm_num,by change (1:ℝ) ≤ 100028/100000;norm_num⟩
  have hg:0 ≤ E.nativeGuard deadline ω a true 1 0:=by
    rw [C.focus_guard a htime 0]
    have he:=C.coordinate_error a false ha htime 0
    have hx:=training_highA L a ω
    linarith [(abs_le.mp he).1]
  obtain ⟨t,i,hev,ht⟩:=native_qualified_by (E.nativeSearch deadline ω a true 0)
    ⟨by rw [hrel];norm_num,htime.2⟩ 0 hg
  have ha:=(E.nativeSearch deadline ω a true 0).attained t i hev
  refine ⟨t,i,⟨by rw [hrel] at ha;exact ha.1,ht⟩,?_⟩
  exact schedule_slot E deadline ω a true 0 t i hev

/-- B's first native focus is inside the export, after its quiet acquired
preparation. The focus and its .1 release are retained by the actual run. -/
theorem focusB (a:Fin 2) (ha:floors a=true):
    ∃ t i,t∈Icc prepareEnd (prepareEnd+1/250000) ∧
      (r.records deadline ω a true).val.val 0=(t,Sum.inl i):=by
  let E:=(complete L).observed
  have hrel:E.nativeRelease deadline ω a true 0=0:=by
    rw [ObservedContinuation.nativeRelease,(E.nativeSchedule deadline ω a true).initial_release]
    change max (0:ℝ) 0=0
    norm_num
  have htime:(prepareEnd+1/250000:ℝ)∈Icc (0:ℝ) deadline:=by
    constructor
    · norm_num [prepareEnd]
    · change prepareEnd+1/250000 ≤ (100028/100000:ℝ)
      norm_num [prepareEnd]
  have hg:0 ≤ E.nativeGuard deadline ω a true (prepareEnd+1/250000) 1:=by
    rw [C.focus_guard a htime 1]
    have he:=C.coordinate_error a true ha htime 1
    have hx:=export_highB L a ω
    linarith [(abs_le.mp he).1]
  obtain ⟨t,i,hev,ht⟩:=native_qualified_by (E.nativeSearch deadline ω a true 0)
    ⟨by rw [hrel];exact htime.1,htime.2⟩ 1 hg
  have hatt:=(E.nativeSearch deadline ω a true 0).attained t i hev
  have ht0:0 ≤ t:=by rw [hrel] at hatt;exact hatt.1
  have he0:prepareEnd ≤ t:=by
    by_contra hn
    have hte:t ≤ prepareEnd:=le_of_lt (lt_of_not_ge hn)
    have htH:t∈Icc (0:ℝ) deadline:=⟨ht0,hatt.2.1⟩
    have hguard:=hatt.2.2
    rw [C.focus_guard a htH i] at hguard
    have he:=C.coordinate_error a true ha htH i
    have hb:=before_exportB L a ω t ⟨ht0,hte⟩ i
    linarith [(abs_le.mp he).2]
  exact ⟨t,i,⟨he0,ht⟩,schedule_slot E deadline ω a true 0 t i hev⟩

end Certified
end
end MindFormal.A640SharedReports.Source.Pair
