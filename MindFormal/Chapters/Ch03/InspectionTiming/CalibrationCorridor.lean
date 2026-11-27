import MindFormal.Example.InspectionTiming.CalibrationData
import MindFormal.Example.InspectionTiming.Reference
import MindFormal.Chapters.Ch03.InspectionTiming.Corridor

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The unequal-start counterpairs retain every native writer. Their held
reference is derived from the complete presentation and inherited activity. -/
namespace MindFormal.InspectionTiming.Calibration
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

def reference (attention accepted : Bool) (t : ℝ) (i : Fin 4) : ℝ :=
  mindActivity (start attention accepted).val i*Real.exp (-t)+InspectionTiming.reference true t i

theorem reference_eq_conv (attention accepted : Bool) (t : ℝ) (i : Fin 4) :
    reference attention accepted t i=expConv 1 (mindActivity (start attention accepted).val i)
      (fun s ↦ referenceTarget true s i) t := by
  simp only [reference,InspectionTiming.reference,expConv_eq,one_mul,neg_mul,mul_zero,zero_add]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]
variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (attention accepted : Bool) (ω : Ω)
local notation "E" => experiment B hB attention accepted
local notation "G" => StateExperiment.supportHistory (experiment B hB attention accepted) ω

theorem input_from_record (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (H : ℝ≥0) (t : ℝ) (ht : t∈Icc 0 (H:ℝ)) :
    (G).input t=received true (t,actionPast t (((G).toFinite H).coupledHistory false).val) := by
  rw [physicalGlobal_input_eq G H t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if (E).own.data.toPhysicalNoiseData.Good ω then _ else 0)=_
  rw [ite_eq_left hω]
  rfl

theorem prefix_input (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : t∈Icc 0 (firstActTime G (1/5))) :
    (G).input t=presentation true t := by
  rw [input_from_record B hB attention accepted ω hω (1/5) t
    ⟨ht.1,ht.2.trans (firstActTime_mem G (1/5)).2⟩]
  have hh := (E).support_record_eq (1/5) false 0 ω
  cases he : (((G).native (1/5:ℝ≥0) false).search 0).event with
  | none =>
    rw [he] at hh
    change (((G).toFinite (1/5)).coupledHistory false).val.val 0=emptyActionSlot (Fin 4) at hh
    simp [received,actionPast,hh,emptyActionSlot]
  | some p =>
    rw [he] at hh
    change (((G).toFinite (1/5)).coupledHistory false).val.val 0=(p.1,Sum.inl p.2) at hh
    have hpt := firstActTime_before G (1/5) ht 0 p.1 p.2 he
    simp [received,actionPast,hh,not_lt.mpr hpt,emptyActionSlot]

theorem prefix_box (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t ≤ 1/5 → ∀ c, |(G).driver t c| < allowance) :
    ∀ t ∈ Icc 0 (firstActTime G (1/5)),
      InCorridorBox (start attention accepted).val 1 1 1 (1/2) ((G).state t) ∧
      (∀ i j, |mindRelation ((G).state t) i j| ≤ EW) ∧
      (∀ i b τ, |mindValue ((G).state t) i b τ-mindValue (start attention accepted).val i b τ| ≤
        EV) := by
  have hstart : (G).state 0 = (start attention accepted).val := physicalGlobal_state_zero G
  have hdata : (G).data = mind.drift := rfl
  let U : Set (Fin 4 → ℝ) := {u | (∀ i,0≤u i ∧ u i≤4/3) ∧ u 3=1}
  have hinput (t : ℝ) (ht : t ∈ Icc 0 (firstActTime G (1/5))) : (G).input t ∈ U := by
    rw [prefix_input B hB attention accepted ω hω ht]
    exact ⟨presentation_bounds true t, by simp [presentation]⟩
  have hξ (t : ℝ) (ht : t ∈ Icc 0 (firstActTime G (1/5))) (c : Coord) :
      |(G).driver t.toNNReal c| ≤ allowance :=
    (hnoise t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
      (ht.2.trans (firstActTime_mem G (1/5)).2)) c).le
  have hb := (G).box_closure (H := 1/5) (t1 := firstActTime G (1/5)) (Ureg := U)
    (X := 1) (Xr := 1) (ρW := 1) (ρv := 1/2) (KW := 8*epsilon) (Kv := 34*epsilon)
    (ϖx := allowance) (ϖW := allowance) (ϖv := allowance) (lam := 1)
    (firstActTime_mem G (1/5)).2 le_rfl
    (by rw [hstart]; intro i l; simp)
    (by rw [hdata]; intro l; norm_num [mind,data,RationalMind.toInstance,EquationInstance.drift])
    (by norm_num [epsilon]) (by norm_num [epsilon]) hinput
    (by
      rw [hstart,hdata]
      intro s hs u q _ hu hq i j
      exact relation_drift_bound (box_to_source hs) u q hu.1 hq i j)
    (by
      rw [hstart,hdata]
      intro s hs u q _ hu _ i b τ
      exact value_drift_bound (box_to_source hs) u q ⟨(hu.1 3).1,by rw [hu.2]⟩ i b τ)
    (fun t ht i ↦ hξ t ht _) (fun t ht i j ↦ hξ t ht _)
    (fun t ht i b τ ↦ hξ t ht _)
    (by norm_num [epsilon,allowance]) (by norm_num [epsilon,allowance])
    (by
      rw [hstart,hdata]
      intro i
      have hx : mindActivity (start attention accepted).val i≤14/100 := by
        rw [start_x]; split_ifs
        · exact (initial_bounds attention accepted).2
        · norm_num
      rw [mind_g,max_eq_right (by linarith)]
      norm_num [allowance])
  intro t ht
  have hbt := hb t ht
  rw [hstart] at hbt
  refine ⟨hbt.1,fun i j ↦ ?_,fun i b τ ↦ ?_⟩
  · have hw := hbt.2.2.1 i j
    simp only [start_W,sub_zero] at hw
    have ht2 := ht.2.trans (firstActTime_mem G (1/5)).2
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at ht2
    dsimp [EW]
    have := epsilon_pos
    nlinarith
  · have hv := hbt.2.2.2.1 i b τ
    simp only [start_v] at hv
    have ht2 := ht.2.trans (firstActTime_mem G (1/5)).2
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at ht2
    dsimp [EV]
    have := epsilon_pos
    nlinarith

theorem prefix_target (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t ≤ 1/5 → ∀ c, |(G).driver t c| < allowance)
    {t : ℝ} (ht : t ∈ Icc 0 (firstActTime G (1/5))) (i : Fin 4) :
    |(G).target i t-referenceTarget true t i| ≤ Q := by
  obtain ⟨hb,hw,_⟩ := prefix_box B hB attention accepted ω hω hnoise t ht
  have hd := target_error (box_to_source hb) (presentation true t) ((G).pulse t)
    (presentation_bounds true t) ((G).pulse_mem t)
    (by norm_num [EW,epsilon,allowance]) hw i
  rw [reference_target_from_pool true ⟨ht.1,(ht.2.trans (firstActTime_mem G (1/5)).2).trans (by
    norm_num)⟩] at hd
  have hdata : (G).data = mind.drift := rfl
  simp only [PhysicalGlobalData.target,hdata,mind_sigma,mind_g]
  rw [prefix_input B hB attention accepted ω hω ht]
  exact hd

theorem prefix_activity (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t ≤ 1/5 → ∀ c, |(G).driver t c| < allowance)
    {t : ℝ} (ht : t ∈ Icc 0 (firstActTime G (1/5))) (i : Fin 4) :
    |mindActivity ((G).state t) i-reference attention accepted t i| ≤ EX := by
  have hstart : (G).state 0 = (start attention accepted).val := physicalGlobal_state_zero G
  have hn := (G).activity_near_targetConv i
    (t1 := firstActTime G (1/5)) (ϖ := allowance)
    (fun s hs ↦ (hnoise s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
      (hs.2.trans (firstActTime_mem G (1/5)).2)) _).le) t ht
  have hc := expConv_sub_le (ν := 1) (x₀ := mindActivity (start attention accepted).val i)
    (xb₀ := mindActivity (start attention accepted).val i) (d₀ := 0)
    (by norm_num) ht.1 ((G).target_integrable i ht.1)
    (reference_integrable true i 0 t) (by norm_num)
  have hbound : (∫ s in (0:ℝ)..t, Real.exp (-(t-s))*
      |(G).target i s-referenceTarget true s i|) ≤
      (∫ s in (0:ℝ)..t, Real.exp (-(t-s))*Q) := by
    apply intervalIntegral.integral_mono_on ht.1
    · exact ((((G).target_integrable i ht.1).sub
        (reference_integrable true i 0 t)).abs).continuousOn_mul (by fun_prop)
    · exact (by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-(t-s))*Q)).intervalIntegrable _ _
    · intro s hs
      exact mul_le_mul_of_nonneg_left
        (prefix_target B hB attention accepted ω hω hnoise ⟨hs.1,hs.2.trans ht.2⟩ i)
        (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const] at hbound
  have hk := expKernel_integral (ν := 1) (by norm_num) t
  simp only [one_mul,neg_mul] at hk hc
  rw [hk] at hbound
  have hQ : 0 ≤ Q := by norm_num [Q,EW,epsilon,allowance]
  have hcomp : |(G).targetConv i t-reference attention accepted t i| ≤ Q := by
    dsimp [PhysicalGlobalData.targetConv]
    rw [hstart]
    have hdata : (G).data = mind.drift := rfl
    rw [hdata,mind_nu]
    have he := Real.exp_pos (-t)
    rw [←reference_eq_conv attention accepted t i] at hc
    change |expConv 1 (mindActivity (start attention accepted).val i) ((G).target i) t-
      reference attention accepted t i|≤_ at hc
    simp only [zero_add] at hc
    nlinarith [mul_nonneg he.le hQ]
  calc
    _ ≤ |mindActivity ((G).state t) i-(G).targetConv i t|+
        |(G).targetConv i t-reference attention accepted t i| := abs_sub_le _ _ _
    _ ≤ EX := add_le_add hn hcomp

theorem prefix_score (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t ≤ 1/5 → ∀ c, |(G).driver t c| < allowance)
    {t : ℝ} (ht : t ∈ Icc 0 (firstActTime G (1/5))) (i : Fin 4) :
    |(G).reads.output (physicalReadState i ((G).realPath t))-
      (reference attention accepted t i+quality i)| ≤ EO := by
  have hx := prefix_activity B hB attention accepted ω hω hnoise ht i
  have hv := (prefix_box B hB attention accepted ω hω hnoise t ht).2.2
  have h0 := hv i 0 ()
  have h1 := hv i 1 ()
  simp only [start_v,ite_true] at h0
  norm_num only [start_v,show (1:Fin 2)≠0 by decide,ite_false,sub_zero] at h1
  have hreads : (G).reads = mind.reads := rfl
  rw [hreads,(reads (physicalReadState i ((G).realPath t))).2]
  change |(mindActivity ((G).state t) i+mindValue ((G).state t) i 0 ()-
      mindValue ((G).state t) i 1 ())-(reference attention accepted t i+quality i)| ≤ EO
  have ha := abs_add_le (mindActivity ((G).state t) i-reference attention accepted t i)
    (mindValue ((G).state t) i 0 ()-quality i)
  calc
    _ = |((mindActivity ((G).state t) i-reference attention accepted t i)+
        (mindValue ((G).state t) i 0 ()-quality i))-mindValue ((G).state t) i 1 ()| := by
      congr 1; ring
    _ ≤ |mindActivity ((G).state t) i-reference attention accepted t i|+
        |mindValue ((G).state t) i 0 ()-quality i|+|mindValue ((G).state t) i 1 ()| :=
      (abs_sub _ _).trans (add_le_add ha le_rfl)
    _ ≤ EO := by dsimp [EO]; linarith

end
end MindFormal.InspectionTiming.Calibration
