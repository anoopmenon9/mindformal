import MindFormal.Example.PegAttempt.Training
import MindFormal.Run.PegAttempt.Retention

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Retention on the original query window. Bounds include all nine
relations, the full gain and all traces; the two II writers continue. -/
namespace MindFormal.PegAttempt
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem reference_relations_end (i j : Fin 3) :
    |mindRelation (trainingReference.path ⟨1/10,by norm_num,le_rfl⟩) i j| ≤
      1/10000-1/10000000000 := by
  have h := (pegPreparationRational.contraction_certificate_margins training_certified
    3 (by decide)).2.2 (.inl (i,j))
  rw [show pegPreparationRational.breaks (3+1) = (1/10 : ℚ) from schedule_end] at h
  simp only [ContinuousMap.coe_IccExtend] at h
  rw [show ((1/10 : ℚ) : ℝ) = (1/10 : ℝ) by norm_num] at h
  rw [IccExtend_of_mem trainingHorizon.coe_nonneg _
    (show (1/10 : ℝ) ∈ Icc 0 (trainingHorizon : ℝ) from ⟨by norm_num,le_rfl⟩)] at h
  have hq : ∀ a b : Fin 3,
      |qeval ((pegPreparationCertificate.at 3).path (.inl (a,b)))
          (pegPreparationRational.pieceAt 3).dur| +
        (pegPreparationCertificate.at 3).ρ / pegPreparationCertificate.weight (.inl (a,b)) ≤
      (1/10000-1/10000000000 : ℚ) := by decide +kernel
  have hr : |(qeval ((pegPreparationCertificate.at 3).path (.inl (i,j)))
          (pegPreparationRational.pieceAt 3).dur : ℝ)| +
        ((pegPreparationCertificate.at 3).ρ : ℝ) /
          pegPreparationCertificate.weight (.inl (i,j)) ≤
      (1/10000-1/10000000000 : ℝ) := by
    have hh : (((|qeval ((pegPreparationCertificate.at 3).path (.inl (i,j)))
        (pegPreparationRational.pieceAt 3).dur| + (pegPreparationCertificate.at 3).ρ /
        pegPreparationCertificate.weight (.inl (i,j))) : ℚ) : ℝ) ≤
        ((1/10000-1/10000000000 : ℚ) : ℝ) := by exact_mod_cast hq i j
    push_cast at hh
    exact hh
  change |mindRelation (trainingReference.path _) i j - _| ≤ _ at h
  have hab := abs_sub_abs_le_abs_sub
    (mindRelation (trainingReference.path ⟨1/10,by norm_num,le_rfl⟩) i j)
    (qeval ((pegPreparationCertificate.at 3).path (.inl (i,j)))
      (pegPreparationRational.pieceAt 3).dur : ℝ)
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω (Fin 15)) (hG : CompletedEquationGround G)
  {ω : Ω} (hω : ω ∈ controlEvent G hG)
local notation "E" => experiment G hG
local notation "R" => StateExperiment.supportHistory (experiment G hG) ω
include hω

omit hω in
theorem presence_projection (t : ℝ) (j : Fin 3) :
    (R).data.presence (mindTrace ((R).state t) j) = mindTrace ((R).state t) j () := by
  change (∑ l : Unit, (pegPreparationRational.presence l : ℝ)*mindTrace ((R).state t) j l) = _
  norm_num [pegPreparationRational]

theorem relations_cut (i j : Fin 3) :
    |mindRelation ((R).state (1/10)) i j| ≤ 1/10000 := by
  have he := training_close G hG hω ⟨1/10,by norm_num,le_rfl⟩
  have hc := (norm_le_pi_norm ((R).state (1/10) -
    trainingReference.path ⟨1/10,by norm_num,le_rfl⟩) (.inl (i,j))).trans he
  change |mindRelation ((R).state (1/10)) i j -
    mindRelation (trainingReference.path _) i j| ≤ _ at hc
  have hb := reference_relations_end i j
  have ha := abs_sub_abs_le_abs_sub (mindRelation ((R).state (1/10)) i j)
    (mindRelation (trainingReference.path ⟨1/10,by norm_num,le_rfl⟩) i j)
  linarith

theorem activities_query (t : ℝ) (ht : t ∈ Icc 0 (101/1000 : ℝ)) (i : Fin 3) :
    |mindActivity ((R).state t) i| ≤ 23 := by
  have hx0 : 0 ≤ mindActivity ((R).state t) i := ((R).realPath t).property.1 i
  rw [abs_of_nonneg hx0]
  have hs : mindActivity ((R).state 0) i ≤ 1 := by
    rw [physicalGlobal_state_zero]
    exact (start_activity i).le.trans (by norm_num)
  have hh := quiet_activity R i (101/1000) (b := 11) (by norm_num) hs
  apply (show (1+2*(11 : ℝ))=23 by norm_num) ▸ hh ?_ t (by exact_mod_cast ht)
  intro r hr
  have hr' : 0 ≤ r ∧ r ≤ 101/1000 := by exact_mod_cast hr
  have hd := activity_driver G hG hω i r.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr hr'.2)
  rw [Real.coe_toNNReal r hr'.1] at hd
  have hm : 0 ≤ max (r-1/10) 0 ∧ max (r-1/10) 0 ≤ 1/1000 :=
    ⟨le_max_right _ _,max_le (by linarith [hr'.2]) (by norm_num)⟩
  split_ifs at hd <;> have hh := (abs_le.mp hd).2 <;> have hl := (abs_le.mp hd).1 <;>
    apply abs_le.mpr <;> constructor <;> linarith

theorem cue_activity_query (t : ℝ) (ht : t ∈ Icc 0 (101/1000 : ℝ)) :
    mindActivity ((R).state t) 0 ≤ 1+2/1000000000000 := by
  have hs : mindActivity ((R).state 0) 0 ≤ 1 := by
    rw [physicalGlobal_state_zero]
    exact (start_activity 0).le.trans (by norm_num)
  have hh := quiet_activity R 0 (101/1000) (b := 1/1000000000000) (by norm_num) hs
  have he : (1+2*(1/1000000000000 : ℝ))=1+2/1000000000000 := by ring
  apply he ▸ hh ?_ t (by exact_mod_cast ht)
  intro r hr
  have hd := activity_driver G hG hω 0 r.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr hr.2)
  simpa using hd

theorem traces_query (t : ℝ) (ht : t ∈ Icc 0 (101/1000 : ℝ)) (i : Fin 3) :
    0 ≤ mindTrace ((R).state t) i () ∧ mindTrace ((R).state t) i () ≤ 3 := by
  have h := (physical_trace_window R i () (a := 0) (by norm_num) ht.1
    (X := 23) (by
      intro r hr
      exact (le_abs_self _).trans (activities_query G hG hω r ⟨hr.1,hr.2.trans ht.2⟩ i))).2
  have hstart : mindTrace ((R).state 0) i () = 1/100 := by
    rw [physicalGlobal_state_zero]
    change mindTrace start.val i () = 1/100
    norm_num [start,mindTrace,pegPreparationRational]
  have hrate : (R).data.rate () = 1 := by
    change (pegPreparationRational.rate () : ℝ) = 1
    norm_num [pegPreparationRational]
  rw [hstart,hrate] at h
  exact ⟨((R).realPath t).property.2 i (),by linarith [ht.2]⟩

theorem cue_trace_query (t : ℝ) (ht : t ∈ Icc 0 (101/1000 : ℝ)) :
    mindTrace ((R).state t) 0 () ≤ 1/5 := by
  have h := (physical_trace_window R 0 () (a := 0) (by norm_num) ht.1
    (X := 1+2/1000000000000) (by
      intro r hr
      exact cue_activity_query G hG hω r ⟨hr.1,hr.2.trans ht.2⟩)).2
  have hstart : mindTrace ((R).state 0) 0 () = 1/100 := by
    rw [physicalGlobal_state_zero]
    change mindTrace start.val 0 () = 1/100
    norm_num [start,mindTrace,pegPreparationRational]
  have hrate : (R).data.rate () = 1 := by
    change (pegPreparationRational.rate () : ℝ) = 1
    norm_num [pegPreparationRational]
  rw [hstart,hrate] at h
  linarith [ht.2]

theorem input_query (t : ℝ) (ht : t ∈ Icc 0 (101/1000 : ℝ)) (i : Fin 3) :
    0 ≤ (R).input t i ∧ (R).input t i ≤ 10+3/1000000000000 := by
  rw [input_from_record G hG hω (101/1000) t ⟨ht.1,by exact_mod_cast ht.2⟩]
  have hh := received_bounds (scale := 1/1000000000000) presentation_bounds (by norm_num)
    (t,actionPast t (((R).toFinite (101/1000)).coupledHistory false).val) i
  norm_num only [show (3 : ℝ)*(1/1000000000000)=3/1000000000000 by ring] at hh
  exact ⟨hh.1,by linarith [hh.2]⟩

omit hω in
theorem gain_query (t : ℝ) :
    0 ≤ (R).data.gain (fun a b ↦ |assembledResidual (R).data ((R).input t) ((R).state t) a b|) ∧
    |(R).data.gain (fun a b ↦ |assembledResidual (R).data ((R).input t) ((R).state t) a b|)| ≤
      1/50 := by
  have h := pegPreparationRational.gain_range pegPreparationRational_admissible
    (fun a b ↦ |assembledResidual (R).data ((R).input t) ((R).state t) a b|)
    (fun a b ↦ abs_nonneg _)
  change (pegPreparationRational.gainFloor : ℝ) ≤ (R).data.gain _ ∧ (R).data.gain _ ≤ _ at h
  norm_num [pegPreparationRational] at h
  exact ⟨by linarith [h.1],by rw [abs_of_nonneg (by linarith [h.1])]; exact h.2⟩

theorem drive_query (t : ℝ) (ht : t ∈ Icc 0 (101/1000 : ℝ)) (i : Fin 3) :
    |(R).data.drive ((R).input t i) ((R).pulse t i) (mindValue ((R).state t) i)| ≤ 11 := by
  have hu := input_query G hG hω t ht i
  change |(pegPreparationRational.driveInput : ℝ)*(R).input t i +
    (pegPreparationRational.driveFocus : ℝ)*(R).pulse t i| ≤ _
  norm_num [pegPreparationRational]
  unfold PhysicalGlobalData.pulse nativeFocusPulse
  split_ifs <;> norm_num <;> rw [abs_of_nonneg (by linarith [hu.1])] <;> linarith [hu.2]

theorem relation_driver_query (t : ℝ≥0) (ht : t ≤ (101/1000 : ℝ≥0)) (i j : Fin 3) :
    |(R).driver t (.inl (i,j))| ≤ 1/1000000000000 := by
  have hc : (∑ k, constantNoise.matrix (.inl (i,j)) k*control k t) = 0 := by
    have hh (k : Fin 15) : constantNoise.matrix (.inl (i,j)) k =
        if k = source (.inl (i,j)) then epsilon else 0 := loading (0,0,0) _ k
    simp only [hh,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have hn : source (.inl (i,j)) ≠ 10 := by
      intro he
      have hv := congrArg Fin.val he
      dsimp [source] at hv
      omega
    simp [control,hn]
  have h := hω.2 t (ht.trans (query_within_horizon G hG)) (.inl (i,j))
  rw [hc,sub_zero] at h
  exact h.trans (by
    have hh := mul_le_mul_of_nonneg_right (row_bill (.inl (i,j)))
      (by norm_num : (0 : ℝ) ≤ 1/10000)
    norm_num [epsilon] at hh
    exact hh)

theorem relation_drift_query (t : ℝ) (ht : t ∈ Icc 0 (101/1000 : ℝ)) (i j : Fin 3) :
    |assembledDrift (R).data ((R).input t) ((R).pulse t) ((R).state t) (.inl (i,j))| ≤
      51/50+3*‖fun p : Fin 3 × Fin 3 ↦ mindRelation ((R).state t) p.1 p.2‖ := by
  have hp : |(R).data.presence (mindTrace ((R).state t) j)| ≤ 3 := by
    rw [presence_projection,abs_of_nonneg (traces_query G hG hω t ht j).1]
    exact (traces_query G hG hω t ht j).2
  have hh := relation_drift_bound (R).data ((R).input t) ((R).pulse t) ((R).state t) i j
    (P := 3) (X := 23) (U := 11)
    (W := ‖fun p : Fin 3 × Fin 3 ↦ mindRelation ((R).state t) p.1 p.2‖) (A := 1/50)
    (by change (pegPreparationRational.β : ℝ) = 1/2; norm_num [pegPreparationRational])
    (by norm_num) (by norm_num) (by norm_num) (norm_nonneg _) hp
    (activities_query G hG hω t ht)
    (fun k l ↦ norm_le_pi_norm
      (fun p : Fin 3 × Fin 3 ↦ mindRelation ((R).state t) p.1 p.2) (k,l))
    (drive_query G hG hω t ht i) (gain_query G hG t).2
  norm_num only [Fintype.card_fin] at hh
  have hn := norm_nonneg (fun p : Fin 3 × Fin 3 ↦ mindRelation ((R).state t) p.1 p.2)
  exact hh.trans (by nlinarith)

theorem relations_query (t : ℝ) (ht : t ∈ Icc (1/10 : ℝ) (101/1000)) (i j : Fin 3) :
    |mindRelation ((R).state t) i j| ≤ 1/500 := by
  have hh := (R).nonfloor_linear_from (fun p : Fin 3 × Fin 3 ↦ .inl p)
    (fun _ ↦ rfl) (a := 1/10) (t := t) (W := 1/10000) (b := 2/1000000000000)
    (F := 51/50) (c := 3) (by norm_num) ht.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun p ↦ relations_cut G hG hω p.1 p.2)
    (by
      intro r hr p
      have hd := relation_driver_query G hG hω r.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans ht.2)) p.1 p.2
      have hc := relation_driver_query G hG hω (1/10 : ℝ).toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr (by norm_num)) p.1 p.2
      exact (abs_sub _ _).trans (by linarith [hd,hc]))
    (by
      intro r hr p
      exact relation_drift_query G hG hω r ⟨by linarith [hr.1],hr.2.trans ht.2⟩ p.1 p.2)
    (i,j)
  have he : Real.exp (3*(t-1/10)) ≤ 251/250 := by
    calc
      _ ≤ Real.exp ((3/1000 : ℚ) : ℝ) := Real.exp_le_exp.mpr (by norm_num; linarith [ht.2])
      _ ≤ expUpper (3/1000 : ℚ) := exp_le_expUpper_of_abs_le (by norm_num)
      _ ≤ 251/250 := by
        have hh : ((expUpper (3/1000 : ℚ) : ℚ) : ℝ) ≤ ((251/250 : ℚ) : ℝ) := by
          exact_mod_cast (by decide +kernel : expUpper (3/1000 : ℚ) ≤ 251/250)
        norm_num only [Rat.cast_div,Rat.cast_ofNat] at hh
        exact hh
  calc
    _ ≤ (1/10000+2/1000000000000)*Real.exp (3*(t-1/10)) +
        (51/50)*(Real.exp (3*(t-1/10))-1)/3 := hh
    _ ≤ (1/10000+2/1000000000000)*(251/250) + (51/50)*((251/250)-1)/3 := by gcongr
    _ ≤ 1/500 := by norm_num

theorem command_drive_query (t : ℝ) (ht : t ∈ Ioc (1/10 : ℝ) (101/1000)) :
    |(R).data.drive ((R).input t 1) ((R).pulse t 1) (mindValue ((R).state t) 1)| ≤
      1/100000000 := by
  have hu : (R).input t 1 = 0 := by
    rw [input_from_record G hG hω (101/1000) t ⟨by linarith [ht.1],by exact_mod_cast ht.2⟩]
    simp only [received,presentation,show (1 : Fin 3) ≠ 0 by decide,ite_false,ite_true,
      show (1 : Fin 3) ≠ 2 by decide,ite_eq_right (not_le.mpr ht.1),add_zero]
  change |(pegPreparationRational.driveInput : ℝ)*(R).input t 1 +
    (pegPreparationRational.driveFocus : ℝ)*(R).pulse t 1| ≤ _
  rw [hu]
  norm_num [pegPreparationRational]
  unfold PhysicalGlobalData.pulse nativeFocusPulse
  split_ifs <;> norm_num

theorem learned_drift_query (t : ℝ) (ht : t ∈ Ioc (1/10 : ℝ) (101/1000)) :
    -(1/1000 : ℝ) ≤
      assembledDrift (R).data ((R).input t) ((R).pulse t) ((R).state t) (.inl (1,0)) := by
  have ht0 : t ∈ Icc 0 (101/1000 : ℝ) := ⟨by linarith [ht.1],ht.2⟩
  have hp : (R).data.presence (mindTrace ((R).state t) 0) ≤ 1/5 := by
    rw [presence_projection]
    exact cue_trace_query G hG hω t ht0
  have hp0 : 0 ≤ (R).data.presence (mindTrace ((R).state t) 0) := by
    rw [presence_projection]
    exact (traces_query G hG hω t ht0 0).1
  have hu : 0 ≤ (R).data.drive ((R).input t 1) ((R).pulse t 1)
      (mindValue ((R).state t) 1) := by
    change 0 ≤ (pegPreparationRational.driveInput : ℝ)*(R).input t 1 +
      (pegPreparationRational.driveFocus : ℝ)*(R).pulse t 1
    norm_num [pegPreparationRational]
    unfold PhysicalGlobalData.pulse nativeFocusPulse
    split_ifs <;> norm_num <;> linarith [(input_query G hG hω t ht0 1).1]
  have hh := relation_drift_lower (R).data ((R).input t) ((R).pulse t) ((R).state t) 1 0
    (P := 1/5) (X := 23) (W := 1/500) (A := 1/50)
    (by change (pegPreparationRational.β : ℝ) = 1/2; norm_num [pegPreparationRational])
    (by norm_num) (by norm_num) (by norm_num) hp0 hp (((R).realPath t).property.1 1)
    (activities_query G hG hω t ht0)
    (relations_query G hG hω t ⟨ht.1.le,ht.2⟩)
    hu (gain_query G hG t).1 ((le_abs_self _).trans (gain_query G hG t).2)
  norm_num only [Fintype.card_fin] at hh
  exact (show -(1/1000 : ℝ) ≤ -(23/31250 : ℝ) by norm_num).trans hh

theorem retained_on_event (t : ℝ) (ht : t ∈ Icc (1/10 : ℝ) (101/1000)) :
    (3/1000000 : ℝ) ≤ mindRelation ((R).state t) 1 0 := by
  have he := physicalGlobal_increment R (.inl (1,0)) rfl
    (t0 := 1/10) (by norm_num) ht.1
  have hi := physicalGlobal_drift_coordinate_integrable R (.inl (1,0))
    (a := 1/10) (by norm_num) ht.1
  have hl : (-(1/1000 : ℝ))*(t-1/10) ≤
      ∫ r in (1/10 : ℝ)..t,
        assembledDrift (R).data ((R).input r) ((R).pulse r) ((R).state r) (.inl (1,0)) := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      (intervalIntegrable_const (c := -(1/1000 : ℝ))) hi (by
        intro r hr
        exact learned_drift_query G hG hω r ⟨hr.1,hr.2.le.trans ht.2⟩)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using h
  have hd := relation_driver_query G hG hω t.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr ht.2) 1 0
  have hc := relation_driver_query G hG hω (1/10 : ℝ).toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr (by norm_num)) 1 0
  change mindRelation ((R).state t) 1 0 - mindRelation ((R).state (1/10)) 1 0 = _ at he
  linarith [(abs_le.mp hd).1,(abs_le.mp hc).2,acquired_on_event G hG hω,ht.2]

theorem cue_positive_on_event (t : ℝ) (ht : t ∈ Icc 0 (101/1000 : ℝ)) :
    0 < mindActivity ((R).state t) 0 := by
  have hh := (R).activity_from_bounds 0 (a := 0) (t := t) (lo := 0) (hi := 1)
    (b := 1/1000000000000) le_rfl ht.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun r _ ↦ ⟨((R).target_bounds 0 r).1,
      ((R).target_bounds 0 r).2.le.trans (by linarith [(R).data.activity.g_pos])⟩)
    (by
      intro r hr
      have hd := activity_driver G hG hω 0 r.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans ht.2))
      simpa only [show (0 : Fin 3) ≠ 1 by decide,ite_false,sub_zero,
        Real.toNNReal_zero,(R).driver_zero,Pi.zero_apply] using hd)
  have hn : (R).data.activity.ν = 1 := by
    change (pegPreparationRational.ν : ℝ) = 1
    norm_num [pegPreparationRational]
  have hs : mindActivity ((R).state 0) 0 = 1/100 := by
    rw [physicalGlobal_state_zero]
    exact start_activity 0
  rw [hs,hn] at hh
  norm_num only [referenceActivity,zero_add,zero_mul,sub_zero,one_mul,zero_sub,neg_mul] at hh
  have hexp := Real.add_one_le_exp (-t)
  linarith [hh.1,ht.2]

theorem live_route_on_event (t : ℝ) (ht : t ∈ Icc (1/10 : ℝ) (101/1000)) :
    0 < mindRelation ((R).state t) 1 0*mindActivity ((R).state t) 0 :=
  mul_pos (lt_of_lt_of_le (by norm_num) (retained_on_event G hG hω t ht))
    (cue_positive_on_event G hG hω t ⟨by linarith [ht.1],ht.2⟩)

end
end MindFormal.PegAttempt
