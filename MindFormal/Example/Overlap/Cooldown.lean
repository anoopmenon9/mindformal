import MindFormal.Example.Overlap.ClearingTarget
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The final blank input really suppresses every target. Its proof closes
a first-activation bound on the nonprimary activities of the original run. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

theorem zero_target_activity (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) {T s t : ℝ} (i : Fin 18)
    (hξ : DriverBound X T) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hz : ∀ u ∈ Ioc s t, X.target i u = 0) :
    |mindActivity (X.state t) i-mindActivity (X.state s) i*Real.exp (-(t-s))| ≤ 4*bN := by
  have hh := activity_constant_band X hd (c := 0) (d := 0) i hξ hs hst htT
    le_rfl (by norm_num) (fun u hu ↦ by rw [hz u hu]; constructor <;> norm_num)
  simpa only [ReflectedLinear.settlingActivity,sub_zero,zero_add] using hh

theorem cooldown_targets_zero (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) {T s : ℝ}
    (hξ : DriverBound X T) (hs : 0 ≤ s) (hT : s+L ≤ T)
    (hbox : ∀ u ∈ Icc s (s+L), teachingBox (X.state u))
    (hin : ∀ u ∈ Ioc s (s+L), X.input u = 0)
    (hcol : ∀ u ∈ Icc s (s+L), ∀ i, |mindRelation (X.state u) i 16| ≤ gamma/4)
    (hx0 : ∀ i, i ≠ 16 → mindActivity (X.state s) i ≤ Real.exp (-L)+4*bN) :
    ∀ u ∈ Ioc s (s+L), ∀ i, X.target i u = 0 := by
  have hL := L_pos.le
  let Y : C(HorizonTime L, Fin 18 → ℝ) :=
    ⟨fun t i ↦ if i = 16 then 0 else mindActivity (X.state (s+t)) i,by
      apply continuous_pi
      intro i
      by_cases hi : i = 16
      · simp only [hi,ite_true]
        exact continuous_const
      · simp only [ite_eq_right hi]
        exact (continuous_apply _).comp (X.state.continuous.comp
          (continuous_const.add continuous_subtype_val))⟩
  have hYnonnegative (t : HorizonTime L) (i : Fin 18) : 0 ≤ Y t i := by
    dsimp only [Y,ContinuousMap.coe_mk]
    split_ifs
    · exact le_rfl
    · exact (X.realPath (s+t)).property.1 i
  have hY0 : ‖Y ⟨0,le_rfl,hL⟩‖ < clearingCap := by
    have hh : ‖Y ⟨0,le_rfl,hL⟩‖ ≤ Real.exp (-L)+4*bN := by
      apply (pi_norm_le_iff_of_nonneg (by have := bN_pos; positivity)).mpr
      intro i
      rw [Real.norm_eq_abs,abs_of_nonneg (hYnonnegative _ i)]
      by_cases hi : i = 16
      · simp only [Y,ContinuousMap.coe_mk,hi,ite_true]
        have := bN_pos
        positivity
      · simpa only [Y,ContinuousMap.coe_mk,ite_eq_right hi,add_zero] using hx0 i hi
    have hb := bN_pos
    dsimp [clearingCap]
    linarith
  have hzero (t : HorizonTime L)
      (hp : ∀ v : HorizonTime L, v ≤ t → ‖Y v‖ ≤ clearingCap) :
      ∀ u ∈ Ioc s (s+t), ∀ i, X.target i u = 0 := by
    intro u hu i
    have huL : u ∈ Icc s (s+L) := ⟨hu.1.le,by linarith [hu.2,t.property.2]⟩
    rw [actual_target X hd,hin u ⟨hu.1,huL.2⟩]
    apply clearing_targets (hbox u huL) (pulse_interval X u) _ (hcol u huL) i
    intro j hj
    let v : HorizonTime L := ⟨u-s,by linarith [hu.1],by linarith [huL.2]⟩
    have hh := (norm_le_pi_norm (Y v) j).trans (hp v (by change u-s ≤ t; linarith [hu.2]))
    have he : s+(u-s) = u := by ring
    simpa only [Y,v,ContinuousMap.coe_mk,ite_eq_right hj,he,Real.norm_eq_abs,
      abs_of_nonneg ((hbox u huL).1.1 j)] using hh
  have hstrict : ∀ t : HorizonTime L, ‖Y t‖ < clearingCap := by
    by_contra hex
    push Not at hex
    obtain ⟨t,_htpos,hcontact,hpre⟩ := continuousPath_first_exit hL Y hY0 hex
    have hz := hzero t hpre
    have hh : ‖Y t‖ ≤ Real.exp (-L)+8*bN := by
      apply (pi_norm_le_iff_of_nonneg (by have := bN_pos; positivity)).mpr
      intro i
      rw [Real.norm_eq_abs,abs_of_nonneg (hYnonnegative t i)]
      by_cases hi : i = 16
      · simp only [Y,ContinuousMap.coe_mk,hi,ite_true]
        have := bN_pos
        positivity
      · have hab : s ≤ s+t := by linarith [t.property.1]
        have htT : s+t ≤ T := (by linarith [t.property.2] : s+t ≤ s+L).trans hT
        have hb := zero_target_activity X hd i hξ hs hab htT (fun u hu ↦ hz u hu i)
        have he : s+t-s = t := by ring
        rw [he] at hb
        have he1 : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [t.property.1])
        have hstart := (hbox s ⟨le_rfl,by linarith [L_pos]⟩).1.1 i
        have hm := mul_le_mul_of_nonneg_left he1 hstart
        have hx := hx0 i hi
        have hb' := (abs_le.mp hb).2
        change (if i = 16 then 0 else mindActivity (X.state (s+t)) i) ≤ Real.exp (-L)+8*bN
        rw [ite_eq_right hi]
        nlinarith
    have hc : Real.exp (-L)+8*bN < clearingCap := by dsimp [clearingCap]; linarith [bN_pos]
    linarith
  intro u hu i
  exact hzero ⟨L,hL,le_rfl⟩ (fun v _ ↦ (hstrict v).le) u (by simpa using hu) i

/-- A full zero-target interval of length L clears all activities and D4
traces, including the primary. It retains the actual entering state. -/
theorem zero_window_clear (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) {T s : ℝ}
    (hξ : DriverBound X T) (hs : 0 ≤ s) (htT : s+L ≤ T)
    (hstart : teachingBox (X.state s))
    (hz : ∀ u ∈ Ioc s (s+L), ∀ i, X.target i u = 0) :
    ∀ i, mindActivity (X.state (s+L)) i < gamma ∧ mindTrace (X.state (s+L)) i () < gamma := by
  intro i
  have ht : s ≤ s+L := by linarith [L_pos]
  have hx := zero_target_activity X hd i hξ hs ht htT (fun u hu ↦ hz u hu i)
  have he : s+L-s = L := by ring
  rw [he] at hx
  have htrace := trace_enclosure X hd i (c := 0) (x0 := mindActivity (X.state s) i)
    (d := 4*bN) hs ht (fun u hu ↦ by
    have hh := zero_target_activity X hd i hξ hs hu.1.le (hu.2.le.trans htT)
      (fun v hv ↦ hz v ⟨hv.1,hv.2.trans hu.2.le⟩ i)
    simpa only [ReflectedLinear.settlingActivity,sub_zero,zero_add] using hh)
  rw [he] at htrace
  have he0 := (Real.exp_pos (-L)).le
  have hx0 := mul_le_mul_of_nonneg_right (hstart.2.1 i) he0
  have hr0 := mul_le_mul_of_nonneg_right (hstart.2.2.1 i) he0
  have hxL := mul_le_mul_of_nonneg_right hx0 L_pos.le
  have hbase : ReflectedLinear.settlingTrace 0 (mindActivity (X.state s) i)
      (mindTrace (X.state s) i ()) L ≤ (1+L)*Real.exp (-L) := by
    dsimp [ReflectedLinear.settlingTrace]
    nlinarith
  have hsmall := cooldown_bounds.2.1
  have hsmall' := cooldown_bounds.2.2.1
  have hn : 0 ≤ 4*bN*Real.exp (-L) := by have := bN_pos; positivity
  constructor
  · have hb := (abs_le.mp hx).2
    nlinarith [mul_nonneg L_pos.le he0,bN_pos]
  · have hb := (abs_le.mp htrace).2
    nlinarith [bN_pos]

end
end MindFormal.OverlapSource
