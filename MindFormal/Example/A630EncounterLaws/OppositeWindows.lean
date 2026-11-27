import MindFormal.Example.A630EncounterLaws.OppositeGain

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency true

namespace MindFormal.A630EncounterLaws.Opposite
noncomputable section
open Set Filter A640Settings
open scoped BigOperators NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def curve (k : Fin 3) (up high : Bool) (t : ℝ) :=
  score k up ((comparison k up high).path.IccExtend horizon.coe_nonneg t)

theorem curve_continuous (k : Fin 3) (up high : Bool) : Continuous (curve k up high) := by
  have hc := ((comparison k up high).path.IccExtend horizon.coe_nonneg).continuous
  unfold curve score mindActivity mindValue
  split_ifs <;> fun_prop

theorem curve_initial (k : Fin 3) (up high : Bool) :
    curve k up high 0=if up then 3/10 else 1/5 := by
  rw [curve,comparison_initial]
  cases up <;> simp [score,port,initial,mindActivity,mindValue]

theorem curve_eq (k : Fin 3) (up high : Bool) {t : ℝ} (ht : 0≤t) :
    curve k up high t=scorePath k up high t := by
  rw [curve,scorePath,extended,tangentExtension_nonnegative _ _ ht]

theorem curve_derivative (k : Fin 3) (up high : Bool) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) horizon) :
    HasDerivAt (curve k up high)
      (score k up (assembledDrift (drift k up high) input focus
        ((comparison k up high).path.IccExtend horizon.coe_nonneg t))) t :=
  score_derivative (native_derivative k up high ht) k up

/-- Every knob has two strict finite reference score directions, derived
from the full solver rather than a prescribed activity or value path. -/
theorem reference_gap (k : Fin 3) (up : Bool) :
    ∃ h,0<h ∧ h<(horizon:ℝ) ∧
      ∀ t∈Ioc 0 h,curve k up (!up) t<curve k up up t := by
  by_cases hk : k=0
  · subst k
    let F := fun t ↦ curve 0 up up t-curve 0 up (!up) t
    let G := fun t ↦
      assembledDrift (drift 0 up up) input focus (extended 0 up up t) (.inr (.inl (port up)))-
      assembledDrift (drift 0 up (!up)) input focus
        (extended 0 up (!up) t) (.inr (.inl (port up)))
    have hF : Continuous F := (curve_continuous 0 up up).sub (curve_continuous 0 up (!up))
    have hF0 : F 0=0 := by simp only [F,curve_initial,sub_self]
    have hfg : ∀ t∈Ioo (0:ℝ) horizon,HasDerivAt F (G t) t := by
      intro t ht
      have hh := (curve_derivative 0 up up ht).sub (curve_derivative 0 up (!up) ht)
      have hz (s : State) : score 0 up s=mindActivity s (port up) := by norm_num [score]
      simp only [hz] at hh
      dsimp only [F,G]
      change HasDerivAt (fun t ↦ curve 0 up up t-curve 0 up (!up) t)
        (assembledDrift (drift 0 up up) input focus
          ((comparison 0 up up).path.IccExtend horizon.coe_nonneg t) (.inr (.inl (port up)))-
         assembledDrift (drift 0 up (!up)) input focus
          ((comparison 0 up (!up)).path.IccExtend horizon.coe_nonneg t)
            (.inr (.inl (port up)))) t at hh
      rw [extended,tangentExtension_nonnegative _ _ ht.1.le,
        extended,tangentExtension_nonnegative _ _ ht.1.le]
      exact hh
    have hg : HasDerivAt G (if up then 2611/1132880 else 1141/1132880) 0 := by
      cases up
      · convert (gain_second_tangent false 0).neg using 1
        · funext t; simp [G,port]
        · norm_num
      · simpa only [G,port,Bool.true_eq_false,Bool.not_true,ite_true] using
          gain_second_tangent true 2
    have hg0 : G 0=0 := by
      dsimp only [G]
      rw [extended_initial,extended_initial]
      change mindActivity (velocity 0 up up) (port up)-
        mindActivity (velocity 0 up (!up)) (port up)=0
      rw [velocity_activity,velocity_activity]
      cases up <;> norm_num [port]
    obtain ⟨h,hh,hhH,hgap⟩ := second_sign_positive
      (by change (0:ℝ)<1/2;norm_num) hF.continuousOn hF0 hfg hg hg0 (by cases up <;> norm_num)
    exact ⟨h,hh,hhH,fun t ht ↦ sub_pos.mp (hgap t ht)⟩
  · let F := fun t ↦ scorePath k up up t-scorePath k up (!up) t
    have hd := (scorePath_derivative k up up).sub (scorePath_derivative k up (!up))
    have hpos : 0<score k up (velocity k up up)-score k up (velocity k up (!up)) := by
      rw [score_velocity,score_velocity]
      fin_cases k <;> cases up <;> (try exact False.elim (hk rfl)) <;> norm_num
    obtain ⟨s,hs,hgap⟩ := positive_after_zero hd
      (by change scorePath k up up 0-scorePath k up (!up) 0=0
          rw [scorePath_initial,scorePath_initial,sub_self]) hpos
    let h := min s (horizon:ℝ)/2
    have hH : (0:ℝ)<horizon := by change (0:ℝ)<1/2;norm_num
    have hh : 0<h := by dsimp only [h];exact half_pos (lt_min hs hH)
    have hhs : h<s := by dsimp only [h];linarith [min_le_left s (horizon:ℝ)]
    have hhH : h<(horizon:ℝ) := by dsimp only [h];linarith [min_le_right s (horizon:ℝ)]
    refine ⟨h,hh,hhH,fun t ht ↦ ?_⟩
    rw [curve_eq _ _ _ ht.1.le,curve_eq _ _ _ ht.1.le]
    exact sub_pos.mp (hgap t ⟨ht.1,ht.2.trans_lt hhs⟩)

def smoothVelocity (k : Fin 3) (up high : Bool) (t : ℝ) :=
  score k up (extendedCompleteDrift (drift k up high)
    (input,focus,(comparison k up high).path.IccExtend horizon.coe_nonneg t))

theorem smoothVelocity_continuous (k : Fin 3) (up high : Bool) :
    Continuous (smoothVelocity k up high) := by
  have hc : Continuous (fun t : ℝ ↦ extendedCompleteDrift (drift k up high)
      (input,focus,(comparison k up high).path.IccExtend horizon.coe_nonneg t)) :=
    (assembledDrift_localLipschitz (extendMindData (drift k up high))
    (extendMindData_regular _ (reference k up high).regular)).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk
        ((comparison k up high).path.IccExtend horizon.coe_nonneg).continuous))
  unfold smoothVelocity score mindActivity mindValue
  split_ifs <;> fun_prop

theorem smoothVelocity_eq (k : Fin 3) (up high : Bool) {t : ℝ}
    (ht : t∈Icc (0:ℝ) horizon) :
    smoothVelocity k up high t=score k up (assembledDrift (drift k up high) input focus
      ((comparison k up high).path.IccExtend horizon.coe_nonneg t)) := by
  apply congrArg (score k up)
  apply extendMindData_drift_eq
  · intro i;norm_num [input]
  · intro i;simp only [focus,heldMode];split_ifs <;> simp
  · have hp := (comparison k up high).physical ⟨t,ht⟩
    intro i l
    change 0 ≤ mindTrace ((comparison k up high).path.IccExtend horizon.coe_nonneg t) i l
    rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem horizon.coe_nonneg _ ht]
    exact hp.2 i l

/-- The smaller reference is monotone in a short initial interval. The
attention rival decreases there; all other smaller references increase. -/
theorem smaller_monotone (k : Fin 3) (up : Bool) :
    ∃ h,0<h ∧ h<(horizon:ℝ) ∧
      (if k=2 ∧ up=false then AntitoneOn (curve k up (!up)) (Icc 0 h)
        else MonotoneOn (curve k up (!up)) (Icc 0 h)) := by
  let a : ℝ := if k=2 ∧ up=false then -1 else 1
  have ha : 0<a*smoothVelocity k up (!up) 0 := by
    rw [smoothVelocity_eq _ _ _ ⟨le_rfl,horizon.coe_nonneg⟩,comparison_initial]
    change 0<a*score k up (velocity k up (!up))
    rw [score_velocity]
    fin_cases k <;> cases up <;> norm_num [a]
  have hc : Continuous (fun t ↦ a*smoothVelocity k up (!up) t) :=
    continuous_const.mul (smoothVelocity_continuous k up (!up))
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.eventually (Ioi_mem_nhds ha))
  let h := min s (horizon:ℝ)/2
  have hH : (0:ℝ)<horizon := by change (0:ℝ)<1/2;norm_num
  have hh : 0<h := half_pos (lt_min hs hH)
  have hhs : h<s := by dsimp only [h];linarith [min_le_left s (horizon:ℝ)]
  have hhH : h<(horizon:ℝ) := by dsimp only [h];linarith [min_le_right s (horizon:ℝ)]
  have hv (t : ℝ) (ht : t∈Ioo 0 h) : 0<a*smoothVelocity k up (!up) t := by
    apply hsub
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans hhs
  have hm : MonotoneOn (fun t ↦ a*curve k up (!up) t) (Icc 0 h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (show ContinuousOn (fun t ↦ a*curve k up (!up) t) (Icc 0 h) from
        (continuous_const.mul (curve_continuous k up (!up))).continuousOn) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact ((curve_derivative k up (!up)
        ⟨ht.1,ht.2.trans hhH⟩).const_mul a).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [((curve_derivative k up (!up) ⟨ht.1,ht.2.trans hhH⟩).const_mul a).deriv,
        ← smoothVelocity_eq _ _ _ ⟨ht.1.le,(ht.2.trans hhH).le⟩]
      exact (hv t ht).le
  refine ⟨h,hh,hhH,?_⟩
  split_ifs with hk
  · intro x hx y hy hxy
    have hp := hm hx hy hxy
    have ha' : a=(-1:ℝ) := ite_eq_left hk
    rw [ha'] at hp
    change (-1)*curve k up (!up) x≤(-1)*curve k up (!up) y at hp
    linarith
  · have ha' : a=(1:ℝ) := ite_eq_right hk
    simpa only [ha',one_mul] using hm

theorem larger_initial_gap (k : Fin 3) (up : Bool) :
    ∃ h>0,∀ t∈Ioo 0 h,curve k up up 0<curve k up up t := by
  have hd := (scorePath_derivative k up up).sub_const (scorePath k up up 0)
  have hp : 0<score k up (velocity k up up) := by
    rw [score_velocity]
    fin_cases k <;> cases up <;> norm_num
  obtain ⟨h,hh,hgap⟩ := positive_after_zero hd (by simp) hp
  refine ⟨h,hh,fun t ht ↦ ?_⟩
  rw [curve_eq _ _ _ le_rfl,curve_eq _ _ _ ht.1.le]
  exact sub_pos.mp (hgap t ht)

/-- One common action bar separates the entire smaller reference race
from a qualifying larger reference by the finite deadline. -/
theorem reference_window (k : Fin 3) (up : Bool) :
    ∃ h bar δ : ℝ,0<h ∧ h<(horizon:ℝ) ∧ 0<δ ∧
      (∀ t∈Icc 0 h,curve k up (!up) t+2*δ<bar) ∧
      bar<curve k up up h-2*δ := by
  obtain ⟨s,hs,hsH,hgap⟩ := reference_gap k up
  obtain ⟨r,hr,hrH,hm⟩ := smaller_monotone k up
  obtain ⟨v,hv,hinit⟩ := larger_initial_gap k up
  let h := min s (min r v)/2
  have hh : 0<h := half_pos (lt_min hs (lt_min hr hv))
  have hhs : h<s := by dsimp only [h];linarith [min_le_left s (min r v)]
  have hhr : h<r := by
    dsimp only [h];linarith [min_le_right s (min r v),min_le_left r v]
  have hhv : h<v := by
    dsimp only [h];linarith [min_le_right s (min r v),min_le_right r v]
  let U := if k=2 ∧ up=false then curve k up (!up) 0 else curve k up (!up) h
  have hu (t : ℝ) (ht : t∈Icc 0 h) : curve k up (!up) t≤U := by
    dsimp only [U]
    split_ifs with ha
    · rw [ite_eq_left ha] at hm
      exact hm ⟨le_rfl,hr.le⟩ ⟨ht.1,ht.2.trans hhr.le⟩ ht.1
    · rw [ite_eq_right ha] at hm
      exact hm ⟨ht.1,ht.2.trans hhr.le⟩ ⟨hh.le,hhr.le⟩ ht.2
  have hg : U<curve k up up h := by
    dsimp only [U]
    split_ifs
    · have he : curve k up (!up) 0=curve k up up 0 := by rw [curve_initial,curve_initial]
      rw [he]
      exact hinit h ⟨hh,hhv⟩
    · exact hgap h ⟨hh,hhs.le⟩
  let δ := (curve k up up h-U)/8
  refine ⟨h,(U+curve k up up h)/2,δ,hh,hhs.trans hsH,
    div_pos (sub_pos.mpr hg) (by norm_num),?_,?_⟩
  · intro t ht
    dsimp only [δ]
    linarith [hu t ht]
  · dsimp only [δ]
    linarith

end
end MindFormal.A630EncounterLaws.Opposite
