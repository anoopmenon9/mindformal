import MindFormal.Chapters.Ch10.Native
import MindFormal.Run.OwnIntegralParts
import MindFormal.Tools.ReflectedOU.IntegratingFactor

set_option linter.style.header false
set_option linter.style.whitespace false

/-! LM1.1's deterministic identification on the actual scalar activity.
The full native target is absorbed into a continuous driver. Minimal
reflection is then identified by scalar uniqueness on that same driver. -/
namespace MindFormal.Logic
noncomputable section
open Set MeasureTheory
open scoped NNReal
open ReflectedOU

/-- The lifting calculation permits an arbitrary nonnegative entering
activity. The physical regulator remains derived from the running minimum. -/
theorem history_lift_dynamics {H : ℝ} (hH : 0 ≤ H) (nu : ℝ≥0)
    (w : C(HorizonTime H,ℝ)) (hw : 0 ≤ w ⟨0,le_rfl,hH⟩) :
    ScalarDynamics hH (decay nu (floorReflection (lift hH nu w))) w
      (fun s ↦ -(nu:ℝ)*(decay nu (floorReflection (lift hH nu w))).IccExtend hH s) := by
  let Z := lift hH (nu:ℝ) w
  let K := floorRegulatorCM Z
  let X := decay (nu:ℝ) (floorReflection Z)
  have hZ0 : Z ⟨0,le_rfl,hH⟩ = w ⟨0,le_rfl,hH⟩ := lift_zero hH nu w
  have hK0 : K ⟨0,le_rfl,hH⟩ = 0 :=
    (floorReflection_initial hH Z (hZ0.symm ▸ hw)).1
  have hX0 : X ⟨0,le_rfl,hH⟩ = w ⟨0,le_rfl,hH⟩ := by
    change Real.exp (-nu*0)*floorReflection Z ⟨0,le_rfl,hH⟩ = _
    rw [(floorReflection_initial hH Z (hZ0.symm ▸ hw)).2,hZ0]
    simp
  have hc : Continuous (fun s : ℝ ↦ -(nu:ℝ)*X.IccExtend hH s) := by fun_prop
  refine ⟨hc.intervalIntegrable _ _,
    ⟨lowerRegulator hH nu K,?_,lowerRegulator_monotone hH nu.coe_nonneg K
      (floorRegulator_monotone Z),?_,?_⟩,?_⟩
  · simp [lowerRegulator,decay,hK0]
  · intro a b hab hp
    apply lowerRegulator_flat hH nu K a b hab
    have he : K a=K b := floorRegulator_flat Z a b hab (by
      intro r hr
      have hh := hp r hr
      change 0 < Real.exp (-nu*r)*floorReflection Z r at hh
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hh)
    intro r hr
    exact le_antisymm ((floorRegulator_monotone Z hr.2).trans_eq he.symm)
      (floorRegulator_monotone Z hr.1)
  · intro t
    have hi : (∫ s in (0:ℝ)..(t:ℝ),-(nu:ℝ)*X.IccExtend hH s) =
        -(∫ s in (0:ℝ)..(t:ℝ),(nu:ℝ)*Real.exp (-nu*s)*Z.IccExtend hH s)-
        (∫ s in (0:ℝ)..(t:ℝ),(nu:ℝ)*(decay nu K).IccExtend hH s) := by
      rw [show -(∫ s in (0:ℝ)..(t:ℝ),(nu:ℝ)*Real.exp (-nu*s)*Z.IccExtend hH s)-
          (∫ s in (0:ℝ)..(t:ℝ),(nu:ℝ)*(decay nu K).IccExtend hH s) =
        -((∫ s in (0:ℝ)..(t:ℝ),(nu:ℝ)*Real.exp (-nu*s)*Z.IccExtend hH s)+
          (∫ s in (0:ℝ)..(t:ℝ),(nu:ℝ)*(decay nu K).IccExtend hH s)) by ring]
      rw [← intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun s : ℝ ↦
          (nu:ℝ)*Real.exp (-nu*s)*Z.IccExtend hH s)).intervalIntegrable 0 (t:ℝ))
        ((by fun_prop : Continuous (fun s : ℝ ↦
          (nu:ℝ)*(decay nu K).IccExtend hH s)).intervalIntegrable 0 (t:ℝ)),
        ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      let r : HorizonTime H := ⟨s,hs.1,hs.2.trans t.property.2⟩
      change -(nu:ℝ)*X.IccExtend hH s =
        -((nu:ℝ)*Real.exp (-nu*s)*Z.IccExtend hH s+
          (nu:ℝ)*(decay nu K).IccExtend hH s)
      rw [show X.IccExtend hH s=X r from Set.IccExtend_val hH X r,
        show Z.IccExtend hH s=Z r from Set.IccExtend_val hH Z r,
        show (decay nu K).IccExtend hH s=decay nu K r from Set.IccExtend_val hH (decay nu K) r]
      change -(nu:ℝ)*(Real.exp (-nu*s)*(Z r+K r)) =
        -((nu*Real.exp (-nu*s)*Z r)+(nu*(Real.exp (-nu*s)*K r)))
      ring
    have he := lift_resolvent hH (nu:ℝ) w t
    change Real.exp (-nu*t)*Z t+_ = w t at he
    change X t=X ⟨0,le_rfl,hH⟩+_+(w t-w ⟨0,le_rfl,hH⟩)+_
    rw [hX0,hi]
    change Real.exp (-nu*t)*(Z t+K t) = _+_+_+(Real.exp (-nu*t)*K t+_)
    linarith
  · intro t
    exact mul_nonneg (Real.exp_pos _).le (floorReflection_nonnegative Z t).2

/-- A native target is integrable because its full activity drift is
integrable and its actual activity is continuous. No frozen target is introduced. -/
theorem native_target_integrable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N) (i : Fin N) :
    IntervalIntegrable (D.scalarTarget h i) volume 0 H := by
  let x := pathCoordinate (D.response h) (.inr (.inl i))
  have hx := physical_scalar_dynamics D h i
  have hxi : IntervalIntegrable (x.IccExtend D.horizon_nonneg) volume 0 H :=
    (x.IccExtend D.horizon_nonneg).continuous.intervalIntegrable _ _
  have hi := (hx.integrable.div_const D.data.activity.ν).add hxi
  convert hi using 1
  ext s
  dsimp only [x]
  field_simp [ne_of_gt D.data.activity.ν_pos]
  ring

/-- This driver keeps the original innovation and the actual complete
target, including the full pool and continuing learned writers. -/
def historyDriver {H : ℝ} (hH : 0 ≤ H) (nu start : ℝ)
    (w : C(HorizonTime H,ℝ)) (target : ℝ → ℝ)
    (ht : IntervalIntegrable target volume 0 H) : C(HorizonTime H,ℝ) :=
  ⟨fun t ↦ start+(w t-w ⟨0,le_rfl,hH⟩)+nu*∫ s in (0:ℝ)..(t:ℝ),target s,
    (by
      have hp : ContinuousOn (fun r ↦ ∫ s in (0:ℝ)..r,target s) (Icc (0:ℝ) H) :=
        by
          have hi : IntegrableOn target (uIcc (0:ℝ) H) := by
            rw [uIcc_of_le hH]
            exact (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp ht
          simpa only [uIcc_of_le hH] using intervalIntegral.continuousOn_primitive_interval hi
      exact (continuous_const.add (w.continuous.sub continuous_const)).add
        (continuous_const.mul (hp.comp_continuous continuous_subtype_val (fun t ↦ t.property))))⟩

theorem historyDriver_initial {H : ℝ} (hH : 0 ≤ H) (nu start : ℝ)
    (w : C(HorizonTime H,ℝ)) (target : ℝ → ℝ)
    (ht : IntervalIntegrable target volume 0 H) :
    historyDriver hH nu start w target ht ⟨0,le_rfl,hH⟩ = start := by
  simp [historyDriver]

/-- Moving-target scalar dynamics are exactly zero-target dynamics
after absorbing the actual target's primitive into the SAME innovation. -/
theorem native_absorb_target {H : ℝ} (hH : 0 ≤ H) (nu : ℝ≥0)
    (x w : C(HorizonTime H,ℝ)) (target : ℝ → ℝ)
    (ht : IntervalIntegrable target volume 0 H)
    (hx : ScalarDynamics hH x w (fun s ↦ nu*(target s-x.IccExtend hH s))) :
    ScalarDynamics hH x (historyDriver hH nu (x ⟨0,le_rfl,hH⟩) w target ht)
      (fun s ↦ -(nu:ℝ)*x.IccExtend hH s) := by
  have hxc : Continuous (fun s : ℝ ↦ -(nu:ℝ)*x.IccExtend hH s) := by fun_prop
  obtain ⟨k,hk0,hkm,hkf,hke⟩ := hx.regulator
  refine ⟨hxc.intervalIntegrable _ _,⟨k,hk0,hkm,hkf,?_⟩,hx.nonnegative⟩
  intro t
  have hti := ht.mono_set (by
    rw [uIcc_of_le t.property.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2)
  have hxi := (x.IccExtend hH).continuous.intervalIntegrable (μ := volume) 0 (t:ℝ)
  have hi : (∫ s in (0:ℝ)..(t:ℝ),(nu:ℝ)*(target s-x.IccExtend hH s)) =
      nu*(∫ s in (0:ℝ)..(t:ℝ),target s)+
        (∫ s in (0:ℝ)..(t:ℝ),-(nu:ℝ)*x.IccExtend hH s) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hti hxi,
      intervalIntegral.integral_const_mul]
    ring
  have he := hke t
  rw [hi] at he
  rw [historyDriver_initial]
  change x t = _+_+(x ⟨0,le_rfl,hH⟩+(w t-w ⟨0,le_rfl,hH⟩)+
    nu*(∫ s in (0:ℝ)..(t:ℝ),target s)-x ⟨0,le_rfl,hH⟩)+_
  linarith

/-- Exact minimal reflected history for a moving target. The only
equation premise here is the scalar equation already proved for the native run. -/
theorem scalar_history_identity {H : ℝ} (hH : 0 ≤ H) (nu : ℝ≥0)
    (x w : C(HorizonTime H,ℝ)) (target : ℝ → ℝ)
    (ht : IntervalIntegrable target volume 0 H)
    (hx : ScalarDynamics hH x w (fun s ↦ nu*(target s-x.IccExtend hH s))) :
    x = decay nu (floorReflection
      (lift hH nu (historyDriver hH nu (x ⟨0,le_rfl,hH⟩) w target ht))) := by
  let W := historyDriver hH nu (x ⟨0,le_rfl,hH⟩) w target ht
  let y := decay nu (floorReflection (lift hH nu W))
  have hx' := native_absorb_target hH nu x w target ht hx
  have hy := history_lift_dynamics hH nu W (by
    rw [historyDriver_initial]
    exact hx.nonnegative _)
  have hy0 : y ⟨0,le_rfl,hH⟩ = x ⟨0,le_rfl,hH⟩ := by
    change Real.exp (-nu*0)*floorReflection (lift hH nu W) ⟨0,le_rfl,hH⟩ = _
    rw [(floorReflection_initial hH _ (by
      rw [lift_zero,historyDriver_initial]
      exact hx.nonnegative _)).2,lift_zero,historyDriver_initial]
    simp
  ext t
  apply le_antisymm
  · apply scalar_same_innovation_order hH x y W _ _ hx' hy t (by rw [hy0])
    intro s _ hxy
    change -(nu:ℝ)*Set.IccExtend hH x (s:ℝ) ≤ -(nu:ℝ)*Set.IccExtend hH y (s:ℝ)
    rw [Set.IccExtend_val,Set.IccExtend_val]
    exact mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr nu.coe_nonneg)
  · apply scalar_same_innovation_order hH y x W _ _ hy hx' t (by rw [hy0])
    intro s _ hxy
    change -(nu:ℝ)*Set.IccExtend hH y (s:ℝ) ≤ -(nu:ℝ)*Set.IccExtend hH x (s:ℝ)
    rw [Set.IccExtend_val,Set.IccExtend_val]
    exact mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr nu.coe_nonneg)

/-- The complete target primitive has the stated exponential transform.
Absolute continuity supplies integration by parts even at input/focus jumps. -/
theorem target_primitive_lift {H : ℝ} (hH : 0 ≤ H) (nu : ℝ)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H)
    (t : HorizonTime H) :
    Real.exp (nu*t)*(∫ s in (0:ℝ)..(t:ℝ),target s)-
      (∫ s in (0:ℝ)..(t:ℝ),nu*Real.exp (nu*s)*(∫ r in (0:ℝ)..s,target r)) =
        ∫ s in (0:ℝ)..(t:ℝ),Real.exp (nu*s)*target s := by
  have hti := ht.mono_set (by
    rw [uIcc_of_le t.property.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2)
  have he : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (nu*s)) 0 (t:ℝ) :=
    by
      have hc : ContDiffOn ℝ 1 (fun s : ℝ ↦ Real.exp (nu*s)) (uIcc (0:ℝ) (t:ℝ)) :=
        (by fun_prop : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (nu*s))).contDiffOn
      exact hc.absolutelyContinuousOnInterval
  have hp := hti.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hparts := he.integral_deriv_mul_eq_sub hp
  have hd : ∀ᵐ s,s ∈ uIoc (0:ℝ) (t:ℝ) →
      deriv (fun r : ℝ ↦ Real.exp (nu*r)) s * (∫ r in (0:ℝ)..s,target r)+
        Real.exp (nu*s)*deriv (fun r ↦ ∫ q in (0:ℝ)..r,target q) s =
      nu*Real.exp (nu*s)*(∫ r in (0:ℝ)..s,target r)+Real.exp (nu*s)*target s := by
    filter_upwards [hti.ae_hasDerivAt_integral] with s hs hst
    have hprim := hs (uIoc_subset_uIcc hst) 0 left_mem_uIcc
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (nu*r)) (Real.exp (nu*s)*nu) s := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id s).const_mul nu).exp
    rw [hexp.deriv,hprim.deriv]
    ring
  rw [intervalIntegral.integral_congr_ae hd] at hparts
  have hi1 : IntervalIntegrable
      (fun s ↦ nu*Real.exp (nu*s)*(∫ r in (0:ℝ)..s,target r)) volume 0 (t:ℝ) :=
    (he.continuousOn.const_mul nu |>.mul hp.continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s ↦ Real.exp (nu*s)*target s) volume 0 (t:ℝ) :=
    hti.continuousOn_mul he.continuousOn
  rw [intervalIntegral.integral_add hi1 hi2] at hparts
  simp only [intervalIntegral.integral_same,mul_zero,sub_zero] at hparts
  linarith

/-- Expansion of the lifted target-absorbed driver into LM1.1's
entering activity, exponential target integral and weighted own innovation. -/
theorem historyDriver_lift_formula {H : ℝ} (hH : 0 ≤ H) (nu start : ℝ)
    (w : C(HorizonTime H,ℝ)) (target : ℝ → ℝ)
    (ht : IntervalIntegrable target volume 0 H) (t : HorizonTime H) :
    lift hH nu (historyDriver hH nu start w target ht) t =
      start+nu*(∫ s in (0:ℝ)..(t:ℝ),Real.exp (nu*s)*target s)+lift hH nu w t-
        w ⟨0,le_rfl,hH⟩ := by
  let J : ℝ → ℝ := fun s ↦ ∫ r in (0:ℝ)..s,target r
  have hti := ht.mono_set (by
    rw [uIcc_of_le t.property.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2)
  have hJc : ContinuousOn J (uIcc (0:ℝ) (t:ℝ)) :=
    (hti.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have hn : Continuous (fun s : ℝ ↦ nu*Real.exp (nu*s)) := by fun_prop
  have hw : Continuous (fun s : ℝ ↦ nu*Real.exp (nu*s)*w.IccExtend hH s) := by fun_prop
  have hJi : IntervalIntegrable (fun s ↦ nu*Real.exp (nu*s)*J s) volume 0 (t:ℝ) :=
    (hn.continuousOn.mul hJc).intervalIntegrable
  have hnint : (∫ s in (0:ℝ)..(t:ℝ),nu*Real.exp (nu*s)) = Real.exp (nu*t)-1 := by
    have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ Real.exp (nu*r))
        (nu*Real.exp (nu*s)) s := by
      simpa only [id_eq,mul_one,mul_comm] using ((hasDerivAt_id s).const_mul nu).exp
    simpa only [mul_zero,Real.exp_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hn.intervalIntegrable (μ := volume) 0 (t:ℝ))
  have hi : (∫ s in (0:ℝ)..(t:ℝ),nu*Real.exp (nu*s)*
      (historyDriver hH nu start w target ht).IccExtend hH s) =
      (start-w ⟨0,le_rfl,hH⟩)*(Real.exp (nu*t)-1)+
      (∫ s in (0:ℝ)..(t:ℝ),nu*Real.exp (nu*s)*w.IccExtend hH s)+
      nu*(∫ s in (0:ℝ)..(t:ℝ),nu*Real.exp (nu*s)*J s) := by
    calc
      _ = ∫ s in (0:ℝ)..(t:ℝ),
          ((start-w ⟨0,le_rfl,hH⟩)*(nu*Real.exp (nu*s))+
            nu*Real.exp (nu*s)*w.IccExtend hH s)+nu*(nu*Real.exp (nu*s)*J s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le t.property.1] at hs
        let r : HorizonTime H := ⟨s,hs.1,hs.2.trans t.property.2⟩
        change nu*Real.exp (nu*s)*(historyDriver hH nu start w target ht).IccExtend hH s =
          (start-w ⟨0,le_rfl,hH⟩)*(nu*Real.exp (nu*s))+
            nu*Real.exp (nu*s)*w.IccExtend hH s+nu*(nu*Real.exp (nu*s)*J s)
        rw [show (historyDriver hH nu start w target ht).IccExtend hH s =
          historyDriver hH nu start w target ht r from
            Set.IccExtend_val hH (historyDriver hH nu start w target ht) r,
          show w.IccExtend hH s=w r from Set.IccExtend_val hH w r]
        change nu*Real.exp (nu*s)*(start+(w r-w ⟨0,le_rfl,hH⟩)+nu*J s) = _
        ring
      _ = _ := by
        have hc : (∫ s in (0:ℝ)..(t:ℝ),(start-w ⟨0,le_rfl,hH⟩)*(nu*Real.exp (nu*s))) =
            (start-w ⟨0,le_rfl,hH⟩)*(Real.exp (nu*t)-1) := by
          rw [intervalIntegral.integral_const_mul,hnint]
        have hj : (∫ s in (0:ℝ)..(t:ℝ),nu*(nu*Real.exp (nu*s)*J s)) =
            nu*(∫ s in (0:ℝ)..(t:ℝ),nu*Real.exp (nu*s)*J s) :=
          intervalIntegral.integral_const_mul _ _
        rw [intervalIntegral.integral_add
          (((hn.intervalIntegrable (μ := volume) 0 (t:ℝ)).const_mul _).add
            (hw.intervalIntegrable _ _)) (hJi.const_mul nu),
          intervalIntegral.integral_add
            ((hn.intervalIntegrable (μ := volume) 0 (t:ℝ)).const_mul _) (hw.intervalIntegrable _ _),
          hc,hj]
  change Real.exp (nu*t)*(start+(w t-w ⟨0,le_rfl,hH⟩)+nu*J t)-_ =
    start+nu*(∫ s in (0:ℝ)..(t:ℝ),Real.exp (nu*s)*target s)+
      (Real.exp (nu*t)*w t-_)-w ⟨0,le_rfl,hH⟩
  rw [hi]
  have hp := target_primitive_lift hH nu target ht t
  change Real.exp (nu*t)*J t-(∫ s in (0:ℝ)..(t:ℝ),nu*Real.exp (nu*s)*J s) = _ at hp
  linear_combination nu*hp

/-- The already constructed regulator is the transformed running
negative minimum, including a zero minimum and a zero horizon. -/
theorem history_regulator_inf {H : ℝ} (hH : 0 ≤ H) (Z : C(HorizonTime H,ℝ))
    (t : HorizonTime H) :
    floorRegulator Z t = -min 0 (sInf (Z '' Icc ⟨0,le_rfl,hH⟩ t)) := by
  let a : HorizonTime H := ⟨0,le_rfl,hH⟩
  have hat : a ≤ t := t.property.1
  have hc : IsCompact (Icc a t) := isClosed_Icc.isCompact
  obtain ⟨s,hs,hmin⟩ := hc.exists_isMinOn
    (nonempty_Icc.mpr hat) Z.continuous.continuousOn
  have hne : (Z '' Icc a t).Nonempty := ⟨Z s,⟨s,hs,rfl⟩⟩
  have hb : BddBelow (Z '' Icc a t) := (hc.image Z.continuous).bddBelow
  have hinf : sInf (Z '' Icc a t)=Z s := le_antisymm
    (csInf_le hb ⟨s,hs,rfl⟩) (le_csInf hne (by rintro y ⟨r,hr,rfl⟩; exact hmin hr))
  change floorRegulator Z t = -min 0 (sInf (Z '' Icc a t))
  rw [hinf]
  have hreg : floorRegulator Z t=max (-(Z s)) 0 := by
    apply le_antisymm
    · apply floorRegulator_le Z t (le_max_right _ _)
      intro r hrt
      exact (neg_le_neg (hmin ⟨r.property.1,hrt⟩)).trans (le_max_left _ _)
    · exact floorRegulator_ge Z s t hs.2
  rw [hreg]
  by_cases hz : 0 ≤ Z s
  · rw [max_eq_right (neg_nonpos.mpr hz),min_eq_left hz,neg_zero]
  · have hn : Z s ≤ 0 := le_of_not_ge hz
    rw [max_eq_left (neg_nonneg.mpr hn),min_eq_right hn]

/-- The native finite full-history Z, with the target and input read
on the very coupled response whose activity is being represented. -/
def nativeHistoryZ {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N) (i : Fin N) :
    C(HorizonTime H,ℝ) :=
  lift D.horizon_nonneg D.data.activity.ν
    (historyDriver D.horizon_nonneg D.data.activity.ν (mindActivity D.start.val i)
      (pathCoordinate D.driver (.inr (.inl i))) (D.scalarTarget h i)
      (native_target_integrable D h i))

theorem native_history_Z_formula {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N) (i : Fin N)
    (t : HorizonTime H) :
    nativeHistoryZ D h i t = mindActivity D.start.val i+
      D.data.activity.ν*(∫ s in (0:ℝ)..(t:ℝ),Real.exp (D.data.activity.ν*s)*D.scalarTarget h i s)+
      lift D.horizon_nonneg D.data.activity.ν (pathCoordinate D.driver (.inr (.inl i))) t := by
  rw [nativeHistoryZ,historyDriver_lift_formula]
  have hw0 : pathCoordinate D.driver (.inr (.inl i)) ⟨0,le_rfl,D.horizon_nonneg⟩=0 := by
    change D.driver ⟨0,le_rfl,D.horizon_nonneg⟩ (.inr (.inl i))=0
    rw [D.driver_zero]
    rfl
  rw [hw0,sub_zero]

/-- Identification uses the constructed native scalar equation. No
desired terminal formula, unreflected proxy or held target is a premise. -/
theorem native_history_activity {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N) (i : Fin N)
    (t : HorizonTime H) :
    mindActivity (D.response h t) i =
      Real.exp (-D.data.activity.ν*t)*
        (nativeHistoryZ D h i t+floorRegulator (nativeHistoryZ D h i) t) := by
  have hx := scalar_history_identity D.horizon_nonneg
    (⟨D.data.activity.ν,D.data.activity.ν_pos.le⟩ : ℝ≥0)
    (pathCoordinate (D.response h) (.inr (.inl i)))
    (pathCoordinate D.driver (.inr (.inl i))) (D.scalarTarget h i)
    (native_target_integrable D h i) (physical_scalar_dynamics D h i)
  have hzero : pathCoordinate (D.response h) (.inr (.inl i)) ⟨0,le_rfl,D.horizon_nonneg⟩=
      mindActivity D.start.val i :=
    congrArg (fun z ↦ mindActivity z i) (physical_response_spec D h).1
  rw [hzero] at hx
  exact congrArg (fun p : C(HorizonTime H,ℝ) ↦ p t) hx

end
end MindFormal.Logic
