import MindFormal.Run.ActualScalarPaths
import MindFormal.Tools.DampedHistory
import MindFormal.Chapters.Ch02.WeightedPushMeasures

set_option linter.style.header false
set_option linter.style.whitespace false

/-! RP3's pathwise convolution, before taking expectations. The target
is the complete native normalized target and the push is the physical
response's own regulator. This file does not claim the remaining stochastic
Fubini and whole signed-mean-measure assembly. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Integration by parts against the decaying exponential. The path
may be an innovation or a finite-variation boundary push. -/
def rpDecayingVariation (nu : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  a t-nu*∫ s in (0:ℝ)..t,Real.exp (-nu*(t-s))*a s

theorem rpDecayingVariation_add {H : ℝ} (nu : ℝ) (a b : ℝ → ℝ)
    (ha : ContinuousOn a (uIcc 0 H)) (hb : ContinuousOn b (uIcc 0 H)) :
    rpDecayingVariation nu (fun s ↦ a s+b s) H =
      rpDecayingVariation nu a H+rpDecayingVariation nu b H := by
  have hia : IntervalIntegrable (fun s ↦ Real.exp (-nu*(H-s))*a s) volume 0 H :=
    ha.intervalIntegrable.continuousOn_mul (by fun_prop)
  have hib : IntervalIntegrable (fun s ↦ Real.exp (-nu*(H-s))*b s) volume 0 H :=
    hb.intervalIntegrable.continuousOn_mul (by fun_prop)
  unfold rpDecayingVariation
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add hia hib]
  ring

/-- The signed variant retains subtraction of a cap push. There is
therefore no universal positive-bias conclusion on a capped domain. -/
theorem rpDecayingVariation_sub {H : ℝ} (nu : ℝ) (a b : ℝ → ℝ)
    (ha : ContinuousOn a (uIcc 0 H)) (hb : ContinuousOn b (uIcc 0 H)) :
    rpDecayingVariation nu (fun s ↦ a s-b s) H =
      rpDecayingVariation nu a H-rpDecayingVariation nu b H := by
  have hia : IntervalIntegrable (fun s ↦ Real.exp (-nu*(H-s))*a s) volume 0 H :=
    ha.intervalIntegrable.continuousOn_mul (by fun_prop)
  have hib : IntervalIntegrable (fun s ↦ Real.exp (-nu*(H-s))*b s) volume 0 H :=
    hb.intervalIntegrable.continuousOn_mul (by fun_prop)
  unfold rpDecayingVariation
  simp_rw [show ∀ s : ℝ,Real.exp (-nu*(H-s))*(a s-b s)=
    Real.exp (-nu*(H-s))*a s-Real.exp (-nu*(H-s))*b s from fun _ ↦ mul_sub _ _ _]
  rw [intervalIntegral.integral_sub hia hib]
  ring

/-- Exact damped integral identity, allowing arbitrary continuous
innovations and boundary terms. No derivative or variation norm of the
innovation is used. -/
theorem rp_damped_convolution {nu H : ℝ} (hn : 0 < nu) (hH : 0 ≤ H)
    (x a target : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 H))
    (ha : ContinuousOn a (Icc 0 H)) (ha0 : a 0=0)
    (ht : IntervalIntegrable target volume 0 H)
    (heq : ∀ t ∈ Icc (0:ℝ) H,
      x t=x 0+(∫ s in (0:ℝ)..t,nu*(target s-x s))+a t) :
    x H=expConv nu (x 0) target H+rpDecayingVariation nu a H := by
  have hi := damped_history_from_origin hn hH x a target hx ha ha0 ht heq
  have hai : IntervalIntegrable a volume 0 H := ha.intervalIntegrable_of_Icc hH
  have hit : IntervalIntegrable (fun s ↦ Real.exp (-nu*(H-s))*target s) volume 0 H :=
    ht.continuousOn_mul (by fun_prop)
  have hia : IntervalIntegrable (fun s ↦ Real.exp (-nu*(H-s))*a s) volume 0 H :=
    hai.continuousOn_mul (by fun_prop)
  rw [expConv_eq] at hi ⊢
  simp_rw [show ∀ s : ℝ,Real.exp (-nu*(H-s))*(target s-a s)=
    Real.exp (-nu*(H-s))*target s-Real.exp (-nu*(H-s))*a s from fun _ ↦ mul_sub _ _ _] at hi
  rw [intervalIntegral.integral_sub hit hia] at hi
  unfold rpDecayingVariation
  linarith

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The actual finite response's continuous minimal floor push. -/
def rpNativePush (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N)
    (i : Fin N) : C(HorizonTime H,ℝ) :=
  ⟨fun t ↦ D.regulator h t i,(physical_regulator_properties D h i).2.1⟩

theorem rpNativePush_zero (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N)
    (i : Fin N) : rpNativePush D h i ⟨0,le_rfl,D.horizon_nonneg⟩=0 :=
  (physical_regulator_properties D h i).1

theorem rpNativePush_monotone (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N)
    (i : Fin N) : Monotone (rpNativePush D h i) :=
  (physical_regulator_properties D h i).2.2.1

/-- Integrability of the actual target follows from the complete
activity equation and continuous activity, even with measurable input
and endogenous native focus switches. -/
theorem rpNativeTarget_integrable (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (i : Fin N) :
    IntervalIntegrable (D.scalarTarget h i) volume 0 H := by
  let x := pathCoordinate (D.response h) (.inr (.inl i))
  have hd := physical_scalar_dynamics D h i
  have hi := (hd.integrable.div_const D.data.activity.ν).add
    ((x.IccExtend D.horizon_nonneg).continuous.intervalIntegrable (μ := volume) 0 H)
  convert hi using 1
  ext s
  dsimp only [x]
  field_simp [ne_of_gt D.data.activity.ν_pos]
  ring

/-- RP3 pathwise on the actual finite native response, with complete
moving target, arbitrary entering bank and the original innovation. The
regulator is obtained from the physical construction, not supplied. -/
theorem rpNative_convolution (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (i : Fin N) :
    let x := pathCoordinate (D.response h) (.inr (.inl i))
    let w := pathCoordinate D.driver (.inr (.inl i))
    x ⟨H,D.horizon_nonneg,le_rfl⟩ =
      expConv D.data.activity.ν (mindActivity D.start.val i) (D.scalarTarget h i) H+
      rpDecayingVariation D.data.activity.ν (w.IccExtend D.horizon_nonneg) H+
      rpDecayingVariation D.data.activity.ν
        ((rpNativePush D h i).IccExtend D.horizon_nonneg) H := by
  intro x w
  let k := rpNativePush D h i
  let a := fun s ↦ w.IccExtend D.horizon_nonneg s+k.IccExtend D.horizon_nonneg s
  have hx0 : x ⟨0,le_rfl,D.horizon_nonneg⟩=mindActivity D.start.val i :=
    congrArg (fun z ↦ mindActivity z i) (physical_response_spec D h).1
  have hw0 : w ⟨0,le_rfl,D.horizon_nonneg⟩=0 :=
    congrFun D.driver_zero (.inr (.inl i))
  have ha0 : a 0=0 := by
    dsimp [a]
    rw [Set.IccExtend_val D.horizon_nonneg w ⟨0,le_rfl,D.horizon_nonneg⟩,
      Set.IccExtend_val D.horizon_nonneg k ⟨0,le_rfl,D.horizon_nonneg⟩,
      hw0,rpNativePush_zero]
    norm_num
  have heq : ∀ t ∈ Icc (0:ℝ) H,x.IccExtend D.horizon_nonneg t =
      x.IccExtend D.horizon_nonneg 0+
      (∫ s in (0:ℝ)..t,D.data.activity.ν*
        (D.scalarTarget h i s-x.IccExtend D.horizon_nonneg s))+a t := by
    intro t ht
    have he := physical_response_activity D h ⟨t,ht⟩ i
    dsimp [a]
    rw [Set.IccExtend_val D.horizon_nonneg x ⟨t,ht⟩,
      Set.IccExtend_val D.horizon_nonneg x ⟨0,le_rfl,D.horizon_nonneg⟩,
      Set.IccExtend_val D.horizon_nonneg w ⟨t,ht⟩,
      Set.IccExtend_val D.horizon_nonneg k ⟨t,ht⟩,hx0]
    simpa only [x,w,k,rpNativePush,pathCoordinate,ContinuousMap.coe_mk,add_assoc] using! he
  have hh := rp_damped_convolution D.data.activity.ν_pos D.horizon_nonneg
    (x.IccExtend D.horizon_nonneg) a (D.scalarTarget h i)
    (x.IccExtend D.horizon_nonneg).continuous.continuousOn
    (by dsimp [a]; fun_prop) ha0 (rpNativeTarget_integrable D h i) heq
  change x.IccExtend D.horizon_nonneg H=expConv D.data.activity.ν
    (x.IccExtend D.horizon_nonneg 0) (D.scalarTarget h i) H+_ at hh
  have hxe : x.IccExtend D.horizon_nonneg H=x ⟨H,D.horizon_nonneg,le_rfl⟩ :=
    Set.IccExtend_val D.horizon_nonneg x ⟨H,D.horizon_nonneg,le_rfl⟩
  have hxz : x.IccExtend D.horizon_nonneg 0=x ⟨0,le_rfl,D.horizon_nonneg⟩ :=
    Set.IccExtend_val D.horizon_nonneg x ⟨0,le_rfl,D.horizon_nonneg⟩
  rw [hxe,hxz,hx0] at hh
  have hsplit := rpDecayingVariation_add (H := H) D.data.activity.ν
    (w.IccExtend D.horizon_nonneg) (k.IccExtend D.horizon_nonneg)
    (w.IccExtend D.horizon_nonneg).continuous.continuousOn
    (k.IccExtend D.horizon_nonneg).continuous.continuousOn
  rw [hsplit] at hh
  linarith

/-- A monotone zero-start floor push has a nonnegative discounted
contribution. It vanishes at an endpoint exactly when no push has
accumulated anywhere in that prefix. -/
theorem rp_push_contribution {nu H : ℝ} (hn : 0 < nu) (hH : 0 ≤ H)
    (k : ℝ → ℝ) (hk : ContinuousOn k (Icc 0 H)) (hk0 : k 0=0)
    (hkm : MonotoneOn k (Icc 0 H)) :
    Real.exp (-nu*H)*k H ≤ rpDecayingVariation nu k H ∧
      0 ≤ rpDecayingVariation nu k H ∧
      (rpDecayingVariation nu k H=0 ↔ ∀ t ∈ Icc (0:ℝ) H,k t=0) := by
  have hkH : 0 ≤ k H := by simpa [hk0] using hkm ⟨le_rfl,hH⟩ ⟨hH,le_rfl⟩ hH
  have hb : (∫ s in (0:ℝ)..H,Real.exp (-nu*(H-s))*k s) ≤
      ∫ s in (0:ℝ)..H,Real.exp (-nu*(H-s))*k H := by
    apply intervalIntegral.integral_mono_on hH
      ((hk.intervalIntegrable_of_Icc hH).continuousOn_mul (by fun_prop))
      ((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-nu*(H-s))*k H)).intervalIntegrable _ _)
    intro s hs
    exact mul_le_mul_of_nonneg_left (hkm hs ⟨hH,le_rfl⟩ hs.2) (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const] at hb
  have he := expKernel_integral hn H
  have hlo : Real.exp (-nu*H)*k H ≤ rpDecayingVariation nu k H := by
    have hh := mul_le_mul_of_nonneg_left hb hn.le
    unfold rpDecayingVariation
    nlinarith [he]
  refine ⟨hlo,(mul_nonneg (Real.exp_pos _).le hkH).trans hlo,?_⟩
  constructor
  · intro hz t ht
    have hend : k H=0 := by nlinarith [Real.exp_pos (-nu*H)]
    have h1 := hkm ⟨le_rfl,hH⟩ ht ht.1
    have h2 := hkm ht ⟨hH,le_rfl⟩ ht.2
    rw [hk0] at h1
    rw [hend] at h2
    exact le_antisymm h2 h1
  · intro hz
    unfold rpDecayingVariation
    rw [hz H ⟨hH,le_rfl⟩]
    have hi : (∫ s in (0:ℝ)..H,Real.exp (-nu*(H-s))*k s)=0 := by
      calc
        _ = ∫ _s in (0:ℝ)..H,(0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          change Real.exp (-nu*(H-s))*k s=0
          rw [uIcc_of_le hH] at hs
          rw [hz s hs,mul_zero]
        _ = 0 := by simp
    rw [hi]
    ring

end
end MindFormal
