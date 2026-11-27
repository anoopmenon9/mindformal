import MindFormal.Chapters.Ch08.A695LearningValue.BankRate
import MindFormal.Chapters.Ch08.HistoryBank
import MindFormal.Tools.A695LearningValue.FiniteAC

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def nativeBank (G : PhysicalGlobalData N n T Λ) (b : Fin n) (a : T) (t : ℝ) :
    EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ mindValue (G.state t) i b a)

def nativePresence (G : PhysicalGlobalData N n T Λ) (t : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ G.data.presence (mindTrace (G.state t) i))

def nativePresenceRate (G : PhysicalGlobalData N n T Λ) (t : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ assembledPresenceRate G.data (G.state t) i)

def nativeDelivery (G : PhysicalGlobalData N n T Λ) (b : Fin n) (t : ℝ) : ℝ :=
  G.data.reward (G.input t) b

theorem native_bank_continuous (G : PhysicalGlobalData N n T Λ) (b : Fin n) (a : T) :
    Continuous (nativeBank G b a) := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
    (continuous_apply _).comp G.state.continuous)

theorem native_presence_continuous (G : PhysicalGlobalData N n T Λ) :
    Continuous (nativePresence G) ∧ Continuous (nativePresenceRate G) := by
  constructor
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      presence_path_continuous G.data G.regular G.state G.state.continuous
        (fun t ↦ (G.realPath t).property.2) i)
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      presenceRate_path_continuous G.data G.regular G.state G.state.continuous
        (fun t ↦ (G.realPath t).property.2) i)

theorem native_bank_ac (G : PhysicalGlobalData N n T Λ) (b : Fin n) (a : T)
    (hzero : ∀ t i, G.driver t (.inr (.inr (.inl (i, b, a)))) = 0)
    {H : ℝ} (hH : 0 ≤ H) :
    AbsolutelyContinuousOnInterval (nativeBank G b a) 0 H := by
  apply ac_toLp
  intro i
  let f := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
    (.inr (.inr (.inl (i, b, a))))
  have hf : IntervalIntegrable f volume 0 H :=
    physicalGlobal_drift_coordinate_integrable G _ le_rfl hH
  have hac := (LipschitzWith.const (mindValue (G.state 0) i b a)).lipschitzOnWith.absolutelyContinuousOnInterval.fun_add
    (hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  apply hac.congr
  intro t ht
  rw [uIcc_of_le hH] at ht
  have he := actual_value_accounting G t ht.1 i b a
  rw [hzero, add_zero] at he
  dsimp only [f]
  simp only [valueDrift_eq]
  linarith only [he]

theorem native_residual (G : PhysicalGlobalData N n T Λ) (b : Fin n) (a : T) (t : ℝ) :
    assembledResidual G.data (G.input t) (G.state t) a b =
      endogenousResidual (G.data.τ a) (nativeBank G b a) (nativePresence G)
        (nativePresenceRate G) (nativeDelivery G b) t := by
  simp only [endogenousResidual, nativeBank, nativePresence, nativePresenceRate,
    EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply, star_trivial,
    nativeDelivery, assembledResidual, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_div]
  have h1 : (∑ x, assembledPresenceRate G.data (G.state t) x *
      mindValue (G.state t) x b a) =
      ∑ x, mindValue (G.state t) x b a * assembledPresenceRate G.data (G.state t) x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : (∑ x, G.data.presence (mindTrace (G.state t) x) / G.data.τ a *
      mindValue (G.state t) x b a) =
      ∑ x, mindValue (G.state t) x b a * G.data.presence (mindTrace (G.state t) x) /
        G.data.τ a := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]
  ring

theorem native_bank_derivative (G : PhysicalGlobalData N n T Λ) (b : Fin n) (a : T)
    (hzero : ∀ t i, G.driver t (.inr (.inr (.inl (i, b, a)))) = 0)
    (hresponse : ∀ z, G.data.response z b = z b) :
    ∀ᵐ t, t ∈ Ioi (0 : ℝ) → HasDerivAt (nativeBank G b a)
      ((G.data.η b * endogenousResidual (G.data.τ a) (nativeBank G b a)
        (nativePresence G) (nativePresenceRate G) (nativeDelivery G b) t) •
          nativePresence G t) t := by
  let f := fun i s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
    (.inr (.inr (.inl (i, b, a))))
  have he (i : Fin N) (t : ℝ) (ht : 0 ≤ t) :
      mindValue (G.state t) i b a = mindValue (G.state 0) i b a + ∫ s in (0 : ℝ)..t, f i s := by
    have h := actual_value_accounting G t ht i b a
    rw [hzero, add_zero] at h
    simpa only [f, valueDrift_eq, add_comm] using sub_eq_iff_eq_add.mp h
  have ha : ∀ᵐ t, ∀ (m : ℕ) (i : Fin N), t ∈ uIcc (0 : ℝ) (m + 1) →
      HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, f i r) (f i t) t := by
    apply ae_all_iff.mpr
    intro m
    apply ae_all_iff.mpr
    intro i
    have hf : IntervalIntegrable (f i) volume 0 (m + 1) :=
      physicalGlobal_drift_coordinate_integrable G _ le_rfl (by positivity)
    filter_upwards [hf.ae_hasDerivAt_integral] with t h ht
    exact h ht 0 left_mem_uIcc
  filter_upwards [ha] with t h ht
  obtain ⟨m, hm⟩ := exists_nat_gt t
  have hd (i : Fin N) : HasDerivAt (fun s ↦ mindValue (G.state s) i b a) (f i t) t := by
    have hmem : t ∈ uIcc (0 : ℝ) (m + 1) := by
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ m + 1)]
      exact ⟨ht.le, by linarith⟩
    have hd := (h m i hmem).const_add (mindValue (G.state 0) i b a)
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact he i s hs.le
  let lift := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap
  have hdv := lift.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hd)
  apply hdv.congr_deriv
  ext i
  change f i t = (G.data.η b * endogenousResidual (G.data.τ a)
    (nativeBank G b a) (nativePresence G) (nativePresenceRate G)
    (nativeDelivery G b) t) * G.data.presence (mindTrace (G.state t) i)
  dsimp only [f]
  rw [valueDrift_eq, hresponse, native_residual G b a t]
  ring

theorem native_input_measurable (G : PhysicalGlobalData N n T Λ) : Measurable G.input := by
  classical
  let cover : ∀ t : ℝ, ∃ m : ℕ, max t 0 ≤ (m : ℝ) :=
    fun t ↦ exists_nat_ge (max t 0)
  let input := fun (m : ℕ) ↦ (G.toFinite (m : ℝ≥0)).world.input
    ((G.toFinite (m : ℝ≥0)).coupledHistory false).val
  have hm (m : ℕ) : Measurable (input m) :=
    G.measurable _ ((G.toFinite (m : ℝ≥0)).coupledHistory false).property
  have he (m : ℕ) (t : ℝ) (ht : max t 0 ≤ (m : ℝ)) : input m t = G.input t := by
    by_cases ht0 : 0 ≤ t
    · exact (physicalGlobal_input_eq G (m : ℝ≥0) t
        ⟨ht0, (le_max_left t 0).trans ht⟩).symm
    · have h := physicalGlobal_input_eq G (m : ℝ≥0) 0 ⟨le_rfl, by positivity⟩
      have hz : t.toNNReal = 0 := Real.toNNReal_of_nonpos (le_of_not_ge ht0)
      have hneg : G.input t = G.input 0 := by
        change G.read (max t 0) (actionPast (max t 0)
          ((G.toFinite t.toNNReal).coupledHistory false).val) = _
        rw [hz, max_eq_right (le_of_not_ge ht0)]
        simp only [PhysicalGlobalData.input, max_self]
        exact congrArg (fun h : ℝ≥0 ↦ G.read 0
          (actionPast 0 ((G.toFinite h).coupledHistory false).val))
            Real.toNNReal_zero.symm
      rw [hneg]
      change (G.toFinite (m : ℝ≥0)).world.input
        ((G.toFinite (m : ℝ≥0)).coupledHistory false).val t = G.input 0
      rw [show (G.toFinite (m : ℝ≥0)).world.input
          ((G.toFinite (m : ℝ≥0)).coupledHistory false).val t =
        (G.toFinite (m : ℝ≥0)).world.input
          ((G.toFinite (m : ℝ≥0)).coupledHistory false).val 0 by
            simp only [PhysicalWorld.input, max_eq_right (le_of_not_ge ht0), max_self]]
      exact h.symm
  have hf := Measurable.find hm (fun m ↦ measurableSet_le
    (measurable_id.max measurable_const) measurable_const) cover
  have heq : (fun t ↦ input (Nat.find (cover t)) t) = G.input :=
    funext fun t ↦ he (Nat.find (cover t)) t (Nat.find_spec (cover t))
  rwa [heq] at hf

theorem native_input_nonnegative (G : PhysicalGlobalData N n T Λ) (t : ℝ) :
    0 ≤ G.input t :=
  G.nonnegative _ ((G.toFinite t.toNNReal).coupledHistory false).property
    (max t 0) (le_max_right t 0)

theorem native_delivery_measurable (G : PhysicalGlobalData N n T Λ) (b : Fin n) :
    Measurable (nativeDelivery G b) := by
  have hc := (extendMindData_regular G.data G.regular).reward.continuous.measurable
  have h := (measurable_pi_apply b).comp (hc.comp (native_input_measurable G))
  convert h using 1
  funext t
  simp only [extendMindData, Function.comp_def, nativeDelivery,
    positiveVector_properties.2.2.2 _ (native_input_nonnegative G t)]

theorem native_presence_derivative (G : PhysicalGlobalData N n T Λ)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt G.data.presence
      (presenceDifferential G.data r) {r | 0 ≤ r} r) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (nativePresence G) (nativePresenceRate G t) (Ici 0) t := by
  let lift := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap
  exact lift.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mpr (physicalGlobal_presence_derivative G hc t ht))

end
end MindFormal.A695LearningValue
