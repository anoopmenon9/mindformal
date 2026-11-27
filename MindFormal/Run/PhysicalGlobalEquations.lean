import MindFormal.Run.PhysicalGlobalNative
import MindFormal.Run.CoupledEquations
import MindFormal.Equations.CanonicalPresence
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12: the actual global world input reads the strict past of the
constructed action history available at the evaluation time. -/
def PhysicalGlobalData.input (G : PhysicalGlobalData N n T Λ) (t : ℝ) : Fin N → ℝ :=
  G.read (max t 0) (actionPast (max t 0)
    ((G.toFinite t.toNNReal).coupledHistory false).val)

/-- 02.12, constant-additive input identification: the constructed global
strict-past input agrees with the own-history input of every finite coupled
run on its closed horizon. Primitive PhysicalGlobalData suffice; uniqueness
and closed-horizon censoring prove the history identity, including time zero. -/
theorem physicalGlobal_input_eq (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    G.input t = (G.toFinite H).world.input ((G.toFinite H).coupledHistory false).val t := by
  let D := G.toFinite H
  let a : HorizonTime (H : ℝ) := ⟨t, ht⟩
  have hp := physical_prefix_history_past D a D.coupledPath D.coupledHistory
    (physical_coupled_solution D).2 false
  rw [(physical_coupled_horizon D a).2] at hp
  rw [show D.prefix a = G.toFinite ⟨t, ht.1⟩ from rfl] at hp
  have he : t.toNNReal = (⟨t, ht.1⟩ : ℝ≥0) := by
    ext
    exact Real.coe_toNNReal t ht.1
  dsimp only [PhysicalGlobalData.input]
  rw [he, max_eq_left ht.1]
  calc
    _ = G.read t (actionPast t (D.coupledHistory false).val) := congrArg (G.read t) hp.symm
    _ = _ := by
      simp only [PhysicalWorld.input, PhysicalGlobalData.toFinite, max_eq_left ht.1]
      rfl


/-- 02.12, constant-additive state restriction: the global real-coordinate
state is exactly the Icc extension of the finite response on [0,H]. Every
assumption is primitive PhysicalGlobalData; coupled horizon agreement proves it. -/
theorem physicalGlobal_state_eq (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    G.state t = ((G.toFinite H).response (G.toFinite H).coupledHistory).IccExtend
      H.property t := by
  have he := congrArg Subtype.val (physicalGlobal_realPath_eq G H t ht)
  exact he

/-- 02.12, constant-additive initial state: gluing preserves the supplied
physical start exactly; no initial equation is an extra global hypothesis. -/
theorem physicalGlobal_state_zero (G : PhysicalGlobalData N n T Λ) :
    G.state 0 = G.start.val := by
  have he := physicalGlobal_state_eq G (0 : ℝ≥0) 0 ⟨le_rfl, le_rfl⟩
  exact he.trans ((Set.IccExtend_val (0 : ℝ≥0).property
    ((G.toFinite 0).response (G.toFinite 0).coupledHistory)
    ⟨0, le_rfl, le_rfl⟩).trans
    (physical_response_spec (G.toFinite 0) (G.toFinite 0).coupledHistory).1)


/-- 02.12, constant-additive scalar global equation: every coordinate is
its initial value plus the FULL assembled drift integral, the original
continuous additive driver, and just the activity-floor regulator. All data
are primitive PhysicalGlobalData; finite equations, own-input/pulse agreement
and global path/push restriction prove the identity for every t>=0. -/
theorem physicalGlobal_coordinate_equation (G : PhysicalGlobalData N n T Λ)
    (t : ℝ) (ht : 0 ≤ t) (j : CoordinateIndex (Fin N) n T Λ) :
    G.state t j = G.state 0 j +
      (∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) j) +
      G.driver t.toNNReal j +
      (match j with | .inr (.inl i) => G.realPush t i | _ => 0) := by
  let H : ℝ≥0 := ⟨t, ht⟩
  let D := G.toFinite H
  let a : HorizonTime (H : ℝ) := ⟨t, ht, le_rfl⟩
  have hs : G.state t = D.response D.coupledHistory a := by
    rw [physicalGlobal_state_eq G H t a.property]
    exact Set.IccExtend_val H.property _ a
  have hi : (∫ s in (0 : ℝ)..t,
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) j) =
      (∫ s in (0 : ℝ)..t, assembledDrift D.data (D.world.input (D.coupledHistory false).val s)
        (historyPulse (D.pause true) (D.coupledHistory true).val s)
        ((D.response D.coupledHistory).IccExtend H.property s) j) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro s hs
    have hm : s ∈ Icc 0 (H : ℝ) := ⟨hs.1.le, hs.2.le⟩
    dsimp only
    rw [physicalGlobal_input_eq G H s hm, physicalGlobal_state_eq G H s hm]
    have hq : G.pulse s = historyPulse (D.pause true) (D.coupledHistory true).val s :=
      funext (physicalGlobal_pulse_eq G H s hm)
    rw [hq]
    rfl
  have hw : G.driver t.toNNReal = D.driver a := by
    change G.driver t.toNNReal = G.driver ⟨t, ht⟩
    congr 1
    ext
    exact Real.coe_toNNReal t ht
  have hp : G.realPush t = D.regulator D.coupledHistory a := by
    change G.push t.toNNReal = _
    have he := physicalGlobal_push_eq G H t.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr le_rfl)
    simpa only [Real.coe_toNNReal t ht] using he
  rw [hs, physicalGlobal_state_zero, hi, hw]
  change D.response D.coupledHistory a j = D.start.val j + _ + _ + _
  have he := physical_response_coordinate D D.coupledHistory a j
  rcases j with ⟨i,k⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · simp only [mindFloor, Sum.elim_inl, Bool.false_eq_true, ite_false, add_zero] at he
    dsimp only
    rw [add_zero]
    exact he
  · rw [hp]
    exact he
  · simp only [mindFloor, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, add_zero] at he
    dsimp only
    rw [add_zero]
    exact he
  · simp only [mindFloor, Sum.elim_inr, Bool.false_eq_true, ite_false, add_zero] at he
    dsimp only
    rw [add_zero]
    exact he

/-- 02.12, constant-additive D4 on all nonnegative times: the constructed
trace has derivative rate*(activity-trace) within Ici 0, including at zero.
Only primitive global physical data are given; a larger finite horizon makes
the finite derivative valid in a neighborhood within the half-line. -/
theorem physicalGlobal_trace_derivative (G : PhysicalGlobalData N n T Λ)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin N) (l : Λ) :
    HasDerivWithinAt (fun s ↦ mindTrace (G.state s) i l)
      (G.data.rate l * (mindActivity (G.state t) i - mindTrace (G.state t) i l))
      (Ici 0) t := by
  let H : ℝ≥0 := ⟨t+1, by positivity⟩
  let D := G.toFinite H
  let a : HorizonTime (H : ℝ) := ⟨t, ht, by change t ≤ t+1; linarith⟩
  obtain ⟨_, _, hi, he⟩ := physical_response_spec D D.coupledHistory
  have hd := (assembledSolution_trace_properties D.data H.property _ _ D.start.val D.driver
    (D.response D.coupledHistory) hi he D.driver_trace D.rate_nonneg D.start.property.2 a i l).2
  have hs : G.state t = D.response D.coupledHistory a := by
    rw [physicalGlobal_state_eq G H t a.property]
    exact Set.IccExtend_val H.property _ a
  change HasDerivWithinAt _ (G.data.rate l *
    (mindActivity (D.response D.coupledHistory a) i -
      mindTrace (D.response D.coupledHistory a) i l)) (Icc 0 (t+1)) t at hd
  rw [← hs] at hd
  have hd' := hd.congr_of_mem
    (fun s hs ↦ congrArg (fun v ↦ mindTrace v i l) (physicalGlobal_state_eq G H s hs)) a.property
  apply hd'.mono_of_mem_nhdsWithin
  have hnh : Iic (t+1) ∈ nhds t := Iic_mem_nhds (by linarith)
  exact Filter.inter_mem self_mem_nhdsWithin (Filter.mem_inf_of_left hnh)

/-- 02.12, constant-additive presence on all nonnegative times: the
constructed presence has the assembled derivative within Ici 0. This adapter
uses the actual within-domain derivative identity; CanonicalPresence derives
that identity from §2 differentiability for the final run constructor. -/
theorem physicalGlobal_presence_derivative (G : PhysicalGlobalData N n T Λ)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt G.data.presence
      (presenceDifferential G.data r) {r | 0 ≤ r} r)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    HasDerivWithinAt (fun s ↦ G.data.presence (mindTrace (G.state s) i))
      (assembledPresenceRate G.data (G.state t) i) (Ici 0) t := by
  have hr := hasDerivWithinAt_pi.mpr (physicalGlobal_trace_derivative G t ht i)
  have hmaps : MapsTo (fun s ↦ mindTrace (G.state s) i) (Ici 0) {r | 0 ≤ r} :=
    fun s _ ↦ (G.realPath s).property.2 i
  have hp := (hc _ (hmaps ht)).comp_hasDerivWithinAt t hr hmaps
  convert hp using 1
  · rfl
  · simp only [presenceDifferential, sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      assembledPresenceRate]
    apply Finset.sum_congr rfl
    intro l _
    ring

end
end MindFormal
