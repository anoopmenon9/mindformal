import MindFormal.Chapters.Ch07Concepts.CoholdingPrice
import MindFormal.Chapters.Ch07Concepts.CoholdingBoxDrift
import MindFormal.Tools.BrownianAbsorption.RowBudget
set_option linter.style.header false

/-! The source rectangular L_K is used directly in the existing reflected
first-exit theorem. This does not enlarge the solver or assume a quiet
native calendar, a state enclosure, or an acquired relation bank. -/

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
open AccessibleOutcome CoholdingExample CoholdingCertificate

variable {N : ℕ} {H : ℝ≥0}

/-- The source constant, rather than fullBoxLipschitz, controls the
complete empty-record response. All supplied conditions are deterministic
source identifications, reference geometry and raw driver error. -/
theorem source_quiet_corridor (D : PhysicalCouplingData H N 1 Unit Unit)
    (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    (hdata : D.data = coefficients N P e)
    (hinput : ∀ s ∈ Icc 0 (H : ℝ), D.world.input (emptyHistory (Fin N)) s = U)
    (y : C(HorizonTime H, CoholdingExample.State N))
    {Ub X K V δ b : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) (hδ : 0 < δ) (hb : 0 ≤ b)
    (hU : ∀ i, |U i| ≤ Ub)
    (hy : ∀ t, InFormationInterior X K V δ (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = D.start.val)
    (hdriver : ∀ t, ‖D.driver t - referenceInnovation D y (fun t ↦ (hy t).1) t‖ ≤ b)
    (hclose : 2 * b * Real.exp (2 * sourceLK N P Ub X K V * H) < δ) :
    ∀ t, ‖D.response (emptyClocks N) t - y t‖ ≤
      2 * b * Real.exp (2 * sourceLK N P Ub X K V * H) ∧
        ‖D.response (emptyClocks N) t - y t‖ < δ := by
  let z := emptyClocks N
  let x := D.response z
  let f := quietForcing D x
  let g := quietForcing D y
  obtain ⟨hx₀, hxphys, hf₀, hx₁⟩ := physical_response_spec D z
  have hf : IntervalIntegrable f volume 0 (H : ℝ) := by
    change IntervalIntegrable (fun t ↦ assembledDrift D.data
      (D.world.input (emptyHistory (Fin N)) t) 0
      ((D.response z).IccExtend H.coe_nonneg t)) volume 0 (H : ℝ)
    simpa only [z, emptyClocks, empty_pulse] using hf₀
  have hx : reflectedForcing H.coe_nonneg mindFloor f hf D.start.val D.driver = x := by
    change reflectedForcing H.coe_nonneg mindFloor
      (fun t ↦ assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0
        ((D.response z).IccExtend H.coe_nonneg t)) hf D.start.val D.driver = D.response z
    simpa only [z, emptyClocks, empty_pulse] using hx₁
  have hlocal (s : HorizonTime H) (hxy : ‖x s - y s‖ ≤ δ) :
      ‖f s - g s‖ ≤ sourceLK N P Ub X K V * ‖x s - y s‖ + 0 := by
    have hxb := box_of_near_interior (hy s) (hxphys s) hxy
    have hyb := interior_box hδ.le (hy s)
    have hd := formation_drift_difference P e U hX hK hU hxb hyb
    dsimp only [f, g, quietForcing]
    rw [show x.IccExtend H.coe_nonneg s = x s from Set.IccExtend_val H.coe_nonneg x s,
      show y.IccExtend H.coe_nonneg s = y s from Set.IccExtend_val H.coe_nonneg y s,
      hdata, hinput s s.property]
    simpa only [add_zero] using hd
  have hzero : ‖x ⟨0, le_rfl, H.coe_nonneg⟩ - y ⟨0, le_rfl, H.coe_nonneg⟩‖ < δ := by
    rw [hx₀, hy₀, sub_self, norm_zero]
    exact hδ
  simpa only [zero_add, add_zero] using reflectedForcing_corridor_closed
    H.coe_nonneg mindFloor f g hf (quietForcing_integrable D y (fun t ↦ (hy t).1))
    D.start.val D.start.val D.driver (referenceInnovation D y (fun t ↦ (hy t).1))
    x y hx (reference_equation D y (fun t ↦ (hy t).1))
    (d0 := 0) (Δ := 0) le_rfl hb (sourceLK_nonneg N P hX hK) le_rfl (by simp)
    (fun _ _ s _ ↦ hdriver s) (fun _ ↦ 0) intervalIntegrable_const
    (by intro _; simp) hlocal hzero (by simpa only [zero_add, add_zero] using hclose)

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 1000000 in
-- Identify the full physical finite flow and its original source fields once.
/-- The loaded scalar tube implies the actual native corridor with the
printed source L_K. Both event clocks are proved quiet from their actual
guards on the enclosed state. This is on the original ground and actual run. -/
theorem source_rawTube_native (H : ℝ≥0) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i)
    (h : Sources N → ℝ → ℝ) (y : C(HorizonTime H, CoholdingExample.State N))
    {Ub X K V δ b : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) (hX₂ : X < 2)
    (hδ : 0 < δ) (hb : 0 < b) (hUb : ∀ i, |U i| ≤ Ub)
    (hy : ∀ t, InFormationInterior X K V δ (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = 0)
    (href : ∀ t : HorizonTime H,
      referenceInnovation (setting H N P he G hG U hU).deterministic y
        (fun t ↦ (hy t).1) t = noisyInclusion (fun j ↦ h j t))
    (hclose : 2 * b * Real.exp (2 * sourceLK N P Ub X K V * H) < δ) :
    rawTube (setting H N P he G hG U hU) (fun _ ↦ e) h b ≤ᵐ[G.μ]
      nativeCorridor (setting H N P he G hG U hU) y δ := by
  let C := setting H N P he G hG U hU
  filter_upwards [C.ae_fields] with ω hω hTube
  let D := (C.actual ω).toFinite H
  have hinput : ∀ t ∈ Icc 0 (H : ℝ),
      D.world.input (emptyHistory (Fin N)) t =
        C.deterministic.world.input (emptyHistory (Fin N)) t := by
    intro t ht
    rw [hω.2 t ht]
    change U = U
    rfl
  have hrefD := referenceInnovation_congr D C.deterministic y
    (fun t ↦ (hy t).1) rfl rfl hinput
  have hdriver (t : HorizonTime H) :
      ‖D.driver t - referenceInnovation D y (fun t ↦ (hy t).1) t‖ ≤ b := by
    rw [hrefD, href]
    have ht₀ : 0 ≤ (t : ℝ) := t.property.1
    change ‖(C.actual ω).driver ⟨t, ht₀⟩ - noisyInclusion (fun j ↦ h j t)‖ ≤ b
    rw [hω.1 ⟨t, ht₀⟩]
    have hload : fullLoading (Λ := Unit) C.loading
        (fun j ↦ C.ground.brownian j ⟨t, ht₀⟩ ω) =
        noisyInclusion (fun j ↦ e * C.ground.brownian j ⟨t, ht₀⟩ ω) := by
      change noisyInclusion _ = noisyInclusion _
      congr 1
      funext j
      exact scalarLoading_apply N he _ j
    rw [hload, ← map_sub]
    apply (inclusion_norm_le _).trans
    apply (pi_norm_le_iff_of_nonneg hb.le).mpr
    intro j
    change |e * C.ground.brownian j ⟨t, ht₀⟩ ω - h j t| ≤ b
    exact (hTube j ⟨t, ht₀⟩ (by exact_mod_cast t.property.2)).le
  have hinputU : ∀ t ∈ Icc 0 (H : ℝ), D.world.input (emptyHistory (Fin N)) t = U := by
    intro t ht
    rw [hinput t ht]
    rfl
  have hc := source_quiet_corridor D P e U rfl hinputU y hX hK hδ hb.le hUb hy
    hy₀ hdriver hclose
  have hguard (t : HorizonTime H) (z : PhysicalState N 1 Unit Unit)
      (hz : ‖z.val - y t‖ < δ) (c : Bool) (j : Fin N) : D.guard c z j < 0 := by
    have hbox := box_of_near_interior (hy t) z.property hz.le
    have hx₂ := (hbox.1 j).2.trans_lt hX₂
    change (mind N P e).reads.guards c z j < 0
    cases c
    · rw [action_guard]; linarith
    · rw [focus_guard]
      exact (min_le_right _ _).trans_lt (sub_neg.mpr hx₂)
  have hq : ∀ t ∈ Icc 0 (H : ℝ), ∀ c j,
      D.flow.guard c ((D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg t) j < 0 := by
    intro t ht c j
    let a : HorizonTime H := ⟨t, ht⟩
    rw [show (D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg t =
      D.flow.path (emptyClocks N) a from
        Set.IccExtend_val H.coe_nonneg (D.flow.path (emptyClocks N)) a]
    exact hguard a _ (hc a).2 c j
  have heq := path_eq_empty D.flow D.coupledHistory (physical_coupled_history_spec D) hq
  refine ⟨?_, ?_⟩
  · intro c k
    rw [physicalGlobal_native_event]
    exact no_event_from_empty D.flow D.coupledHistory
      (physical_coupled_history_spec D) hq c k
  · intro t ht
    have hpath : D.response D.coupledHistory ⟨t, ht⟩ =
        D.response (emptyClocks N) ⟨t, ht⟩ :=
      congrArg Subtype.val (congrArg (fun p ↦ p ⟨t, ht⟩) heq)
    rw [physicalGlobal_state_eq (C.actual ω) H t ht]
    change ‖(D.response D.coupledHistory).IccExtend H.coe_nonneg t - y ⟨t, ht⟩‖ < δ
    erw [show (D.response D.coupledHistory).IccExtend H.coe_nonneg t =
      D.response D.coupledHistory ⟨t, ht⟩ from
        Set.IccExtend_val H.coe_nonneg (D.response D.coupledHistory) ⟨t, ht⟩]
    rw [hpath]
    exact (hc ⟨t, ht⟩).2

end
end MindFormal.ConceptPreparation
