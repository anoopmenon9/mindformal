import MindFormal.Example.A699Shared.CommonValueShift
import MindFormal.Example.A699Shared.CommonFirstAct
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem ae_value_symmetry (P : Parameters) (γ : ℝ≥0) (δ : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      mindActivity ((valueGlobal P γ δ G hG ω).state t) 0 =
        mindActivity ((valueGlobal P γ δ G hG ω).state t) 1 ∧
      mindTrace ((valueGlobal P γ δ G hG ω).state t) 0 =
        mindTrace ((valueGlobal P γ δ G hG ω).state t) 1 ∧
      (∀ i j, mindRelation ((valueGlobal P γ δ G hG ω).state t) i j =
        mindRelation ((valueGlobal P γ δ G hG ω).state t) 0 0) ∧
      mindValue ((valueGlobal P γ δ G hG ω).state t) 0 0 () -
        mindValue ((valueGlobal P γ δ G hG ω).state t) 1 0 () = 2 * δ := by
  filter_upwards [ae_value_shift P γ δ G hG, ae_content_symmetry P G hG,
    ae_all_relations P G hG] with ω he hs hW t ht
  rw [he t ht, shifted_activity, shifted_trace, shifted_relation]
  refine ⟨(hs t ht).1, (hs t ht).2.1, hW t ht, ?_⟩
  have hv := congrFun (congrFun (hs t ht).2.2.1 0) ()
  change (mindValue ((global P G hG ω).state t) 0 0 () + δ) -
    (mindValue ((global P G hG ω).state t) 1 0 () + -δ) = 2 * δ
  rw [hv]
  ring

theorem ae_strict_scores (P : Parameters) {γ : ℝ≥0} (hγ : 0 < γ)
    {δ : ℝ} (hδ : 0 < δ) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      (valueGlobal P γ δ G hG ω).reads.scores false
          ((valueGlobal P γ δ G hG ω).realPath t) 1 <
        (valueGlobal P γ δ G hG ω).reads.scores false
          ((valueGlobal P γ δ G hG ω).realPath t) 0 := by
  filter_upwards [ae_value_symmetry P γ δ G hG] with ω hs t ht
  let R := valueGlobal P γ δ G hG ω
  have hv : mindValue (R.state t) 1 0 () < mindValue (R.state t) 0 0 () := by
    have hd := (hs t ht).2.2.2
    change mindValue (R.state t) 0 0 () - mindValue (R.state t) 1 0 () = 2 * δ at hd
    linarith
  change mindActivity (R.state t) 1 + γ * Real.tanh (mindValue (R.state t) 1 0 ()) <
    mindActivity (R.state t) 0 + γ * Real.tanh (mindValue (R.state t) 0 0 ())
  rw [← (hs t ht).1]
  have hm := mul_lt_mul_of_pos_left (Saturation.tanh_strictMono hv)
    (show (0 : ℝ) < γ from hγ)
  linarith

/-- The strict-score variant has a positive finite first native action with
label zero almost surely. Every positive offset works at the same fixed
positive innovation loadings; the read coefficient is below the action bar.
The actual strict order, first action and its finiteness are all conclusions. -/
theorem ae_strict_first_act (P : Parameters) {γ : ℝ≥0} (hγ : 0 < γ)
    (hbar : (γ : ℝ) < P.level) {δ : ℝ} (hδ : 0 < δ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∃ t : ℝ, 0 < t ∧
      (valueGlobal P γ δ G hG ω).event false 0 = some (t, 0) := by
  filter_upwards [ae_activity_upcross P G hG 0 (P.level + γ),
    ae_value_shift P γ δ G hG, ae_strict_scores P hγ hδ G hG] with ω hx he hs
  obtain ⟨H, _, hH⟩ := hx 0
  let R := valueGlobal P γ δ G hG ω
  let S := R.native H false
  have hq : 0 ≤ R.reads.guards false (R.realPath H) 0 := by
    have hb := (valueRead_bounds γ (physicalReadState 0 (R.realPath H))).1
    change mindActivity (R.state H) 0 - γ ≤ R.reads.scores false (R.realPath H) 0 at hb
    rw [he H H.coe_nonneg, shifted_activity] at hb
    change 0 ≤ R.reads.scores false (R.realPath H) 0 - P.level
    linarith
  obtain ⟨t, ht, hit⟩ := native_first_certificate (S.search 0) 0
    (L := 0) (U := H)
    (by rw [S.initial_release]; exact H.coe_nonneg) le_rfl
    (by intro s h₀ h₁ j; rw [S.initial_release] at h₀; linarith)
    hq (by
      intro s hst j hj hqual
      have hj' : j = 1 := by fin_cases j <;> simp_all
      subst j
      have hstrict := hs s hst.1
      refine ⟨?_, hstrict⟩
      change 0 ≤ R.reads.scores false (R.realPath s) 0 - P.level
      change 0 ≤ R.reads.scores false (R.realPath s) 1 - P.level at hqual
      linarith)
  have hpos : 0 < t := by
    apply lt_of_le_of_ne ht.1
    intro hz
    have hqual := ((S.search 0).attained t 0 hit).2.2
    rw [← hz] at hqual
    have hb := (valueRead_bounds γ (physicalReadState 0 (R.realPath 0))).2
    change R.reads.scores false (R.realPath 0) 0 ≤ mindActivity (R.state 0) 0 + γ at hb
    rw [valueGlobal_start P γ δ G hG ω] at hb
    change R.reads.scores false (R.realPath 0) 0 ≤ 0 + 0 + γ at hb
    change 0 ≤ R.reads.scores false (R.realPath 0) 0 - P.level at hqual
    linarith
  refine ⟨t, hpos, ?_⟩
  change ((R.native H false).search 0).event = some (t, 0) at hit
  rw [physicalGlobal_native_event, physicalGlobal_event_eq] at hit
  exact ((censorNativeEvent_some H _ _).mp hit).1

end
end MindFormal.A699Shared.CommonNoise
