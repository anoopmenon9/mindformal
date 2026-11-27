import MindFormal.Chapters.Ch07Concepts.CoholdingJointHolding
import MindFormal.Chapters.Ch07Concepts.CoholdingHelpPreparation
set_option linter.style.header false

/-! Joint finite holding from entering activity, with full learning and
native clocks retained. The complete normalized target is nonnegative;
an acquired-bank interpretation of the entering event is not assumed. -/
namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
open CoholdingExample AccessibleOutcome CoholdingCertificate

variable {N : ℕ}

/-- A high entering activity stays aware on a short interval on one
common driver event. Actual target bounds follow from the full equations,
so there is no supplied complete-target or frozen-writer premise. -/
theorem native_joint_decay_infimum (G : PhysicalGlobalData N 1 Unit Unit)
    (S : Finset (Fin N)) {a H α b y : ℝ} (ha : 0 ≤ a) (hH : 0 < H)
    (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hentry : ∀ i ∈ S, y ≤ mindActivity (G.state a) i)
    (hbudget : α + 2 * b ≤ y * Real.exp (-G.data.activity.ν * H))
    (hnoise : ∀ i ∈ S, ∀ t ∈ Icc a (a + H),
      |G.driver t.toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ i ∈ S, α ≤ ⨅ t : Icc a (a + H), mindActivity (G.state t) i := by
  intro i hiS
  have hac : a ≤ a + H := by linarith
  have hc : ContinuousOn (fun t ↦ mindActivity (G.state t) i) (Icc a (a + H)) := by
    change ContinuousOn (fun t ↦ G.state t (.inr (.inl i))) (Icc a (a + H))
    exact ((continuous_apply (.inr (.inl i))).comp G.state.continuous).continuousOn
  apply (holding_iff_inf hac hc α).mpr
  intro t ht
  have hT (r : ℝ) (_hr : r ∈ Ioc a t) : 0 ≤ G.target i r ∧ G.target i r ≤ 1 := by
    refine ⟨(G.target_bounds i r).1, ?_⟩
    linarith [(G.target_bounds i r).2, G.data.activity.g_pos]
  have hl := (G.activity_from_bounds i ha ht.1 le_rfl (by norm_num)
    (by norm_num) hb hT (fun r hr ↦ hnoise i hiS r ⟨hr.1, hr.2.trans ht.2⟩)).1
  have he : Real.exp (-G.data.activity.ν * H) ≤
      Real.exp (-G.data.activity.ν * (t - a)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [G.data.activity.ν_pos, ht.2]
  have hprod := mul_le_mul (hentry i hiS) he (Real.exp_pos _).le
    (hy.trans (hentry i hiS))
  dsimp only [referenceActivity] at hl
  simp only [zero_add, sub_zero] at hl
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional joint infimum probability from one measurable past
event and its actual entry bound. The future event is independent of the
past, common to every held content, and on the original source ground.
The entering event's acquired-bank provenance remains an explicit U. -/
theorem native_joint_entry_probability (P : Parameters)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (S : Finset (Fin N))
    (H : ℝ≥0) (hH : 0 < H) {ε b α y : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hy : 0 ≤ y) (hbudget : α + 2 * b ≤ y * Real.exp (-(P.ν : ℝ) * H)) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, ∀ he : 0 < e, e ≤ e₀ →
      ∀ (s : ℝ≥0) (A : Set Ω), MeasurableSet[G.filtration s] A →
      (∀ᵐ ω ∂G.μ, ω ∈ A → ∀ i ∈ S,
        y ≤ mindActivity (((setting (s + H) N P he G hG U hU).actual ω).state s) i) →
      (1 - ε) * G.μ.real A ≤ G.μ.real (A ∩ {ω | ∀ i ∈ S,
        α ≤ ⨅ t : Icc (s : ℝ) ((s : ℝ) + H),
          mindActivity (((setting (s + H) N P he G hG U hU).actual ω).state t) i}) := by
  let := G.probability
  obtain ⟨e₀, he₀, hcommon⟩ := DeterministicBrownianShift.Joint.future_common_event
    (groundFiltration G) H hε hb
  refine ⟨e₀, he₀, ?_⟩
  intro e he hemax s A hA hentry
  have hp := hcommon e he hemax s A hA
  apply hp.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [original_future_activity_bound P he G hG U hU s H, hentry]
    with ω hω hentryω hωA
  refine ⟨hωA.1, ?_⟩
  apply native_joint_decay_infimum _ S s.coe_nonneg (by exact_mod_cast hH) hb.le hy
    (hentryω hωA.1) hbudget
  intro i hi t ht
  rw [Real.toNNReal_coe]
  exact hω hωA.2 i t ht

/-- The helping ramp's actual terminal activities, not an assigned
entry vector, inherit the same corridor tolerance. -/
theorem help_corridor_entry (C : ConstantSetting helpHorizon Ω 3 1 Unit Unit)
    {δ : ℝ} {ω : Ω}
    (hω : ω ∈ nativeCorridor C
      (rampPath helpHorizon helpParameters (1 / 1000) helpActivity 0) δ) (i : Fin 3) :
    1 / 5 - δ < mindActivity ((C.actual ω).state helpDose) i := by
  have ht : helpDose ∈ Icc (0 : ℝ) (helpHorizon : ℝ) := ⟨helpDose_pos.le, le_rfl⟩
  have h := (norm_le_pi_norm ((C.actual ω).state helpDose -
    rampPath helpHorizon helpParameters (1 / 1000) helpActivity 0 ⟨helpDose, ht⟩)
      (.inr (.inl i))).trans_lt (hω.2 helpDose ht)
  have hx : |mindActivity ((C.actual ω).state helpDose) i - 1 / 5| < δ := by
    change |mindActivity ((C.actual ω).state helpDose) i -
      (1 / 5) * ramp (1 / 1000) helpDose| < δ at h
    rwa [ramp_settled (by norm_num : (0 : ℝ) < 1 / 1000) help_ramp_fits, mul_one] at h
  linarith [(abs_lt.mp hx).1]

theorem help_short_hold_budget :
    (1 / 50 : ℝ) + 2 * (1 / 100) ≤
      (1 / 5 - 1 / 1000000) * Real.exp (-(1 / 10 : ℝ)) := by
  have he := Real.add_one_le_exp (-(1 / 10 : ℝ))
  nlinarith

end
end MindFormal.ConceptPreparation
