import MindFormal.Chapters.Ch07Concepts.ConceptRuns
import MindFormal.Chapters.Ch06.GradedRoute
import MindFormal.Run.RestartedActivity
import MindFormal.Example.Coholding.Primitives
import MindFormal.Tools.DeterministicBrownianShift.ConditionalTube
set_option linter.style.header false

/-! Native holding from complete target and entering clearances on one
common innovation event. These are local transfer lemmas: constructing
the acquired bank and proving those clearances are still required. -/
namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
open CoholdingExample AccessibleOutcome

variable {N : ℕ}

/-- Complete actual target bounds and one common driver bound imply
simultaneous positive-duration infimum holding. No independence between
held contents and no frozen relation/value writer is assumed. The entry
and complete target inequalities are explicit supplied local premises. -/
theorem native_joint_infimum (G : PhysicalGlobalData N 1 Unit Unit)
    (S : Finset (Fin N)) {a H α b hi : ℝ} (ha : 0 ≤ a) (hH : 0 < H)
    (hα : 0 ≤ α) (hb : 0 ≤ b) (hhi : α + 2 * b ≤ hi)
    (hentry : ∀ i ∈ S, α + 2 * b ≤ mindActivity (G.state a) i)
    (htarget : ∀ i ∈ S, ∀ t ∈ Ioc a (a + H),
      α + 2 * b ≤ G.target i t ∧ G.target i t ≤ hi)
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
  have hlo : 0 ≤ α + 2 * b := by positivity
  have hencl := G.activity_from_bounds i ha ht.1 hlo (hlo.trans hhi) hhi hb
    (fun r hr ↦ htarget i hiS r ⟨hr.1, hr.2.trans ht.2⟩)
    (fun r hr ↦ hnoise i hiS r ⟨hr.1, hr.2.trans ht.2⟩)
  have href := curve_ge_min_target (ν := G.data.activity.ν)
    (T := α + 2 * b) (y := mindActivity (G.state a) i)
    G.data.activity.ν_pos.le (sub_nonneg.mpr ht.1)
  rw [min_eq_right (hentry i hiS)] at href
  linarith [hencl.1]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The common future original-source event gives exactly the activity
driver increments used in the native infimum lemma. The original ground,
loading and actual-run identities are derived from the admitted example;
entry/target clearance is intentionally not proved by a source event. -/
theorem original_future_activity_bound (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (s H : ℝ≥0) {b : ℝ} :
    ∀ᵐ ω ∂G.μ,
      (∀ j, ∀ t ≤ H, |e * (G.brownian j (s + t) ω - G.brownian j s ω)| ≤ b) →
      ∀ i, ∀ r ∈ Icc (s : ℝ) ((s : ℝ) + H),
        |((setting (s + H) N P he G hG U hU).actual ω).driver r.toNNReal (.inr (.inl i)) -
          ((setting (s + H) N P he G hG U hU).actual ω).driver s (.inr (.inl i))| ≤ b := by
  let C := setting (s + H) N P he G hG U hU
  filter_upwards [C.ae_fields] with ω hω htube i r hr
  have hd (t : ℝ≥0) : (C.actual ω).driver t (.inr (.inl i)) =
      e * G.brownian (.inr (.inl i)) t ω := by
    rw [hω.1 t]
    change (scalarLoading N he) (fun j ↦ G.brownian j t ω) (.inr (.inl i)) = _
    exact scalarLoading_apply N he _ (.inr (.inl i))
  let t : ℝ≥0 := ⟨r - s, sub_nonneg.mpr hr.1⟩
  have htH : t ≤ H := by
    change r - (s : ℝ) ≤ (H : ℝ)
    linarith [hr.2]
  have hsr : s + t = r.toNNReal := by
    ext
    change (s : ℝ) + (r - (s : ℝ)) = (r.toNNReal : ℝ)
    rw [Real.coe_toNNReal r (s.coe_nonneg.trans hr.1)]
    ring
  have h := htube (.inr (.inl i)) t htH
  change |(C.actual ω).driver r.toNNReal (.inr (.inl i)) -
    (C.actual ω).driver s (.inr (.inl i))| ≤ b
  rw [hd, hd, ← hsr]
  convert h using 1
  congr 1
  ring

end
end MindFormal.ConceptPreparation
