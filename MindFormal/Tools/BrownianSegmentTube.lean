import MindFormal.Tools.BrownianLinearTube
import MindFormal.Tools.BrownianReflectionPrinciple
set_option linter.style.header false

/-! Positive tubes on any finite consecutive collection of linear segments. The proof
uses independent future increments at each segment, preserving the full filtration. -/
namespace MindFormal.BrownianTube
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- The uniform linear-tube event of a continuous process is measurable as soon as
its horizon evaluations are measurable, also in a specified smaller sigma field. -/
theorem measurableSet_linearTube {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (H : ℝ≥0)
    (hm : ∀ t ≤ H, Measurable (X t)) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet {ω | ∀ t ≤ H, |X t ω - a * t| < ε} := by
  let L : C(Icc (0 : ℝ≥0) H, ℝ) := ⟨fun t ↦ a * t, by fun_prop⟩
  have hx : Measurable (horizonPath X hc H) :=
    ContinuousMap.measurable_iff_eval.mpr fun t ↦ hm t t.2.2
  have he : {ω | ∀ t ≤ H, |X t ω - a * t| < ε} =
      {ω | ‖horizonPath X hc H ω - L‖ < ε} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, ContinuousMap.norm_lt_iff _ hε]
    constructor
    · intro h t
      exact h t t.2.2
    · intro h t ht
      exact h ⟨t, bot_le, ht⟩
  rw [he]
  exact measurableSet_lt (hx.sub measurable_const).norm measurable_const

/-- Every finite set of consecutive linear increment tubes has positive probability
for a ground source. Slopes and radii may vary from segment to segment. -/
theorem brownian_segmentTube_of_continuous {J : Type*}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) (j : J)
    (hc : ∀ ω, Continuous (fun t ↦ B j t ω))
    (g : ℕ → ℝ≥0) (hg : StrictMono g) (a ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (n : ℕ) :
    0 < μ {ω | ∀ k < n, ∀ t ≤ g (k+1)-g k,
      |B j (g k + t) ω - B j (g k) ω - a k * t| < ε k} := by
  have := (hB.brownian j).isGaussianProcess.isProbabilityMeasure
  let A := fun k ↦ {ω | ∀ t ≤ g (k+1)-g k,
    |B j (g k + t) ω - B j (g k) ω - a k * t| < ε k}
  have hcont (k) : ∀ ω, Continuous (fun t ↦ B j (g k + t) ω - B j (g k) ω) :=
    fun ω ↦ ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hA (k) : 0 < μ (A k) :=
    brownian_linearTube ((hB.brownian j).shift (g k))
      (tsub_pos_of_lt (hg (Nat.lt_succ_self k))) (a k) (hε k)
  have hAm (k) : MeasurableSet[ℱ (g (k+1))] (A k) := by
    apply measurableSet_linearTube (mΩ := ℱ (g (k+1)))
      (hcont k) _ (fun t ht ↦ ?_) (a k) (hε k)
    have hle : g k + t ≤ g (k+1) := by
      calc _ ≤ g k + (g (k+1)-g k) := add_le_add_right ht _
           _ = _ := add_tsub_cancel_of_le (hg.monotone (Nat.le_succ k))
    exact ((hB.adapted j _).measurable.mono (ℱ.mono hle) le_rfl).sub
      ((hB.adapted j _).measurable.mono (ℱ.mono (hg.monotone (Nat.le_succ k))) le_rfl)
  have hAf (k) : MeasurableSet[MeasurableSpace.comap
      (BrownianFiltration.future B (g k)) inferInstance] (A k) := by
    let : MeasurableSpace Ω := MeasurableSpace.comap
      (BrownianFiltration.future B (g k)) inferInstance
    have hf : Measurable (BrownianFiltration.future B (g k)) := Measurable.of_comap_le le_rfl
    apply measurableSet_linearTube (hcont k) _ (fun t _ ↦ ?_) (a k) (hε k)
    exact (measurable_pi_apply t).comp ((measurable_pi_apply j).comp hf)
  change 0 < μ {ω | ∀ k < n, ω ∈ A k}
  induction n with
  | zero => simp
  | succ n ih =>
    let P := {ω | ∀ k < n, ω ∈ A k}
    have hmP : MeasurableSet[ℱ (g n)] P := by
      convert (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk : k < n ↦
        ℱ.mono (hg.monotone (Nat.succ_le_iff.mpr hk)) _ (hAm k)) using 1
      ext ω
      simp [P]
    have he : {ω | ∀ k < n+1, ω ∈ A k} = P ∩ A n := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, P]
      constructor
      · intro h
        exact ⟨fun k hk ↦ h k (by omega), h n (by omega)⟩
      · rintro ⟨h, hn⟩ k hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl | rfl
        · exact h k hl
        · exact hn
    rw [he, inter_comm,
      (Indep_iff _ _ _).mp (hB.future_indep (g n)) (A n) P (hAf n) hmP]
    exact ENNReal.mul_pos (hA n).ne' ih.ne'

/-- Consecutive linear tubes for any almost-surely continuous Brownian realization.
The event is on the original path; a modification is used only inside the proof. -/
theorem brownian_segmentTube {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (g : ℕ → ℝ≥0) (hg : StrictMono g) (a ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (n : ℕ) :
    0 < μ {ω | ∀ k < n, ∀ t ≤ g (k+1)-g k,
      |B (g k + t) ω - B (g k) ω - a k * t| < ε k} := by
  let D := hB.toIsPreBrownianReal.mk B
  have hD := hB.toIsPreBrownianReal.isBrownianReal_mk
  have hF := BrownianFiltration.singleton_natural hD hB.toIsPreBrownianReal.measurable_mk
  have hp := brownian_segmentTube_of_continuous hF ()
    hB.toIsPreBrownianReal.continuous_mk g hg a ε hε n
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [hB.mk_ae_forall_eq] with ω hω h k hk t ht
  rw [← hω (g k+t), ← hω (g k)]
  exact h k hk t ht

end
end MindFormal.BrownianTube
