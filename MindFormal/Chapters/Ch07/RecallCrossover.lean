import MindFormal.Chapters.Ch07Concepts.FiniteProtocols
import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Chapters.Ch04.LearningWindows
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Testing/restudy: the full practice write, the common unsaturated
report route and the three alternative native continuations. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace RecallCrossover

def delay (q : Fin 3) : ℝ := ![5,2880,10080] q

theorem signs {trace link lam eps : ℝ} (ht : 0 < trace) (hl : 0 < lam)
    (crossover : trace * Real.exp (-lam * delay 1) + eps < link ∧
      link < trace * Real.exp (-lam * delay 0) - eps)
    (support : Bool → Fin 3 → ℝ)
    (remainder : ∀ q, |(support false q - support true q) -
      (trace * Real.exp (-lam * delay q) - link)| ≤ eps) :
    support true 0 < support false 0 ∧
    support false 1 < support true 1 ∧ support false 2 < support true 2 := by
  have h0 := (abs_le.mp (remainder 0)).1
  have h1 := (abs_le.mp (remainder 1)).2
  have h2 := (abs_le.mp (remainder 2)).2
  have hd : delay 1 ≤ delay 2 := by norm_num [delay]
  have hexp : Real.exp (-lam * delay 2) ≤ Real.exp (-lam * delay 1) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have ht' := mul_le_mul_of_nonneg_left hexp ht.le
  exact ⟨by linarith [crossover.2],by linarith [crossover.1],by linarith [crossover.1]⟩

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- The full practice increment uses both writers, actual gain/presence,
prediction loss and the native reference's received inputs and focus. -/
def practiceWrite (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N) (p : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..p, currentGain C.data.toPhysicalNoiseData.data
    ((C.reference z).input t) (C.refState z t) *
    structuralBracket C.data.toPhysicalNoiseData.data ((C.reference z).input t)
      ((C.reference z).mode t) (C.refState z t) i j

theorem practice_difference (R Tst : LearningRun Ω N n T Λ J 𝒩)
    (z : Ω) (i j : Fin N) {p : ℝ} (hp : 0 ≤ p)
    (hR : p ≤ R.horizon) (hT : p ≤ Tst.horizon)
    (entering : R.refCoordinate z (.inl (i,j)) 0 = Tst.refCoordinate z (.inl (i,j)) 0) :
    Tst.refCoordinate z (.inl (i,j)) p - R.refCoordinate z (.inl (i,j)) p =
      practiceWrite Tst z i j p - practiceWrite R z i j p := by
  have hr := learningRun_relation_change R z i j le_rfl hp hR
  have ht := learningRun_relation_change Tst z i j le_rfl hp hT
  have rwR : (∫ t in (0:ℝ)..p, R.refDrift z t (.inl (i,j))) =
      practiceWrite R z i j p := by
    apply intervalIntegral.integral_congr
    intro t _
    exact relation_drift_eq _ _ _ _ i j
  have rwT : (∫ t in (0:ℝ)..p, Tst.refDrift z t (.inl (i,j))) =
      practiceWrite Tst z i j p := by
    apply intervalIntegral.integral_congr
    intro t _
    exact relation_drift_eq _ _ _ _ i j
  rw [rwR] at hr
  rw [rwT] at ht
  linarith

/-- Six alternative continuations use the original native records. Source
windows and release induction derive each record; route calibration is only
of the prepared comparison labels. The remainder contains the entire D4
activity convolution and all continuing training/delay/probe changes. -/
theorem native (C : Bool × Fin 3 → StateLearning Ω N n T Λ J)
    (hC : ∀ k, (C k).Contained) (hu : ∀ k, (C k).control.εu = 0)
    (mu : Measure Ω) (hmu : ∀ k, (C k).run.data.μ = mu) {K : ℕ}
    (label : (k : Bool × Fin 3) → Ω → Fin K → Fin N)
    (lo hi : (k : Bool × Fin 3) → Ω → Fin K → ℝ)
    (w : ∀ k z, z ∈ (C k).run.good → ∀ q,
      LearningWindowMargins (C k).run z (label k z q) (lo k z q) (hi k z q))
    (initial : ∀ k z (hz : z ∈ (C k).run.good) (h : 0 < K), (w k z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ k z (hz : z ∈ (C k).run.good) (q : Fin K) (h : q.val+1 < K),
      (w k z hz ⟨q.val+1,h⟩).phase ≤ lo k z q + (C k).run.data.pause false ∧
      hi k z q + (C k).run.data.pause false ≤ hi k z ⟨q.val+1,h⟩)
    (code : Ω → (Fin K → Fin N ⊕ Unit) → ℝ)
    (support : Bool → Fin 3 → Ω → ℝ) (route : Fin 3 → Ω → ℝ → ℝ)
    (unsaturated : ∀ q z, StrictMonoOn (route q z)
      (Icc (min (support false q z) (support true q z))
        (max (support false q z) (support true q z))))
    (read_map : ∀ k z,
      (Concepts.consecutivePlan (C k).run K (label k) (lo k) (hi k)).predicted code z =
        route k.2 z (support k.1 k.2 z))
    (trace link : Ω → ℝ) {lam eps : ℝ}
    (positive_trace : ∀ z, 0 < trace z) (positive_rate : 0 < lam)
    (crossover : ∀ z, trace z * Real.exp (-lam * delay 1) + eps < link z ∧
      link z < trace z * Real.exp (-lam * delay 0) - eps)
    (remainder : ∀ z q, |(support false q z - support true q z) -
      (trace z * Real.exp (-lam * delay q) - link z)| ≤ eps) :
    let good := ⋂ k, (C k).run.good
    MeasurableSet good ∧
    1 - ∑ k, (C k).run.control.failure ≤ mu.real good ∧
    (∀ᵐ z ∂mu, z ∈ good → ∀ k, (C k).experiment.OnOwnNoise z (C k).horizon) ∧
    ∀ z ∈ good,
      (Concepts.consecutivePlan (C (true,0)).run K (label (true,0)) (lo (true,0))
        (hi (true,0))).read code z <
        (Concepts.consecutivePlan (C (false,0)).run K (label (false,0)) (lo (false,0))
          (hi (false,0))).read code z ∧
      (Concepts.consecutivePlan (C (false,1)).run K (label (false,1)) (lo (false,1))
        (hi (false,1))).read code z <
        (Concepts.consecutivePlan (C (true,1)).run K (label (true,1)) (lo (true,1))
          (hi (true,1))).read code z ∧
      (Concepts.consecutivePlan (C (false,2)).run K (label (false,2)) (lo (false,2))
        (hi (false,2))).read code z <
        (Concepts.consecutivePlan (C (true,2)).run K (label (true,2)) (lo (true,2))
          (hi (true,2))).read code z := by
  classical
  intro good
  have : IsProbabilityMeasure mu := by rw [← hmu (false,0)]; infer_instance
  have hm : ∀ k, MeasurableSet (C k).run.good := fun k ↦ ((C k).own_tube (hC k) (hu k)).1
  have hp : ∀ k, mu.real ((C k).run.good)ᶜ ≤ (C k).run.control.failure := by
    intro k
    have h := ((C k).own_tube (hC k) (hu k)).2.1
    rw [hmu k] at h
    have hc := probReal_add_probReal_compl (μ := mu) (hm k)
    linarith
  have hgm : MeasurableSet good := MeasurableSet.iInter hm
  have hfail : mu.real goodᶜ ≤ ∑ k, (C k).run.control.failure := by
    change mu.real (⋂ k, (C k).run.good)ᶜ ≤ _
    rw [compl_iInter]
    exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun k _ ↦ hp k)
  refine ⟨hgm,?_,?_,?_⟩
  · have hc := probReal_add_probReal_compl (μ := mu) hgm
    linarith
  · have own (k) : ∀ᵐ z ∂mu, z ∈ (C k).run.good →
        (C k).experiment.OnOwnNoise z (C k).horizon := by
      have h := ((C k).own_tube (hC k) (hu k)).2.2.1
      rwa [hmu k] at h
    filter_upwards [ae_all_iff.mpr own] with z hz hzg k
    exact hz k (mem_iInter.mp hzg k)
  · intro z hz
    have agree (k) :
        (Concepts.consecutivePlan (C k).run K (label k) (lo k) (hi k)).read code z =
          route k.2 z (support k.1 k.2 z) := by
      rw [ReportPlan.read, reportPlan_plan_agreement (C k).run _
        (Concepts.consecutivePlan_margins (C k).run (label k) (lo k) (hi k)
          (w k) (initial k) (next k)) z (mem_iInter.mp hz k)]
      exact read_map k z
    have hs := signs (positive_trace z) positive_rate (crossover z)
      (fun arm q ↦ support arm q z) (remainder z)
    simp only [agree]
    have hf (q) : support false q z ∈ Icc
        (min (support false q z) (support true q z))
        (max (support false q z) (support true q z)) := ⟨min_le_left _ _,le_max_left _ _⟩
    have ht (q) : support true q z ∈ Icc
        (min (support false q z) (support true q z))
        (max (support false q z) (support true q z)) := ⟨min_le_right _ _,le_max_right _ _⟩
    exact ⟨unsaturated 0 z (ht 0) (hf 0) hs.1,
      unsaturated 1 z (hf 1) (ht 1) hs.2.1,unsaturated 2 z (hf 2) (ht 2) hs.2.2⟩

end RecallCrossover
end
end MindFormal
