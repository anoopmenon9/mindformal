import MindFormal.Chapters.Ch10.CompleteRecord
import MindFormal.Run.SupportRecords
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false

/-! Finite operation induction conditional on a supplied implementation.
The record decoded here is the actual pair of native timed clocks. -/
namespace MindFormal.FiniteClassicalCoupling
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def agreeingPrefix (good : ℕ → Set Ω) (k : ℕ) : Set Ω := {ω | ∀ j < k, ω ∈ good j}
def first (good : ℕ → Set Ω) (j : ℕ) : Set Ω := agreeingPrefix good j ∩ (good j)ᶜ

theorem prefix_measurable (good : ℕ → Set Ω) (hg : ∀ j, MeasurableSet (good j)) (k : ℕ) :
    MeasurableSet (agreeingPrefix good k) := by
  have he : agreeingPrefix good k = ⋂ (j : ℕ) (_ : j < k), good j := by
    ext ω
    simp [agreeingPrefix]
  rw [he]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun (_ : j < k) ↦ hg j

theorem first_measurable (good : ℕ → Set Ω) (hg : ∀ j, MeasurableSet (good j)) (j : ℕ) :
    MeasurableSet (first good j) := (prefix_measurable good hg j).inter (hg j).compl

omit [MeasurableSpace Ω] in
theorem first_disjoint (good : ℕ → Set Ω) {i j : ℕ} (different : i ≠ j) :
    Disjoint (first good i) (first good j) := by
  apply Set.disjoint_left.mpr
  rintro ω ⟨hi,ni⟩ ⟨hj,nj⟩
  rcases lt_or_gt_of_ne different with h | h
  · exact ni (hj i h)
  · exact nj (hi j h)

omit [MeasurableSpace Ω] in
theorem first_failure (good : ℕ → Set Ω) (m : ℕ) :
    (agreeingPrefix good m)ᶜ = ⋃ j ∈ Finset.range m, first good j := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · intro h
    induction m with
    | zero => exact (h (by simp [agreeingPrefix])).elim
    | succ m ih =>
      by_cases hp : ω ∈ agreeingPrefix good m
      · refine ⟨m, Nat.lt_succ_self m, hp, ?_⟩
        intro hm
        apply h
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hp j hj
        · exact hm
      · obtain ⟨j,hj,hfirst⟩ := ih hp
        exact ⟨j,Nat.lt_succ_of_lt hj,hfirst⟩
  · rintro ⟨j,hj,hprefix,hfail⟩ hall
    exact hfail (hall j hj)

theorem conditional_first_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : ℕ → Set Ω) (j : ℕ) {ε : ℝ} (nonnegative : 0 ≤ ε)
    (conditional : 0 < μ.real (agreeingPrefix good j) →
      μ.real (first good j) / μ.real (agreeingPrefix good j) ≤ ε) :
    μ.real (first good j) ≤ ε := by
  by_cases positive : 0 < μ.real (agreeingPrefix good j)
  · have h := (div_le_iff₀ positive).mp (conditional positive)
    exact h.trans (by nlinarith [measureReal_le_one (μ := μ) (s := agreeingPrefix good j)])
  · have hz : μ.real (agreeingPrefix good j) = 0 := le_antisymm (le_of_not_gt positive)
      ENNReal.toReal_nonneg
    have hf : μ.real (first good j) = 0 :=
      measureReal_mono_null inter_subset_left hz
    simpa only [hf] using nonnegative

theorem failure_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : ℕ → Set Ω) (m : ℕ) (ε : ℕ → ℝ)
    (nonnegative : ∀ j < m, 0 ≤ ε j)
    (conditional : ∀ j < m, 0 < μ.real (agreeingPrefix good j) →
      μ.real (first good j) / μ.real (agreeingPrefix good j) ≤ ε j) :
    μ.real (agreeingPrefix good m)ᶜ ≤ ∑ j ∈ Finset.range m, ε j := by
  rw [first_failure]
  apply (measureReal_biUnion_finset_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  exact conditional_first_bound μ good j (nonnegative j (Finset.mem_range.mp hj))
    (conditional j (Finset.mem_range.mp hj))

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

def nativeRecord (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (ω : Ω) :
    Bool → ℕ → ActionSlot (Fin N) := fun c k ↦ E.supportRecord H c k ω

theorem nativeRecord_measurable (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) :
    Measurable (nativeRecord E H) :=
  Measurable.of_eval fun c ↦ Measurable.of_eval (E.support_record_measurable H c)

theorem preserved_prefix {X : Type*} (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (decode : ℕ → (Bool → ℕ → ActionSlot (Fin N)) → X)
    (reference : ℕ → X) (operation : ℕ → X → X) (m : ℕ) (good : ℕ → Set Ω)
    (reference_step : ∀ j < m, reference (j + 1) = operation j (reference j))
    (ω : Ω) (initial : decode 0 (nativeRecord E H ω) = reference 0)
    (certified : ∀ j < m, ω ∈ agreeingPrefix good j → ω ∈ good j →
      decode (j + 1) (nativeRecord E H ω) = operation j (decode j (nativeRecord E H ω))) :
    ∀ k ≤ m, ω ∈ agreeingPrefix good k → decode k (nativeRecord E H ω) = reference k := by
  intro k
  induction k with
  | zero => intros; exact initial
  | succ k ih =>
    intro hk hp
    have hk' : k < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
    have hprefix : ω ∈ agreeingPrefix good k := fun j hj ↦ hp j (Nat.lt_succ_of_lt hj)
    rw [certified k hk' hprefix (hp k (Nat.lt_succ_self k)), ih (Nat.le_of_lt hk') hprefix,
      reference_step k hk']

theorem terminal_bound {X B : Type*} (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (decode : ℕ → (Bool → ℕ → ActionSlot (Fin N)) → X)
    (verdict : X → B) (reference : ℕ → X) (operation : ℕ → X → X)
    (m : ℕ) (good : ℕ → Set Ω) (ε : ℕ → ℝ)
    (reference_step : ∀ j < m, reference (j + 1) = operation j (reference j))
    (initial : ∀ ω, decode 0 (nativeRecord E H ω) = reference 0)
    (certified : ∀ ω j, j < m → ω ∈ agreeingPrefix good j → ω ∈ good j →
      decode (j + 1) (nativeRecord E H ω) = operation j (decode j (nativeRecord E H ω)))
    (nonnegative : ∀ j < m, 0 ≤ ε j)
    (conditional : ∀ j < m, 0 < E.ground.μ.real (agreeingPrefix good j) →
      E.ground.μ.real (first good j) / E.ground.μ.real (agreeingPrefix good j) ≤ ε j) :
    E.ground.μ.real {ω | verdict (decode m (nativeRecord E H ω)) ≠ verdict (reference m)} ≤
      ∑ j ∈ Finset.range m, ε j := by
  let := E.ground.probability
  apply (measureReal_mono (μ := E.ground.μ) (s₂ := (agreeingPrefix good m)ᶜ) ?_).trans
    (failure_bound E.ground.μ good m ε nonnegative conditional)
  intro ω hn hp
  apply hn
  exact congrArg verdict (preserved_prefix E H decode reference operation m good
    reference_step ω (initial ω) (certified ω) m le_rfl hp)

theorem exact_terminal {X B : Type*} (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (decode : ℕ → (Bool → ℕ → ActionSlot (Fin N)) → X)
    (verdict : X → B) (reference : ℕ → X) (operation : ℕ → X → X) (m : ℕ)
    (reference_step : ∀ j < m, reference (j + 1) = operation j (reference j))
    (initial : ∀ ω, decode 0 (nativeRecord E H ω) = reference 0)
    (exact_operation : ∀ ω j, j < m →
      decode (j + 1) (nativeRecord E H ω) = operation j (decode j (nativeRecord E H ω))) :
    ∀ ω, verdict (decode m (nativeRecord E H ω)) = verdict (reference m) := by
  intro ω
  apply congrArg verdict
  exact preserved_prefix E H decode reference operation m (fun _ ↦ univ)
    reference_step ω (initial ω) (fun j hj _ _ ↦ exact_operation ω j hj) m le_rfl
    (by simp [agreeingPrefix])

theorem terminal_bound_ae {X B : Type*} (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (decode : ℕ → (Bool → ℕ → ActionSlot (Fin N)) → X)
    (verdict : X → B) (reference : ℕ → X) (operation : ℕ → X → X)
    (m : ℕ) (good : ℕ → Set Ω) (ε : ℕ → ℝ)
    (reference_step : ∀ j < m, reference (j + 1) = operation j (reference j))
    (initial : ∀ᵐ ω ∂E.ground.μ, decode 0 (nativeRecord E H ω) = reference 0)
    (certified : ∀ j < m, ∀ᵐ ω ∂E.ground.μ,
      ω ∈ agreeingPrefix good j → ω ∈ good j →
      decode (j + 1) (nativeRecord E H ω) = operation j (decode j (nativeRecord E H ω)))
    (nonnegative : ∀ j < m, 0 ≤ ε j)
    (conditional : ∀ j < m, 0 < E.ground.μ.real (agreeingPrefix good j) →
      E.ground.μ.real (first good j) / E.ground.μ.real (agreeingPrefix good j) ≤ ε j) :
    E.ground.μ.real {ω | verdict (decode m (nativeRecord E H ω)) ≠ verdict (reference m)} ≤
      ∑ j ∈ Finset.range m, ε j := by
  let := E.ground.probability
  have hmono : ∀ᵐ ω ∂E.ground.μ,
      ω ∈ {ω | verdict (decode m (nativeRecord E H ω)) ≠ verdict (reference m)} →
      ω ∈ (agreeingPrefix good m)ᶜ := by
    filter_upwards [initial, ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (certified j)] with ω h0 hc
    intro hn hp
    exact hn (congrArg verdict (preserved_prefix E H decode reference operation m good
      reference_step ω h0 (fun j hj ↦ hc j hj) m le_rfl hp))
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hmono)).trans
    (failure_bound E.ground.μ good m ε nonnegative conditional)

theorem exact_terminal_ae {X B : Type*} (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (decode : ℕ → (Bool → ℕ → ActionSlot (Fin N)) → X)
    (verdict : X → B) (reference : ℕ → X) (operation : ℕ → X → X) (m : ℕ)
    (reference_step : ∀ j < m, reference (j + 1) = operation j (reference j))
    (initial : ∀ᵐ ω ∂E.ground.μ, decode 0 (nativeRecord E H ω) = reference 0)
    (exact_operation : ∀ j < m, ∀ᵐ ω ∂E.ground.μ,
      decode (j + 1) (nativeRecord E H ω) = operation j (decode j (nativeRecord E H ω))) :
    ∀ᵐ ω ∂E.ground.μ,
      verdict (decode m (nativeRecord E H ω)) = verdict (reference m) := by
  filter_upwards [initial, ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (exact_operation j)] with ω h0 hc
  exact congrArg verdict (preserved_prefix E H decode reference operation m (fun _ ↦ univ)
    reference_step ω h0 (fun j hj _ _ ↦ hc j hj) m le_rfl (by simp [agreeingPrefix]))

theorem preserved_prefix_ae {X : Type*} (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (decode : ℕ → (Bool → ℕ → ActionSlot (Fin N)) → X)
    (reference : ℕ → X) (operation : ℕ → X → X) (m : ℕ) (good : ℕ → Set Ω)
    (reference_step : ∀ j < m, reference (j + 1) = operation j (reference j))
    (initial : ∀ᵐ ω ∂E.ground.μ, decode 0 (nativeRecord E H ω) = reference 0)
    (certified : ∀ j < m, ∀ᵐ ω ∂E.ground.μ,
      ω ∈ agreeingPrefix good j → ω ∈ good j →
      decode (j + 1) (nativeRecord E H ω) = operation j (decode j (nativeRecord E H ω))) :
    ∀ᵐ ω ∂E.ground.μ, ∀ k ≤ m, ω ∈ agreeingPrefix good k →
      decode k (nativeRecord E H ω) = reference k := by
  filter_upwards [initial, ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (certified j)] with ω h0 hc
  exact preserved_prefix E H decode reference operation m good reference_step ω h0
    (fun j hj ↦ hc j hj)

theorem terminal_measurable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
    [MeasurableEq B] (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (decode : ℕ → (Bool → ℕ → ActionSlot (Fin N)) → X)
    (verdict : X → B) (reference : ℕ → X) (m : ℕ)
    (hdecode : Measurable (decode m)) (hverdict : Measurable verdict) :
    MeasurableSet {ω | verdict (decode m (nativeRecord E H ω)) ≠ verdict (reference m)} := by
  exact (measurableSet_eq_fun (hverdict.comp (hdecode.comp (nativeRecord_measurable E H)))
    measurable_const).compl

end
end MindFormal.FiniteClassicalCoupling
