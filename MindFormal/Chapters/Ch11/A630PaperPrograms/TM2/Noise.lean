import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.NativeBlock
import MindFormal.Run.RestartedExcursion
import MindFormal.Run.A595Paper.NativeCut
import MindFormal.Tools.A630PaperPrograms.Certificates

set_option linter.style.header false

namespace MindFormal.A630TM2
noncomputable section
open Set MeasureTheory ProbabilityTheory Logic.L82.Paper
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

def ordinaryAllowance {N : ℕ} (K : ℝ) : OrdinaryRows N → ℝ
  | .inl _ => activityNoiseRoom N
  | .inr _ => relationNoiseRoom N K

theorem ordinary_allowance_positive (P : Parameters N)
    {K : ℝ} (hK : 0 < K) (k : OrdinaryRows N) : 0 < ordinaryAllowance K k := by
  have hN : (4 : ℝ) ≤ N := by exact_mod_cast P.size
  cases k with
  | inl i => exact activity_noise_room_positive hN
  | inr ij => exact relation_noise_room_positive hN hK

def ordinaryConstant (P : Parameters N)
    (E : StateExperiment Ω N 2 Unit Unit (PageFamily.Coord N))
    (hmind : E.mind = P.mind) : ConstantInstanceNoise E.mind :=
  ⟨PageFamily.matrix P.σ, fun z ↦ by rw [hmind]; rfl⟩

def ordinarySumPrice (N : ℕ) (K σ : ℝ) : ℝ :=
  2 * N * Real.exp (-((activityNoiseRoom N) ^ 2 / (2 * σ ^ 2))) +
    2 * (N : ℝ) ^ 2 * Real.exp (-((relationNoiseRoom N K) ^ 2 / (2 * σ ^ 2)))

theorem ordinary_stopped_bill (P : Parameters N)
    (E : StateExperiment Ω N 2 Unit Unit (PageFamily.Coord N)) (hmind : E.mind = P.mind)
    (K : ℝ) :
    (∑ d ∈ Finset.univ.filter
      (fun d : OrdinaryRows N ↦ (ordinaryConstant P E hmind).matrix (ordinaryCoordinate d) ≠ 0),
      2 * Real.exp (-((ordinaryAllowance K d) ^ 2 /
        (2 * loadNormSq ((ordinaryConstant P E hmind).matrix (ordinaryCoordinate d)) * 1)))) =
      ordinarySumPrice N K P.σ := by
  have hn (d : OrdinaryRows N) :
      (ordinaryConstant P E hmind).matrix (ordinaryCoordinate d) ≠ 0 := by
    intro h
    have hh := congrFun h (ordinaryCoordinate d)
    cases d <;>
      simp [ordinaryConstant, ordinaryCoordinate, PageFamily.matrix, P.σ_pos.ne'] at hh
  have hs (d : OrdinaryRows N) :
      loadNormSq ((ordinaryConstant P E hmind).matrix (ordinaryCoordinate d)) = P.σ ^ 2 := by
    cases d <;> simp [ordinaryConstant, ordinaryCoordinate, PageFamily.matrix, loadNormSq]
  rw [Finset.filter_eq_self.mpr (fun d _ ↦ hn d)]
  simp only [hs, mul_one]
  simp [OrdinaryRows, ordinaryAllowance, ordinarySumPrice, Fintype.sum_sum_type]
  ring

theorem ordinary_stopped_probability (P : Parameters N)
    (E : StateExperiment Ω N 2 Unit Unit (PageFamily.Coord N)) (hmind : E.mind = P.mind)
    {K : ℝ} (hK : 0 < K) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ, τ ω + 1 ≤ E.horizon) :
    E.ground.μ.real (E.ownExcursion ordinaryCoordinate (ordinaryAllowance K) τ 1) ≤
      ordinarySumPrice N K P.σ := by
  have h := E.ownExcursion_probability (ordinaryConstant P E hmind) ordinaryCoordinate
    (ordinaryAllowance K) (ordinary_allowance_positive P hK) hτ 1 (by norm_num) hH
  simpa only [NNReal.coe_one, ordinary_stopped_bill] using h

def failurePrice (n : ℕ) : ℝ := min 1 (sumPrice (n + 4) (fixedNoise n))

theorem quiet_of_no_excursion (n : ℕ)
    (E : StateExperiment Ω (n + 4) 2 Unit Unit (PageFamily.Coord (n + 4)))
    (τ : Ω → ℝ≥0) (ω : Ω) (hg : E.own.data.toPhysicalNoiseData.Good ω)
    (hgood : ω ∉ E.ownExcursion ordinaryCoordinate
      (ordinaryAllowance (preparedRowRadius n)) τ 1) :
    Quiet n (E.supportHistory ω) (τ ω) := by
  have h (r : ℝ) := E.driver_of_no_excursion ordinaryCoordinate
    (ordinaryAllowance (preparedRowRadius n)) (r := r) hg hgood
  constructor
  · intro i s hs
    have hh := h ((τ ω : ℝ) + s) ⟨by linarith [hs.1], by
      change (τ ω : ℝ) + s ≤ (τ ω : ℝ) + 1
      linarith [hs.2]⟩ (.inl i)
    simpa only [ordinaryCoordinate, ordinaryAllowance, Nat.cast_add, Nat.cast_ofNat,
      Real.toNNReal_coe] using hh
  · intro s hs i j
    have hh := h ((τ ω : ℝ) + s) ⟨by linarith [hs.1], by
      change (τ ω : ℝ) + s ≤ (τ ω : ℝ) + 1
      linarith [hs.2]⟩ (.inr (i, j))
    simpa only [ordinaryCoordinate, ordinaryAllowance, Nat.cast_add, Nat.cast_ofNat,
      Real.toNNReal_coe] using hh

theorem failure_price_bounds (n : ℕ) : 0 < failurePrice n ∧ failurePrice n < 1 / 2 := by
  have hp : 0 < sumPrice (n + 4) (fixedNoise n) := by
    dsimp [sumPrice]
    positivity
  exact ⟨lt_min (by norm_num) hp, (min_le_right _ _).trans_lt (fixed_noise_price n)⟩

theorem failure_price_eq (n : ℕ) : failurePrice n = sumPrice (n + 4) (fixedNoise n) :=
  min_eq_right (by linarith [fixed_noise_price n])

/-- The conditional TM2.7 allowance at an arbitrary original stopping cut,
conditioning on the complete known entering event, not just its label. -/
theorem ordinary_stopped_conditional (n : ℕ)
    (E : StateExperiment Ω (n + 4) 2 Unit Unit (PageFamily.Coord (n + 4)))
    (hmind : E.mind = (fixedParameters n).mind) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ, τ ω + 1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    E.ground.μ.real (A ∩ E.ownExcursion ordinaryCoordinate
      (ordinaryAllowance (preparedRowRadius n)) τ 1) / E.ground.μ.real A ≤ failurePrice n := by
  have h := E.ownExcursion_conditional (ordinaryConstant (fixedParameters n) E hmind)
    ordinaryCoordinate (ordinaryAllowance (preparedRowRadius n))
    (ordinary_allowance_positive (fixedParameters n) (prepared_radius_positive n))
    hτ 1 (by norm_num) hH hA
  simp only [NNReal.coe_one, ordinary_stopped_bill] at h
  rw [failure_price_eq]
  simpa only [sumPrice, ordinarySumPrice, fixedParameters, preparedRowRadius,
    activityRoom, Nat.cast_add, Nat.cast_ofNat] using h

theorem ordinary_native_conditional (n : ℕ)
    (E : StateExperiment Ω (n + 4) 2 Unit Unit (PageFamily.Coord (n + 4)))
    (hmind : E.mind = (fixedParameters n).mind) (k : ℕ) (D : ℝ≥0)
    (hD : D + 1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[(A595Paper.actCut_stopping E k D).measurableSpace] A) :
    E.ground.μ.real (A ∩ E.ownExcursion ordinaryCoordinate
      (ordinaryAllowance (preparedRowRadius n)) (A595Paper.actCut E k D) 1) /
        E.ground.μ.real A ≤ failurePrice n :=
  ordinary_stopped_conditional n E hmind (A595Paper.actCut_stopping E k D)
    (Filter.Eventually.of_forall fun ω ↦
      (add_le_add (A595Paper.actCut_le E k D ω) le_rfl).trans hD) hA

/-- One amplitude and the same selected original innovation rows serve
every finite length. Earlier certificates are known at the next start;
their product probability is derived from the original Brownian past. -/
theorem prefix_noise (n : ℕ)
    (E : StateExperiment Ω (n + 4) 2 Unit Unit (PageFamily.Coord (n + 4)))
    (hmind : E.mind = (fixedParameters n).mind)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧
      (1 - failurePrice n) ^ count ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ k < count, ω ∉ E.ownExcursion ordinaryCoordinate
          (ordinaryAllowance (preparedRowRadius n)) (fun _ ↦ (k : ℝ≥0)) 1 := by
  let := E.ground.probability
  let K := preparedRowRadius n
  let C := ordinaryConstant (fixedParameters n) E hmind
  let τ : ℕ → Ω → ℝ≥0 := fun k _ ↦ k
  let bad := fun k ↦ E.ownExcursion ordinaryCoordinate (ordinaryAllowance K) (τ k) 1
  have hτ (k : ℕ) : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ k ω : WithTop ℝ≥0)) := isStoppingTime_const _ _
  have hhor (k : ℕ) (hk : k < count) :
      ∀ᵐ ω ∂E.ground.μ, τ k ω + 1 ≤ E.horizon :=
    Filter.Eventually.of_forall fun _ ↦ by
      have hk' : (k : ℝ≥0) + 1 ≤ (count : ℝ≥0) + 1 := by
        exact_mod_cast Nat.add_le_add_right hk.le 1
      exact hk'.trans hH
  have hm (k : ℕ) (hk : k < count) : MeasurableSet (bad k) :=
    E.ownExcursion_measurable C ordinaryCoordinate (ordinaryAllowance K) (hτ k) 1 (hhor k hk)
  have hb (k : ℕ) (hk : k < count) : E.ground.μ.real (bad k) ≤ failurePrice n := by
    apply le_min (by simp)
    simpa only [bad, τ, K, fixedParameters, sumPrice, ordinarySumPrice,
      preparedRowRadius, activityRoom, Nat.cast_add, Nat.cast_ofNat] using
      ordinary_stopped_probability (fixedParameters n) E hmind (prepared_radius_positive n)
        (hτ k) (hhor k hk)
  have hp := E.ownExcursion_prefix C (fun _ ↦ ordinaryCoordinate)
    (fun _ ↦ ordinaryAllowance K) τ hτ 1 count
    (fun k _ _ ↦ by simp [τ]) hhor univ MeasurableSet.univ count le_rfl
  let goodPrefix := prefixEvent (fun k ↦ (bad k)ᶜ) count
  have hpm : MeasurableSet goodPrefix := by
    simpa only [goodPrefix, bad, univ_inter] using (hτ count).measurableSpace_le _ hp.1
  have hprod : (1 - failurePrice n) ^ count ≤ E.ground.μ.real goodPrefix := by
    have hp' : E.ground.μ.real goodPrefix =
        ∏ k ∈ Finset.range count, E.ground.μ.real (bad k)ᶜ := by
      simpa only [goodPrefix, bad, univ_inter, probReal_univ, one_mul] using hp.2
    have hconst : (1 - failurePrice n) ^ count =
        ∏ _k ∈ Finset.range count, (1 - failurePrice n) := by simp
    rw [hp', hconst]
    apply Finset.prod_le_prod₀
    · intro k _
      linarith [(failure_price_bounds n).2]
    · intro k hk
      have hc := probReal_add_probReal_compl (μ := E.ground.μ)
        (hm k (Finset.mem_range.mp hk))
      linarith [hb k (Finset.mem_range.mp hk)]
  let S := E.own.data.toPhysicalNoiseData
  let good := goodPrefix ∩ S.Good
  have hgm : MeasurableSet good :=
    hpm.inter ((S.filtration.le 0) _ (physicalBrownian_good_measurable S))
  have heq : good =ᵐ[E.ground.μ] goodPrefix := by
    filter_upwards [physicalBrownian_good_ae S] with ω hω
    exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
  refine ⟨good, hgm, ?_, ?_⟩
  · rw [measureReal_congr heq]
    exact hprod
  · intro ω hω
    refine ⟨hω.2, ?_⟩
    have hall (k : ℕ) : ω ∈ prefixEvent (fun j ↦ (bad j)ᶜ) k →
        ∀ j < k, ω ∉ bad j := by
      induction k with
      | zero => intro _ j hj; omega
      | succ k ih =>
        intro hk j hj
        by_cases h : j < k
        · exact ih hk.1 j h
        · have he : j = k := by omega
          subst j
          exact hk.2
    exact hall count hω.1

end
end MindFormal.A630TM2

