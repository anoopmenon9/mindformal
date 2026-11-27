import MindFormal.Tools.GroupsWorld.ParameterizedCoefficients
import MindFormal.Tools.GroupsWorld.BaseCapCoefficients
import MindFormal.Equations.AssembledRegularity
import MindFormal.Run.AssembledContinuation
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Full native I--III/D4 coefficients against the original source bank.
The loading hypotheses concern vectors of rows, including their directions.
These are coefficient data; no path, record or identification is an input. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open ItoFiltration

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- A real-coordinate coefficient extension usable by the primitive solver.
Physical agreement and the remaining native admission conditions are checked
separately. The shared countable source index is not replaced or recoded. -/
structure NativeHSLoading (C : Type*) (n : ℕ) (V Λ J : Type*)
    [Fintype C] [Fintype V] [Fintype Λ] where
  amp : MindArguments C n V Λ → HilbertLoading (CoordinateIndex C n V Λ) J
  regular : LocallyLipschitz amp
  growth : ∃ G : ℝ, 0 ≤ G ∧ ∀ u q s, ‖q‖ ≤ 1 →
    ‖amp (u, q, s)‖ ≤ G * (1 + ‖u‖ + ‖s‖)
  base_bound : ∃ G : ℝ, 0 ≤ G ∧ ∀ u q s,
    ‖loadingSelect mindBaseCoordinate (amp (u, q, s))‖ ≤ G
  trace_zero : ∀ u q s i l j, amp (u, q, s) (.inr (.inr (.inr (i, l)))) j = 0

def nativeArgumentReassoc
    (z : ((C → ℝ) × (C → ℝ)) × MindState C n V Λ) : MindArguments C n V Λ :=
  (z.1.1, z.1.2, z.2)

theorem nativeArgumentReassoc_lipschitz :
    LipschitzWith 1 (nativeArgumentReassoc (C := C) (n := n) (V := V) (Λ := Λ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [nativeArgumentReassoc, Prod.dist_eq, NNReal.coe_one, one_mul, max_assoc]
  exact le_rfl

theorem exists_native_coefficients
    (d : MindDriftData C n V Λ) (hd : MindCoefficientRegularity d)
    (a : NativeHSLoading C n V Λ J)
    (u q : ℝ≥0 × Ω → C → ℝ)
    (hu : StronglyMeasurable[ℱ.predictable] u)
    (hq : StronglyMeasurable[ℱ.predictable] q)
    (U : ℝ≥0) (hub : ∀ z, ‖u z‖ ≤ U) (hqb : ∀ z, ‖q z‖ ≤ 1) :
    ∃ c : HSLocalCoeff ℱ (CoordinateIndex C n V Λ) J,
      (∀ z s, c.drift z s = assembledDrift d (u z) (q z) s) ∧
      (∀ z s, c.amp z s = a.amp (u z, q z, s)) := by
  have hr := (nativeArgumentReassoc_lipschitz (C := C) (n := n) (V := V) (Λ := Λ)).locallyLipschitz
  let F : MindArguments C n V Λ → MindState C n V Λ :=
    fun z ↦ assembledDrift d z.1 z.2.1 z.2.2
  have hF : LocallyLipschitz F := assembledDrift_localLipschitz d hd
  have hf := hF.comp hr
  have hg := a.regular.comp hr
  have hp : StronglyMeasurable[ℱ.predictable] (fun z ↦ (u z, q z)) := hu.prodMk hq
  have hb : ∀ z, ‖(u z, q z)‖ ≤ (U + 1 : ℝ≥0) := by
    intro z
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(hub z).trans (by simp), (hqb z).trans (by simp)⟩
  obtain ⟨c, hcβ, hca⟩ := exists_parameterized_coefficients
    (ℱ := ℱ) (Ω := Ω) (E := (C → ℝ) × (C → ℝ))
    (I := CoordinateIndex C n V Λ) (J := J)
    (F ∘ nativeArgumentReassoc) (a.amp ∘ nativeArgumentReassoc)
    hf hg (fun z ↦ (u z, q z)) hp (U + 1) hb
  refine ⟨c, ?_, ?_⟩
  · intro z s
    simpa only [Function.comp_apply, nativeArgumentReassoc, F] using hcβ z s
  · intro z s
    simpa only [Function.comp_apply, nativeArgumentReassoc] using hca z s

variable [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Construct the full reflected native equation for a bounded predictable
fixed-history input and mode. Nonexplosion is derived in two stages. -/
theorem exists_native_realization
    (d : MindDriftData C n V Λ) (hd : MindCoefficientRegularity d)
    (a : NativeHSLoading C n V Λ J) (hB : BrownianFiltration μ ℱ B)
    (u q : ℝ≥0 × Ω → C → ℝ)
    (hu : StronglyMeasurable[ℱ.predictable] u)
    (hq : StronglyMeasurable[ℱ.predictable] q)
    (U : ℝ≥0) (hub : ∀ z, ‖u z‖ ≤ U) (hqb : ∀ z, ‖q z‖ ≤ 1)
    {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ}
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hs₀ : StronglyMeasurable[ℱ 0] s₀) (hs₀2 : MemLp s₀ 2 μ) :
    ∃ c : HSLocalCoeff ℱ (CoordinateIndex C n V Λ) J,
      (∀ z s, c.drift z s = assembledDrift d (u z) (q z) s) ∧
      (∀ z s, c.amp z s = a.amp (u z, q z, s)) ∧
      Nonempty (c.Realization hB H (.floor mindFloor) s₀) := by
  obtain ⟨c, hcβ, hca⟩ := exists_native_coefficients d hd a u q hu hq U hub hqb
  refine ⟨c, hcβ, hca, ?_⟩
  obtain ⟨G, hG, hbase⟩ := a.base_bound
  let K₀ : ℝ≥0 := ⟨d.activity.ν + 2 * ‖d.rate‖ + G, by
    have := d.activity.ν_pos.le
    positivity⟩
  apply c.exists_realization_of_base_growth hB mindBaseCoordinate mindFloor hnull hs₀ hs₀2
    (K₀ := K₀)
  · intro z s
    rw [hcβ]
    exact (assembledBase_growth d (u z) (q z) s).trans
      (mul_le_mul_of_nonneg_right
        (show d.activity.ν + 2 * ‖d.rate‖ ≤ d.activity.ν + 2 * ‖d.rate‖ + G from
          le_add_of_nonneg_right hG) (by positivity))
  · intro z s
    rw [hca]
    apply (hbase _ _ _).trans
    have hKG : G ≤ (K₀ : ℝ) := by
      change G ≤ d.activity.ν + 2 * ‖d.rate‖ + G
      have := d.activity.ν_pos.le
      linarith [norm_nonneg d.rate]
    exact hKG.trans (le_mul_of_one_le_right K₀.coe_nonneg
      (le_add_of_nonneg_right (norm_nonneg _)))
  · intro R
    obtain ⟨L, hL, hb⟩ := assembled_bounded_base_growth d hd U.coe_nonneg R.coe_nonneg
    obtain ⟨A, hA, ha⟩ := a.growth
    let K : ℝ≥0 := ⟨L + A * (1 + U), by positivity⟩
    refine ⟨K, fun z s hs ↦ ?_⟩
    constructor
    · rw [hcβ]
      exact (hb _ _ _ (hub z) (hqb z) hs).trans
        (mul_le_mul_of_nonneg_right
          (show L ≤ L + A * (1 + (U : ℝ)) from le_add_of_nonneg_right (by positivity))
          (by positivity))
    · rw [hca]
      have h := ha (u z) (q z) s (hqb z)
      have hu' := hub z
      have hn := norm_nonneg s
      change _ ≤ (L + A * (1 + ↑U)) * (1 + ‖s‖)
      nlinarith [mul_nonneg hA (mul_nonneg U.coe_nonneg hn)]

end
end MindFormal.GroupsWorld
