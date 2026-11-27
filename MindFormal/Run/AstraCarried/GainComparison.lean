import MindFormal.Equations.BoxCoefficients

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set
open scoped NNReal
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Λ]

/-- Comparison coefficients only. The actual instance always retains
its strictly positive gain. A zero choice is used to estimate the full
positive-gain continuation, with the omitted II drift explicitly paid. -/
def gainComparison (d : MindDriftData C n T Λ) (m : ℝ) : MindDriftData C n T Λ :=
  {d with gain := fun _ ↦ m}

theorem gainComparison_regular (d : MindDriftData C n T Λ)
    (hd : PhysicalCoefficientRegularity d) (m : ℝ) :
    PhysicalCoefficientRegularity (gainComparison d m) := by
  refine { hd with gain := ?_, gain_bound := ?_ }
  · intro B _
    exact ⟨0, (LipschitzWith.const m).lipschitzOnWith⟩
  · exact ⟨|m|, abs_nonneg _, fun _ _ ↦ le_rfl⟩

omit [Fintype T] in
theorem gainComparison_drift (d : MindDriftData C n T Λ) (m : ℝ)
    (u q : C → ℝ) (s : MindState C n T Λ) (j : CoordinateIndex C n T Λ) :
    assembledDrift (gainComparison d m) u q s j =
      match j with
      | .inl _ => m * assembledDrift (gainComparison d 1) u q s j
      | .inr _ => assembledDrift (gainComparison d 1) u q s j := by
  rcases j with ij | (i | (iba | il))
  · simp [assembledDrift, gainComparison, mul_comm]
  · rfl
  · rfl
  · rfl

/-- The full drift has one common state Lipschitz bound for every
gain between zero and one. This avoids a circular choice of a small gain
against an uncontrolled gain-dependent comparison constant. -/
theorem gainComparison_difference (d : MindDriftData C n T Λ) {m : ℝ}
    (hm : 0 ≤ m) (hm1 : m ≤ 1) (u q : C → ℝ)
    (s z : MindState C n T Λ) :
    ‖assembledDrift (gainComparison d m) u q s -
      assembledDrift (gainComparison d m) u q z‖ ≤
      ‖assembledDrift (gainComparison d 1) u q s -
        assembledDrift (gainComparison d 1) u q z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  have h := norm_le_pi_norm
    (assembledDrift (gainComparison d 1) u q s -
      assembledDrift (gainComparison d 1) u q z) j
  change |assembledDrift (gainComparison d m) u q s j -
    assembledDrift (gainComparison d m) u q z j| ≤ _
  rw [gainComparison_drift d m u q s j, gainComparison_drift d m u q z j]
  cases j with
  | inl ij =>
    dsimp only
    rw [← mul_sub, abs_mul, abs_of_nonneg hm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm1).trans h
  | inr j => exact h

/-- Freezing II in the reference incurs its entire original two-writer
drift, bounded linearly in the actual positive gain. III and D4 are equal. -/
theorem gainComparison_defect (d : MindDriftData C n T Λ) {m : ℝ}
    (hm : 0 ≤ m) (u q : C → ℝ) (s : MindState C n T Λ) :
    ‖assembledDrift (gainComparison d m) u q s -
      assembledDrift (gainComparison d 0) u q s‖ ≤
      m * ‖assembledDrift (gainComparison d 1) u q s‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  change |assembledDrift (gainComparison d m) u q s j -
    assembledDrift (gainComparison d 0) u q s j| ≤ _
  rw [gainComparison_drift d m u q s j, gainComparison_drift d 0 u q s j]
  cases j with
  | inl ij =>
    dsimp only
    rw [zero_mul, sub_zero, abs_mul, abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (assembledDrift (gainComparison d 1) u q s) (.inl ij)) hm
  | inr j => simpa only [sub_self, abs_zero] using mul_nonneg hm (norm_nonneg _)

theorem gainComparison_lipschitz (d : MindDriftData C n T Λ)
    (hd : PhysicalCoefficientRegularity d) {m U R : ℝ}
    (hm : 0 ≤ m) (hm1 : m ≤ 1) (u q : C → ℝ)
    (hu : ‖u‖ ≤ U) (hun : 0 ≤ u) (hqb : ∀ i, q i ∈ ({0, 1} : Set ℝ)) :
    LipschitzOnWith (fullBoxLipschitz (gainComparison d 1)
      (gainComparison_regular d hd 1) U R)
      (assembledDrift (gainComparison d m) u q)
      {s | ‖s‖ ≤ R ∧ ∀ i, 0 ≤ mindTrace s i} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs z hz
  have h := (physicalDrift_box_lipschitz (gainComparison d 1)
    (gainComparison_regular d hd 1) u q hu hun hqb).dist_le_mul s hs z hz
  rw [dist_eq_norm, dist_eq_norm] at h ⊢
  exact (gainComparison_difference d hm hm1 u q s z).trans h

end
end MindFormal.AstraCarried
