import MindFormal.Equations.Scores
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- 03.14 D2: the polynomial upper envelope for route depth d. -/
def depthEnvelope (a c ν : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  a * c ^ d * ν ^ (d + 1) * t ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)

/-- 03.14 D2: successive factorial envelopes differentiate to νc times the
preceding envelope. This identity supplies the route-depth induction rather
than assuming the desired polynomial delay bound. -/
theorem depthEnvelope_step (a c ν t : ℝ) (d : ℕ) :
    HasDerivAt (depthEnvelope a c ν (d + 1)) (ν * c * depthEnvelope a c ν d t) t := by
  convert (((hasDerivAt_id t).pow (d + 2)).const_mul
    (a * c ^ (d + 1) * ν ^ (d + 2))).div_const (Nat.factorial (d + 2) : ℝ) using 1
  · rfl
  · have hf : (Nat.factorial (d + 2) : ℝ) =
        ((d : ℝ) + 2) * (Nat.factorial (d + 1) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    dsimp [depthEnvelope, id_eq]
    rw [hf]
    have hd : (Nat.factorial (d + 1) : ℝ) ≠ 0 := by positivity
    have hd' : (d : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- 03.14.
For a nonnegative horizon H, suppose both curves are differentiable throughout [0,H], the
first derivative never exceeds the second, and the first starting value is no larger. Then the
first curve is no larger at H. -/
theorem derivative_upper {H : ℝ} {X U X' U' : ℝ → ℝ} (hH : 0 ≤ H)
    (hX : ∀ t ∈ Set.Icc 0 H, HasDerivAt X (X' t) t)
    (hU : ∀ t ∈ Set.Icc 0 H, HasDerivAt U (U' t) t)
    (hd : ∀ t ∈ Set.Icc 0 H, X' t ≤ U' t) (h0 : X 0 ≤ U 0) : X H ≤ U H := by
  have hder : ∀ t ∈ Set.Icc 0 H, HasDerivAt (fun s ↦ U s - X s) (U' t - X' t) t :=
    fun t ht ↦ (hU t ht).sub (hX t ht)
  have hm : MonotoneOn (fun s ↦ U s - X s) (Set.Icc 0 H) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 H)
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hder t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ sub_nonneg.mpr (hd t (interior_subset ht)))
  have := hm ⟨le_rfl, hH⟩ ⟨hH, le_rfl⟩ hH
  linarith

end
end MindFormal
