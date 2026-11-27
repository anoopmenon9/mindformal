import MindFormal.Run.RetellingSeparation.NativeRelease
import MindFormal.Run.NativeLocality

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open Set

/-- Support at every release of the ACTUAL schedule yields the complete
future timed record. Earlier records enter through the actual release d of
slot k. All returns must be included when verifying the support inequalities. -/
theorem native_release_lattice {N : ℕ} {g f : ℝ → Fin N → ℝ} {H θ d : ℝ}
    (S : NativeSchedule g f H θ) (k : ℕ) (hd : S.release k=d) (i : Fin N)
    (qualifies : ∀ t∈Icc d H,0≤g t i)
    (dominates : ∀ t∈Icc d H,∀ j,j≠i → 0≤g t j → f t j<f t i) :
    ∀ m : ℕ,d+(m:ℝ)*θ≤H → (S.search (k+m)).event=some (d+(m:ℝ)*θ,i) := by
  intro m
  induction m with
  | zero =>
    intro hH
    simp only [Nat.cast_zero,zero_mul,add_zero] at hH
    simpa only [Nat.add_zero,Nat.cast_zero,zero_mul,add_zero] using
      RetellingSeparation.event_at_release (S.search k) hd hH i
        (qualifies d ⟨le_rfl,hH⟩) (dominates d ⟨le_rfl,hH⟩)
  | succ m ih =>
    intro hm
    have hprev : d+(m:ℝ)*θ≤H := by
      have hpos := S.positive_pause
      push_cast at hm
      nlinarith
    have hrel : S.release (k+(m+1))=d+((m+1:ℕ):ℝ)*θ := by
      rw [show k+(m+1)=(k+m)+1 by omega,S.next_release (k+m) _ _ (ih hprev)]
      push_cast
      ring
    exact RetellingSeparation.event_at_release (S.search (k+(m+1))) hrel hm i
      (qualifies _ ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) S.positive_pause.le),hm⟩)
      (dominates _ ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) S.positive_pause.le),hm⟩)

/-- The exact number of releases through the inclusive deadline. This
counts a release at H and gives zero when the actual release is later. -/
theorem release_lattice_count {θ d H : ℝ} (hθ : 0<θ) (hdH : d≤H) :
    {m : ℕ | d+(m:ℝ)*θ≤H}=Set.Iio (1+⌊(H-d)/θ⌋₊) := by
  ext m
  simp only [Set.mem_ofPred_eq,Set.mem_Iio]
  rw [show d+(m:ℝ)*θ≤H ↔ (m:ℝ)≤(H-d)/θ by
    rw [le_div_iff₀ hθ]
    constructor <;> intro h <;> linarith]
  rw [← Nat.le_floor_iff (div_nonneg (sub_nonneg.mpr hdH) hθ.le)]
  omega

end
end MindFormal.A595Carried
