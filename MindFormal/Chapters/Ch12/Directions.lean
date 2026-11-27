import MindFormal.Chapters.Ch12.Contrasts
set_option linter.style.header false

namespace MindFormal.Judgment
noncomputable section
open scoped BigOperators

/-- J8's derivative on a differentiable positive comparison branch. These
are deterministic derivatives, not derivatives of noisy sample paths. -/
theorem share_derivative {Z P : ℝ → ℝ} {z p t : ℝ}
    (hZ : HasDerivAt Z z t) (hP : HasDerivAt P p t) (hp : P t ≠ 0) :
    HasDerivAt (fun s ↦ Z s / P s) ((P t * z - Z t * p) / (P t)^2) t := by
  convert hZ.div hP hp using 1
  ring

/-- J8's exact finite direction test retains simultaneous numerator and pool
changes. It is the local availability criterion under positive-branch holds. -/
theorem share_increase_iff {Z P dZ dP : ℝ} (hP : 0 < P) (hP' : 0 < P + dP) :
    Z / P < (Z + dZ) / (P + dP) ↔ Z * dP < P * dZ := by
  have he := SupportRead.share_change Z P dZ dP hP.ne' hP'.ne'
  rw [← sub_pos, he, div_pos_iff_of_pos_right (mul_pos hP hP'), sub_pos]

variable {N n : ℕ} {T Λ : Type*}

/-- J8: a simultaneous input/focus switch at a continuous state changes raw
input exactly by the change in drive, including the full vector value bank. -/
theorem raw_switch (d : MindDriftData (Fin N) n T Λ) (u q u' q' : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) :
    rawInput (fun j ↦ d.drive (u' j) (q' j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i -
    rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i =
    d.drive (u' i) (q' i) (mindValue s i) - d.drive (u i) (q i) (mindValue s i) := by
  unfold rawInput
  ring

/-- J11's two-pulse coefficient identity. The acquisition and weak-feedback
holds needed to apply these coefficients to a native run are not discharged
here; this theorem states only the printed reference algebra. -/
theorem two_pulse_difference (z : ℝ) :
    (1 - (1 + z) * Real.exp (-z)) -
        ((1 + z) * Real.exp (-z) - (1 + 2 * z) * Real.exp (-2 * z)) =
      (1 - Real.exp (-z)) * (1 - (1 + 2 * z) * Real.exp (-z)) := by
  have he : Real.exp (-2 * z) = Real.exp (-z) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

end
end MindFormal.Judgment
