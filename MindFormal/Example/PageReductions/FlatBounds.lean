import MindFormal.Example.PageReductions.FlatFamily
import MindFormal.Run.ScoreCorridor
set_option linter.style.header false

/-! Exact coefficient bounds for the original flat-gain corners. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set
variable {N : ℕ}

theorem prediction_bound (z : MindState (Fin N) 1 Unit Unit) {W X : ℝ}
    (hx : ∀ i, |mindActivity z i| ≤ X) (i : Fin N)
    (hW : ∀ j, |mindRelation z i j| ≤ W) :
    |∑ j, mindRelation z i j * mindActivity z j| ≤ N * W * X := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW i)
  calc
    _ ≤ ∑ j, |mindRelation z i j * mindActivity z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, W * X := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hW j) (hx j) (abs_nonneg _) hW0
    _ = _ := by simp; ring

/-- Unlike the all-on gain estimate, this uses exactly M=ell and D=u+a*q.
Both original relation losses are retained. -/
theorem relation_drift_bound (P : Parameters N)
    (z : MindState (Fin N) 1 Unit Unit) (u q : Fin N → ℝ) {U W X C : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hC : ∀ j, |(mind P).drift.presence (mindTrace z j)| ≤ C)
    (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ U) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (i j : Fin N) :
    |assembledDrift (canonicalPresenceData (mind P).drift) u q z (.inl (i, j))| ≤
      P.gain*((1-P.β)*C*(U+P.focus+N*W*X)+P.β*X*(C+W)) := by
  let d := canonicalPresenceData (mind P).drift
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW i j)
  have hX0 : 0 ≤ X := (hz.1 i).trans (hx i)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC j)
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hpred := prediction_bound z (fun k ↦ by
    rw [abs_of_nonneg (hz.1 k)]; exact hx k) i (hW i)
  have hd : |d.drive (u i) (q i) (mindValue z i)| ≤ U+P.focus := by
    change |u i + P.focus * q i| ≤ _
    rcases hq i with h | h
    · change q i = 0 at h
      rw [h, mul_zero, add_zero, abs_of_nonneg (hu i).1]
      linarith [(hu i).2, P.focus_pos]
    · change q i = 1 at h
      rw [h, mul_one, abs_of_nonneg (add_nonneg (hu i).1 P.focus_pos.le)]
      linarith [(hu i).2]
  have hfirst : |(1-d.β)*d.presence (mindTrace z j)*
      (d.drive (u i) (q i) (mindValue z i)-
        ∑ l, mindRelation z i l*mindActivity z l)| ≤
      (1-P.β)*C*(U+P.focus+N*W*X) := by
    change |(1-P.β)*(mind P).drift.presence (mindTrace z j)*(_-_)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg hb1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hC j) hb1)
      ((abs_sub _ _).trans (add_le_add hd hpred)) (abs_nonneg _) (mul_nonneg hb1 hC0)
  have hsecond : |d.β*mindActivity z i*
      (d.presence (mindTrace z j)-mindRelation z i j)| ≤ P.β*X*(C+W) := by
    change |P.β*mindActivity z i*((mind P).drift.presence (mindTrace z j)-_)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg (hz.1 i)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hx i) hb)
      ((abs_sub _ _).trans (add_le_add (hC j) (hW i j))) (abs_nonneg _) (mul_nonneg hb hX0)
  change |(_+_)*P.gain| ≤ _
  rw [abs_mul, abs_of_pos P.gain_pos]
  exact (mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) P.gain_pos.le).trans_eq (by ring)

/-- The old corners pay only residue and the actual binary focus increment. -/
theorem raw_perturbation (P : Parameters N) (z : MindState (Fin N) 1 Unit Unit)
    (u q : Fin N → ℝ) {W X : ℝ} (hz : PhysicalMindState z)
    (hx : ∀ i, mindActivity z i ≤ X) (hr : ∀ i, mindTrace z i () ≤ X)
    (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin N) :
    |corridorRaw (canonicalPresenceData (mind P).drift) u q z i - u i| ≤
      N*W*X + |P.residue| * X+P.focus := by
  have hp := prediction_bound z (fun k ↦ by
    rw [abs_of_nonneg (hz.1 k)]; exact hx k) i (hW i)
  have hf : |P.focus * q i| ≤ P.focus := by
    rcases hq i with h | h
    · change q i = 0 at h
      simp [h, P.focus_pos.le]
    · change q i = 1 at h
      simp [h, abs_of_pos P.focus_pos]
  have hr' : |P.residue * mindTrace z i ()| ≤ |P.residue| * X := by
    rw [abs_mul, abs_of_nonneg (hz.2 i ())]
    exact mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)
  change |(u i + P.focus * q i) + P.residue * mindTrace z i () +
    ∑ j, mindRelation z i j * mindActivity z j - u i| ≤ _
  rw [show (u i + P.focus * q i) + P.residue * mindTrace z i () +
      ∑ j, mindRelation z i j * mindActivity z j - u i =
      (P.focus * q i + P.residue * mindTrace z i ()) +
        ∑ j, mindRelation z i j * mindActivity z j by ring]
  exact ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hf hr')) hp)).trans_eq (by ring)

end
end MindFormal.PageReductions.Flat
