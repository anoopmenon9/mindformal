import MindFormal.Equations.ComparisonLoad
import MindFormal.Run.ScoreCorridor
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

omit [Fintype T] in
/-- The full structural bracket gives exactly OC1.13's coefficient bound.
The signed learned row, complete pool of senders and gain all remain present. -/
theorem structural_writer_bound (d : MindDriftData (Fin N) n T Λ)
    (s : MindState (Fin N) n T Λ) (u q : Fin N → ℝ)
    {C e M W X : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hX : 0 ≤ X)
    (hβ : d.β ∈ Icc (0:ℝ) 1)
    (hp : ∀ j, |d.presence (mindTrace s j)| ≤ C)
    (hx : ∀ j, |mindActivity s j| ≤ X)
    (hw : ∀ i j, |mindRelation s i j| ≤ W)
    (hd : ∀ i, |d.drive (u i) (q i) (mindValue s i)| ≤ e)
    (hm : |d.gain (fun a b ↦ |assembledResidual d u s a b|)| ≤ M) (i j : Fin N) :
    |assembledDrift d u q s (.inl (i,j))| ≤
      M*((1-d.β)*C*(e+N*W*X)+d.β*X*(C+W)) := by
  have hsum : |∑ k, mindRelation s i k*mindActivity s k| ≤ N*W*X := by
    calc
      _ ≤ ∑ k, |mindRelation s i k*mindActivity s k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, W*X := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hw i k) (hx k) (abs_nonneg _) hW
      _ = _ := by simp; ring
  have hleft : |(1-d.β)*d.presence (mindTrace s j)*
      (d.drive (u i) (q i) (mindValue s i)-∑ k, mindRelation s i k*mindActivity s k)| ≤
      (1-d.β)*C*(e+N*W*X) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hβ.2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hp j) (sub_nonneg.mpr hβ.2))
      ((abs_sub _ _).trans (add_le_add (hd i) hsum)) (abs_nonneg _)
      (mul_nonneg (sub_nonneg.mpr hβ.2) hC)
  have hright : |d.β*mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j)| ≤
      d.β*X*(C+W) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hβ.1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hx i) hβ.1)
      ((abs_sub _ _).trans (add_le_add (hp j) (hw i j))) (abs_nonneg _) (mul_nonneg hβ.1 hX)
  change |(_+_)*_| ≤ _
  rw [abs_mul]
  have hs := (abs_add_le _ _).trans (add_le_add hleft hright)
  have hh := mul_le_mul hs hm (abs_nonneg _) ((abs_nonneg _).trans hs)
  simpa only [mul_comm M] using hh

omit [Fintype T] in
/-- Every value coordinate keeps its own rate and the complete vector
surprise response. This is the coefficient bound used before box closure. -/
theorem value_writer_bound (d : MindDriftData (Fin N) n T Λ)
    (s : MindState (Fin N) n T Λ) (u q : Fin N → ℝ)
    {C R : ℝ} (hC : 0 ≤ C) (i : Fin N) (b : Fin n) (τ : T)
    (hp : |d.presence (mindTrace s i)| ≤ C)
    (hr : |d.response (assembledResidual d u s τ) b| ≤ R) :
    |assembledDrift d u q s (.inr (.inr (.inl (i,b,τ))))| ≤ C*|d.η b| *R := by
  change |d.presence _*d.η _*d.response _ _| ≤ _
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hp (abs_nonneg _)) hr (abs_nonneg _)
    (mul_nonneg hC (abs_nonneg _))

/-- The source's support-error calculation pays all changing bank entries
and all receiver supports, before normalization by the complete pool. -/
theorem relation_input_error (W W₀ : Fin N → ℝ) (x x₀ : Fin N → ℝ)
    (eW ex : Fin N → ℝ) {X : ℝ}
    (hW : ∀ j, |W j-W₀ j| ≤ eW j) (hx : ∀ j, |x j| ≤ X)
    (hdx : ∀ j, |x j-x₀ j| ≤ ex j) :
    |(∑ j, W j*x j)-(∑ j, W₀ j*x₀ j)| ≤ ∑ j, (eW j*X+|W₀ j| *ex j) := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have he : W j*x j-W₀ j*x₀ j=(W j-W₀ j)*x j+W₀ j*(x j-x₀ j) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (hW j) (hx j) (abs_nonneg _)
    ((abs_nonneg _).trans (hW j))) (mul_le_mul_of_nonneg_left (hdx j) (abs_nonneg _))

end
end MindFormal.LeadConfidence
