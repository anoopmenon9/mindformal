import MindFormal.Run.A641Practice.Values
import MindFormal.Run.A641Practice.Pool

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C]

/-- Only the specified carrier's complete value bank is replaced. -/
def replaceBank (s : MindState C n T Λ) (old : C) (v : Fin n → T → ℝ) : MindState C n T Λ := by
  classical
  exact fun c ↦ match c with
  | .inr (.inr (.inl (j,b,a))) => if j=old then v b a else s c
  | _ => s c

theorem replace_bank_inputs (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (old : C) (v : Fin n → T → ℝ) :
    assembledInputs d u q (replaceBank s old v) old =
      d.transform.ψ (valueRoute d s old+d.drive (u old) (q old) v) ∧
    ∀ j, j ≠ old → assembledInputs d u q (replaceBank s old v) j=assembledInputs d u q s j := by
  have hx : mindActivity (replaceBank s old v)=mindActivity s := rfl
  have hr : mindTrace (replaceBank s old v)=mindTrace s := rfl
  have hW : mindRelation (replaceBank s old v)=mindRelation s := rfl
  have hv : mindValue (replaceBank s old v) old=v := by
    ext b a
    simp only [mindValue,replaceBank,ite_true]
  constructor
  · simp only [assembledInputs,rawInput,hx,hr,hW,hv,valueRoute]
    congr 1
    ring
  · intro j hj
    have hvj : mindValue (replaceBank s old v) j=mindValue s j := by
      ext b a
      simp only [mindValue,replaceBank,ite_eq_right hj]
    simp only [assembledInputs,rawInput,hx,hr,hW,hvj]

/-- This is an actual complete-pool comparison: all non-old numerators
are matched and the old drive's value response adds the entire pool bill. -/
theorem bank_rival_target (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (old i : C) (v : Fin n → T → ℝ) (hne : i ≠ old)
    (hdrive : d.drive (u old) (q old) (mindValue s old) < d.drive (u old) (q old) v)
    (hraw : 0 < valueRoute d s old+d.drive (u old) (q old) (mindValue s old))
    (hbranch : d.activity.g < assembledInputs d u q s i/pool d.activity.σ (assembledInputs d u q s)) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q (replaceBank s old v)) i <
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i := by
  have hi := (replace_bank_inputs d u q s old v).2 i hne
  have ho := (replace_bank_inputs d u q s old v).1
  have hold : assembledInputs d u q s old =
      d.transform.ψ (valueRoute d s old+d.drive (u old) (q old) (mindValue s old)) := by
    simp only [assembledInputs,rawInput,valueRoute]
    congr 1
    ring
  have hraw' : 0 < valueRoute d s old+d.drive (u old) (q old) v := by linarith
  have hJ : assembledInputs d u q s old < assembledInputs d u q (replaceBank s old v) old := by
    rw [hold,ho]
    exact d.transform.increasing hraw hraw' (by linarith)
  have hdiff := only_coordinate_pool_difference d.activity.σ
    (assembledInputs d u q s) (assembledInputs d u q (replaceBank s old v)) old
    (replace_bank_inputs d u q s old v).2
  have hP := pool_pos _ (assembledInputs d u q s) d.activity.σ_pos (fun _ ↦ d.transform.nonneg _)
  have hP' := pool_pos _ (assembledInputs d u q (replaceBank s old v))
    d.activity.σ_pos (fun _ ↦ d.transform.nonneg _)
  have hJi : 0 < assembledInputs d u q s i := by
    have hh := (lt_div_iff₀ hP).mp hbranch
    nlinarith [mul_pos d.activity.g_pos hP]
  apply (strict_target_change hP' hP).mpr
  refine ⟨?_,hbranch⟩
  rw [hi]
  nlinarith [mul_pos hJi (sub_pos.mpr hJ)]

/-- AS4.9's gap is read in the full raw input; the unchanged relation and
residue route cancels only after the comparison is formed. -/
theorem full_responsive_gap (d : MindDriftData C n T Λ)
    (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ → (Fin n → T → ℝ) → ℝ)
    (a a' : ℝ) (u q : C → ℝ) (s : MindState C n T Λ) (i : C)
    (v : Fin n → T → ℝ) (hf0 : f (u i) (q i) 0=0) :
    ((valueRoute d s i+responsiveDrive B f a' (u i) (q i) v)-
      (valueRoute d s i+responsiveDrive B f a' (u i) (q i) 0))-
    ((valueRoute d s i+responsiveDrive B f a (u i) (q i) v)-
      (valueRoute d s i+responsiveDrive B f a (u i) (q i) 0))=(a'-a)*f (u i) (q i) v := by
  have he := responsive_gap_change B f a a' (u i) (q i) v hf0
  linarith only [he]

end
end MindFormal.A641Practice
