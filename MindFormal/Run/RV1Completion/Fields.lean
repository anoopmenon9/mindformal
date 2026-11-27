import MindFormal.Equations.AssembledDrift
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! RV1.10: native coefficient inversion of the instantaneous conditional field, with the
entire pool and the positive-target branch. No sample-path derivative. -/
namespace MindFormal.RV1Completion
noncomputable section
open scoped BigOperators
variable {C : Type*} [Fintype C]

def calibratedShare (ν g : ℝ) (x b : C → ℝ) (i : C) : ℝ := x i + b i / ν + g

structure FieldInverse (a : ActivityParameters) (x b I : C → ℝ) : Prop where
  share : ∀ i, calibratedShare a.ν a.g x b i = I i / pool a.σ I
  denominator : 0 < 1 - ∑ i, calibratedShare a.ν a.g x b i
  pool_eq : pool a.σ I = a.σ / (1 - ∑ i, calibratedShare a.ν a.g x b i)
  input_eq : ∀ i, I i = a.σ * calibratedShare a.ν a.g x b i /
    (1 - ∑ j, calibratedShare a.ν a.g x b j)

theorem invert_field (a : ActivityParameters) (x b I : C → ℝ)
    (hI : ∀ i, 0 ≤ I i) (hactive : ∀ i, 0 < normalizedTarget a.σ a.g I i)
    (hb : ∀ i, b i = a.ν * (normalizedTarget a.σ a.g I i - x i)) :
    FieldInverse a x b I := by
  have hP := pool_pos a.σ I a.σ_pos hI
  have ht (i) : calibratedShare a.ν a.g x b i = I i / pool a.σ I := by
    have ha : normalizedTarget a.σ a.g I i = I i / pool a.σ I - a.g := by
      unfold normalizedTarget at *
      exact max_eq_left ((lt_max_iff.mp (hactive i)).resolve_right (lt_irrefl 0)).le
    rw [calibratedShare,hb i,ha]
    field_simp [a.ν_pos.ne']
    ring
  have hd : 1 - ∑ i, calibratedShare a.ν a.g x b i = a.σ / pool a.σ I := by
    simp_rw [ht]
    rw [← Finset.sum_div]
    field_simp [hP.ne']
    simp [pool]
  have hdpos : 0 < 1 - ∑ i, calibratedShare a.ν a.g x b i := by
    rw [hd]
    exact div_pos a.σ_pos hP
  refine ⟨ht,hdpos,?_,?_⟩
  · rw [hd]
    field_simp [a.σ_pos.ne',hP.ne']
  · intro i
    rw [ht,hd]
    field_simp [a.σ_pos.ne',hP.ne']

/-- Apply the inverse to the actual full I coefficient at a supplied
native state. Drive includes the complete value bank and pulse; residue
and every incoming relation, including self-links, remain. -/
theorem native_field {n : ℕ} {T Λ : Type*} [Fintype Λ]
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ)
    (hReLU : ∀ z, d.transform.ψ z = max z 0)
    (_hinterior : ∀ i, 0 < mindActivity s i)
    (hactive : ∀ i, 0 < normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i) :
    let b := fun i ↦ assembledDrift d u q s (.inr (.inl i))
    FieldInverse d.activity (mindActivity s) b (assembledInputs d u q s) ∧
      ∀ i, d.activity.σ * calibratedShare d.activity.ν d.activity.g (mindActivity s) b i /
        (1 - ∑ j, calibratedShare d.activity.ν d.activity.g (mindActivity s) b j) -
          d.drive (u i) (q i) (mindValue s i) - d.residue (mindTrace s i) =
            ∑ j, mindRelation s i j * mindActivity s j := by
  dsimp only
  have hi := invert_field d.activity (mindActivity s)
    (fun i ↦ assembledDrift d u q s (.inr (.inl i))) (assembledInputs d u q s)
    (fun i ↦ d.transform.nonneg _) hactive (fun i ↦ rfl)
  refine ⟨hi,fun i ↦ ?_⟩
  rw [← hi.input_eq]
  have hP := pool_pos d.activity.σ (assembledInputs d u q s) d.activity.σ_pos
    (fun i ↦ d.transform.nonneg _)
  have hJ : 0 < assembledInputs d u q s i := by
    have h := hactive i
    unfold normalizedTarget at h
    have hfrac : 0 < assembledInputs d u q s i / pool d.activity.σ (assembledInputs d u q s) := by
      have := (lt_max_iff.mp h).resolve_right (lt_irrefl 0)
      linarith [d.activity.g_pos]
    exact (div_pos_iff.mp hfrac).resolve_right (by intro hn; linarith [hn.2]) |>.1
  have hr : 0 ≤ rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i := by
    have h := hJ
    rw [assembledInputs,hReLU] at h
    exact le_of_lt ((lt_max_iff.mp h).resolve_right (lt_irrefl 0))
  rw [assembledInputs,hReLU,max_eq_left hr]
  unfold rawInput
  ring

end
end MindFormal.RV1Completion
