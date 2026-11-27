import MindFormal.Chapters.Ch06.ClauseProofs
import MindFormal.Run.ResponsivePerturbation.Reference
set_option linter.style.header false
set_option linter.style.whitespace false

/-! SR8 on the existing native coupled solver.  In particular, a continuation
does not retain the input of some other run after its own selected actions. -/
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The finite-horizon subthreshold convolution has a strictly positive gap
even when the complete target ceiling equals the awareness bar. -/
theorem ceiling_gap {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) (α : ℝ)
    (start : R.path.IccExtend H.property 0 (.inr (.inl i)) < α)
    (ceiling : ∀ t ∈ Icc (0 : ℝ) H, R.target i t ≤ α) :
    ∀ t ∈ Icc (0 : ℝ) H,
      R.path.IccExtend H.property t (.inr (.inl i)) ≤
        α - (α-R.path.IccExtend H.property 0 (.inr (.inl i))) *
          Real.exp (-d.activity.ν*H) := by
  intro t ht
  have hb := (learningReference_activity_bounds R i (t0 := 0) (by rfl) ht.1 ht.2).2
    (fun s hs ↦ ceiling s ⟨hs.1.le,hs.2.trans ht.2⟩)
  have he : Real.exp (-d.activity.ν*H) ≤ Real.exp (-d.activity.ν*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr d.activity.ν_pos.le))
  dsimp [referenceActivity] at hb
  simp only [sub_zero] at hb
  change R.path.IccExtend H.property t (.inr (.inl i)) ≤
    α+(R.path.IccExtend H.property 0 (.inr (.inl i))-α)*Real.exp (-d.activity.ν*t) at hb
  nlinarith [mul_le_mul_of_nonneg_left he (sub_pos.mpr start).le]

/-- SR8: the supremum ranges over native zero-driver continuations.  Its
reach test uses the complete aggregate, and every comparison input is the
world's return to that continuation's own selected action history. -/
theorem native_ceiling {Γ : Type*} (G : Γ → PhysicalGlobalData N n T Λ)
    (zero : ∀ γ, (G γ).driver = 0) (H : Γ → ℝ≥0) (i : Fin N)
    (α : ℝ) (hα : 0 < α) :
    let R := fun γ ↦ ResponsivePerturbation.reference (G γ) (zero γ) (H γ)
    let C := sSup {v : ℝ | ∃ γ, ∃ t ∈ Icc (0 : ℝ) (H γ), v = (R γ).target i t}
    (C ≤ α ↔ ∀ γ, ∀ t ∈ Icc (0 : ℝ) (H γ), (R γ).target i t ≤ α) ∧
    ((∃ γ, ∃ t ∈ Icc (0 : ℝ) (H γ), α < (R γ).target i t) ↔ α < C) ∧
    (∀ γ t, t ∈ Icc (0 : ℝ) (H γ) →
      (α < (R γ).target i t ↔
        ((G γ).data.activity.g+α)*(R γ).rest i t <
          (1-((G γ).data.activity.g+α))*(R γ).useful i t)) ∧
    (∀ γ t, t ∈ Icc (0 : ℝ) (H γ) →
      (R γ).input t = ((G γ).toFinite (H γ)).world.input
        (((G γ).toFinite (H γ)).coupledHistory false).val t) ∧
    (C ≤ α → ∀ γ,
      (R γ).path.IccExtend (H γ).property 0 (.inr (.inl i)) < α →
      ∀ t ∈ Icc (0 : ℝ) (H γ),
        (R γ).path.IccExtend (H γ).property t (.inr (.inl i)) ≤
          α - (α-(R γ).path.IccExtend (H γ).property 0 (.inr (.inl i))) *
            Real.exp (-(G γ).data.activity.ν*(H γ))) := by
  classical
  intro R C
  let S := {v : ℝ | ∃ γ, ∃ t ∈ Icc (0 : ℝ) (H γ), v = (R γ).target i t}
  have bound : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro v ⟨γ,t,ht,rfl⟩
    have h := (assembledTarget_bounds (G γ).data ((R γ).input t) ((R γ).mode t)
      ((R γ).path.IccExtend (H γ).property t) i).2.le
    exact h.trans (by linarith [(G γ).data.activity.g_pos])
  have test : C ≤ α ↔ ∀ γ, ∀ t ∈ Icc (0 : ℝ) (H γ), (R γ).target i t ≤ α := by
    constructor
    · intro h γ t ht
      exact (le_csSup bound (show (R γ).target i t ∈ S from ⟨γ,t,ht,rfl⟩)).trans h
    · intro h
      apply Real.sSup_le _ hα.le
      rintro v ⟨γ,t,ht,rfl⟩
      exact h γ t ht
  refine ⟨test,?_,?_,?_,?_⟩
  · constructor
    · rintro ⟨γ,t,ht,h⟩
      exact h.trans_le (le_csSup bound (show (R γ).target i t ∈ S from ⟨γ,t,ht,rfl⟩))
    · intro h
      by_contra hn
      push Not at hn
      exact (not_le_of_gt h) (test.mpr hn)
  · intro γ t _
    rw [(R γ).target_share]
    exact (signed_reserve_target ((R γ).useful_nonneg i t) ((R γ).rest_pos i t) hα).trans
      (by exact sub_pos)
  · intro γ t _
    rfl
  · intro h γ hs
    exact ceiling_gap (R γ) i α hs (test.mp h γ)

/-- Foreclosure includes the equality case at the ceiling: at every finite
deadline a strictly subthreshold entering activity retains a positive gap.
The input and pulse are those of the comparison's own two native records. -/
theorem native_foreclosure {Γ : Type*} (G : Γ → PhysicalGlobalData N n T Λ)
    (zero : ∀ γ, (G γ).driver = 0) (H : Γ → ℝ≥0) (i : Fin N)
    (α : ℝ) (hα : 0 < α) :
    let R := fun γ ↦ ResponsivePerturbation.reference (G γ) (zero γ) (H γ)
    (type_of% (native_ceiling G zero H i α hα)) ∧
    (∀ γ, (∀ t ∈ Icc (0:ℝ) (H γ), (R γ).target i t ≤ α) →
      (R γ).path.IccExtend (H γ).property 0 (.inr (.inl i)) < α →
      (∀ t ∈ Icc (0:ℝ) (H γ),
        (G γ).state t (.inr (.inl i)) < α) ∧
      (∀ t ∈ Icc (0:ℝ) (H γ),
        (R γ).input t=(G γ).input t ∧ (R γ).mode t=(G γ).pulse t)) := by
  intro R
  refine ⟨native_ceiling G zero H i α hα,?_⟩
  intro γ ceiling start
  refine ⟨?_,fun t ht ↦ ResponsivePerturbation.reference_input_mode
    (G γ) (zero γ) (H γ) t ht⟩
  intro t ht
  have bound := ceiling_gap (R γ) i α start ceiling t ht
  have gap : 0 < (α-(R γ).path.IccExtend (H γ).property 0 (.inr (.inl i))) *
      Real.exp (-(G γ).data.activity.ν*(H γ)) :=
    mul_pos (sub_pos.mpr start) (Real.exp_pos _)
  rw [ResponsivePerturbation.reference_state (G γ) (zero γ) (H γ) t ht] at bound
  linarith

end
end MindFormal.ResponsiveConsequences
