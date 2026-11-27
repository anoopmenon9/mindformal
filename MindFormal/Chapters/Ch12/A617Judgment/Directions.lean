import MindFormal.Chapters.Ch12.LikelihoodCalculus
import MindFormal.Chapters.Ch12.Directions
import MindFormal.Chapters.Ch12.Writers
import MindFormal.Example.A617Judgment.References
import Mathlib.Analysis.Calculus.Deriv.Abs
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment
noncomputable section
open Set LikelihoodCalculus
open scoped BigOperators

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- All four source directions are statements of the full coefficients.
Every physical state, returned input, focus switch and value element is kept.
A differentiable reference is used only for a derivative, never a derivative
of a noisy path or an assumed sign of a future judgment. -/
structure DirectionalConclusions (I : EquationInstance N n T Λ J) : Prop where
  gain : ∀ (M2 : (T → Fin n → ℝ) → ℝ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ),
    (∀ i j, assembledDrift (I.withRates M2 I.η).drift u q s (.inl (i,j)) -
      assembledDrift I.drift u q s (.inl (i,j)) =
      (M2 (fun a b ↦ |assembledResidual I.drift u s a b|) - currentGain I.drift u s) *
        structuralBracket I.drift u q s i j) ∧
    (∀ k : Fin N ⊕ ((Fin N × Fin n × T) ⊕ (Fin N × Λ)),
      assembledDrift (I.withRates M2 I.η).drift u q s (.inr k) =
        assembledDrift I.drift u q s (.inr k))
  magnitude : ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v w,
    (∀ b a, |v b a| ≤ |w b a|) → I.drive u q v ≤ I.drive u q w
  magnitude_velocity : ∀ (s : ℝ → MindState (Fin N) n T Λ)
    (u q : Fin N → ℝ) (t : ℝ),
    (∀ c, HasDerivAt (fun r ↦ s r c) (assembledDrift I.drift u q (s t) c) t) →
    ∀ i b a, mindValue (s t) i b a ≠ 0 →
      HasDerivAt (fun r ↦ |mindValue (s r) i b a|)
        ((SignType.sign (mindValue (s t) i b a) : ℝ) *
          (I.presence (mindTrace (s t) i) * I.η b *
            I.response (assembledResidual I.drift u (s t) a) b)) t
  focus : ∀ (s : MindState (Fin N) n T Λ) (u : Fin N → ℝ), 0 ≤ u → ∀ i,
    referenceRaw I.drift u (Function.update 0 i 0) s i <
      referenceRaw I.drift u (Function.update 0 i 1) s i
  switching : ∀ (s : MindState (Fin N) n T Λ)
    (ub ua qb qa : Fin N → ℝ),
    (∀ i, referenceRaw I.drift ua qa s i - referenceRaw I.drift ub qb s i =
      I.drive (ua i) (qa i) (mindValue s i) - I.drive (ub i) (qb i) (mindValue s i)) ∧
    (∀ i, assembledInputs I.drift ua qa s i = I.transform.ψ
      (referenceRaw I.drift ub qb s i + I.drive (ua i) (qa i) (mindValue s i) -
        I.drive (ub i) (qb i) (mindValue s i))) ∧
    pool I.activity.σ (assembledInputs I.drift ua qa s) -
      pool I.activity.σ (assembledInputs I.drift ub qb s) =
      ∑ i, (I.transform.ψ (referenceRaw I.drift ua qa s i) -
        I.transform.ψ (referenceRaw I.drift ub qb s i))
  pool_sign : ∀ (s : MindState (Fin N) n T Λ) (ub ua qb qa : Fin N → ℝ) i,
    (0 < assembledInputs I.drift ua qa s i / pool I.activity.σ
      (assembledInputs I.drift ua qa s) - assembledInputs I.drift ub qb s i /
      pool I.activity.σ (assembledInputs I.drift ub qb s) ↔
      0 < pool I.activity.σ (assembledInputs I.drift ub qb s) *
        (assembledInputs I.drift ua qa s i - assembledInputs I.drift ub qb s i) -
        assembledInputs I.drift ub qb s i *
          (pool I.activity.σ (assembledInputs I.drift ua qa s) -
            pool I.activity.σ (assembledInputs I.drift ub qb s))) ∧
    (assembledInputs I.drift ua qa s i / pool I.activity.σ
      (assembledInputs I.drift ua qa s) - assembledInputs I.drift ub qb s i /
      pool I.activity.σ (assembledInputs I.drift ub qb s) < 0 ↔
      pool I.activity.σ (assembledInputs I.drift ub qb s) *
        (assembledInputs I.drift ua qa s i - assembledInputs I.drift ub qb s i) -
        assembledInputs I.drift ub qb s i *
          (pool I.activity.σ (assembledInputs I.drift ua qa s) -
            pool I.activity.σ (assembledInputs I.drift ub qb s)) < 0) ∧
    (assembledInputs I.drift ua qa s i / pool I.activity.σ
      (assembledInputs I.drift ua qa s) - assembledInputs I.drift ub qb s i /
      pool I.activity.σ (assembledInputs I.drift ub qb s) = 0 ↔
      pool I.activity.σ (assembledInputs I.drift ub qb s) *
        (assembledInputs I.drift ua qa s i - assembledInputs I.drift ub qb s i) -
        assembledInputs I.drift ub qb s i *
          (pool I.activity.σ (assembledInputs I.drift ua qa s) -
            pool I.activity.σ (assembledInputs I.drift ub qb s)) = 0)
  clipping : ∀ (z p dz dp : ℝ), 0 < p → 0 < p+dp → ∀ g,
    max (z/p-g) 0 < max ((z+dz)/(p+dp)-g) 0 ↔
      g < (z+dz)/(p+dp) ∧ z*dp < p*dz

/-- Derive every local direction from the original admitted primitives. -/
theorem directional_conclusions (I : EquationInstance N n T Λ J)
    (A : InstanceAdmission I) : DirectionalConclusions I := by
  refine ⟨gain_write_change I, A.drive_magnitude_monotone, ?_, ?_,
    event_recompute I.drift, ?_, ?_⟩
  · intro s u q t hs i b a hv
    have hd := hs (.inr (.inr (.inl (i,b,a))))
    change HasDerivAt (fun r ↦ mindValue (s r) i b a)
      (I.presence (mindTrace (s t) i) * I.η b *
        I.response (assembledResidual I.drift u (s t) a) b) t at hd
    exact (hasDerivAt_abs hv).comp t hd
  · intro s u hu i
    have h := A.drive_attended (u i) (hu i) (mindValue s i)
    simpa [referenceRaw, rawInput, EquationInstance.drift] using add_lt_add_right
      (add_lt_add_right h (I.residue (mindTrace s i)))
        (∑ j, mindRelation s i j * mindActivity s j)
  · intro s ub ua qb qa i
    exact share_change_sign
      (pool_pos _ _ I.activity.σ_pos (fun _ ↦ I.transform.nonneg _))
      (pool_pos _ _ I.activity.σ_pos (fun _ ↦ I.transform.nonneg _))
  · intro z p dz dp hp hp' g
    constructor
    · intro h
      have hg : g < (z+dz)/(p+dp) := by
        have hz := le_max_right (z/p-g) (0 : ℝ)
        by_contra hn
        rw [max_eq_right (by linarith : (z+dz)/(p+dp)-g ≤ 0)] at h
        linarith
      exact ⟨hg, (Judgment.share_increase_iff hp hp').mp
        ((clip_lt_clip_iff hg).mp h)⟩
    · rintro ⟨hg, h⟩
      exact (clip_lt_clip_iff hg).mpr ((Judgment.share_increase_iff hp hp').mpr h)

/-- 15.9.28; L620. P: arbitrary admitted original finite-source equation data.
C: gain scales the signed complete II bracket and leaves current activity,
value and D4 velocities unchanged; magnitude changes have their signed III
velocity, focus has the conditional own-drive increase, and all actual focus
releases/returned inputs recompute every support and the entire pool with
exact positive/negative/zero and clipped direction tests. The two admitted
physical counterstates have complete writes1/2000 and-3/2000, so a positive
gain increase amplifies either sign. These are local coefficient and
noise-free-reference directions; no unsigned verbal manipulation determines
the direction of a later native probability or first report. -/
@[clause "15.9" 28]
theorem result_15_9_28_L620 (I : EquationInstance N n T Λ J)
    (A : InstanceAdmission I) :
    DirectionalConclusions I ∧ InstanceAdmission References.mind ∧
    assembledDrift References.mind.drift 0 0
      (References.state 1 0 (by norm_num)).val (.inl (0,0)) = 1/2000 ∧
    assembledDrift References.mind.drift 0 0
      (References.state 1 2 (by norm_num)).val (.inl (0,0)) = -3/2000 :=
  ⟨directional_conclusions I A, References.admitted, References.writer_countercases⟩

end
end MindFormal.A617Judgment
