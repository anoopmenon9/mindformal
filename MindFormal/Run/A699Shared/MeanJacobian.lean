import MindFormal.Run.A699Shared.ConditionalAverage
import MindFormal.Equations.ProjectedWriter
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

def linkForcing (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) : ℝ :=
  rowGain d u s * d.presence (mindTrace s j) *
    ((1 - d.β) * d.drive (u i) (q i) (mindValue s i) + d.β * mindActivity s i)

def linkLoss [DecidableEq C] (d : MindDriftData C n T Λ) (u : C → ℝ)
    (s : MindState C n T Λ) (i j m : C) : ℝ :=
  rowGain d u s * ((if j = m then d.β * mindActivity s i else 0) +
    (1 - d.β) * d.presence (mindTrace s j) * mindActivity s m)

/-- RC6.0, as an identity of the complete assembled Equation II. Every
gain and delivery reads the actual state, including all values and traces. -/
theorem link_affine_identity [DecidableEq C] (d : MindDriftData C n T Λ)
    (u q : C → ℝ) (s : MindState C n T Λ) (i j : C) :
    assembledDrift d u q s (.inl (i, j)) = linkForcing d u q s i j -
      ∑ m, linkLoss d u s i j m * mindRelation s i m := by
  simp only [linkLoss, mul_add, add_mul, Finset.sum_add_distrib]
  have hd : (∑ m, rowGain d u s * (if j = m then d.β * mindActivity s i else 0) *
      mindRelation s i m) = rowGain d u s * (d.β * mindActivity s i) *
        mindRelation s i j := by
    simp only [mul_ite, mul_zero, ite_mul, zero_mul]
    simp
  rw [hd]
  simp only [assembledDrift, Sum.elim_inl, linkForcing, rowGain]
  rw [show (∑ m, d.gain (fun a b ↦ |assembledResidual d u s a b|) *
        ((1 - d.β) * d.presence (mindTrace s j) * mindActivity s m) * mindRelation s i m) =
      d.gain (fun a b ↦ |assembledResidual d u s a b|) *
        ((1 - d.β) * d.presence (mindTrace s j)) *
          ∑ m, mindRelation s i m * mindActivity s m by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring]
  ring

omit [Fintype Λ] in
/-- Differentiating the full conditional coefficient moments includes
their dependence on learned coordinates. No derivative of the experience
distribution is dropped: it is already inside dbar and Lbar. -/
theorem mean_row_derivative {dbar : (C × C → ℝ) → ℝ}
    {Lbar : C → (C × C → ℝ) → ℝ} {z : C × C → ℝ}
    (hd : DifferentiableAt ℝ dbar z) (hL : ∀ m, DifferentiableAt ℝ (Lbar m) z)
    (i : C) (v : C × C → ℝ) :
    fderiv ℝ (fun w ↦ dbar w - ∑ m, Lbar m w * w (i, m)) z v =
      fderiv ℝ dbar z v - ∑ m, fderiv ℝ (Lbar m) z v * z (i, m) -
        ∑ m, Lbar m z * v (i, m) := by
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
    (hL m).hasFDerivAt.fun_mul (hasFDerivAt_apply (𝕜 := ℝ) (i, m) z)
  have hh := (hd.hasFDerivAt.fun_sub hsum).fderiv
  rw [hh]
  simp only [sub_apply, sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
  rw [show (∑ m, z (i, m) * fderiv ℝ (Lbar m) z v) =
      ∑ m, fderiv ℝ (Lbar m) z v * z (i, m) by
    apply Finset.sum_congr rfl
    intro m _
    ring]
  ring

omit [Fintype Λ] in
theorem mean_row_coordinate [DecidableEq C] {dbar : (C × C → ℝ) → ℝ}
    {Lbar : C → (C × C → ℝ) → ℝ} {z : C × C → ℝ}
    (hd : DifferentiableAt ℝ dbar z) (hL : ∀ m, DifferentiableAt ℝ (Lbar m) z)
    (i k l : C) :
    fderiv ℝ (fun w ↦ dbar w - ∑ m, Lbar m w * w (i, m)) z (Pi.single (k, l) 1) =
      fderiv ℝ dbar z (Pi.single (k, l) 1) -
        ∑ m, fderiv ℝ (Lbar m) z (Pi.single (k, l) 1) * z (i, m) -
          if k = i then Lbar l z else 0 := by
  rw [mean_row_derivative hd hL]
  congr 1
  by_cases h : k = i
  · subst k
    simp [Pi.single_apply, Prod.mk.injEq]
  · simp [Prod.mk.injEq, h]

end
end MindFormal.A699Shared
