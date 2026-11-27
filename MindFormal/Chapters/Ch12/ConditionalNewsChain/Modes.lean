import MindFormal.Chapters.Ch12.ConditionalNewsChain.HeldPool
set_option linter.style.header false

/-! Each mode is solved from the full held equation only after proving
the invariant total and hence the complete fixed pool. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open Set
open scoped BigOperators
open Judgment.Chain

theorem coefficient_constant {m : ℕ} (hm : 0 < m) (j : Fin m)
    (hj : j.val ≠ 0) (c : ℝ) : coefficient j (fun _ ↦ c) = 0 := by
  change (∑ i, phi j i * c) = 0
  rw [← Finset.sum_mul, phi_sum_zero hm j hj, zero_mul]

namespace HeldPhase
variable {m : ℕ} {P : HeldParameters m} {H : ℝ}
  {input : Fin m → ℝ} {x : ℝ → Fin m → ℝ} (F : HeldPhase P H input x)
include F

theorem mode_equation (j : Fin m) (hj : j.val ≠ 0)
    (t : ℝ) (ht : t ∈ Icc 0 H) :
    HasDerivAt (fun s ↦ coefficient j (x s))
      (-decayRate P.ν P.χ j * coefficient j (x t) +
        P.ν / P.poolStar * coefficient j input) t := by
  have hd : HasDerivAt (fun s ↦ ∑ i, phi j i * x s i)
      (∑ i, phi j i * (P.ν * (((input i + P.w * reflecting m (x t) i) /
        P.poolStar - P.g) - x t i))) t := by
    simpa only [Finset.sum_apply] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ by
        have hh := (F.equation t ht i).const_mul (phi j i)
        rw [max_eq_left (F.positive_branch t ht i), F.fixed_complete_pool t ht] at hh
        exact hh)
  have halg : (∑ i, phi j i * (P.ν * (((input i + P.w * reflecting m (x t) i) /
      P.poolStar - P.g) - x t i))) =
        -decayRate P.ν P.χ j * coefficient j (x t) +
          P.ν / P.poolStar * coefficient j input := by
    calc
      _ = P.ν / P.poolStar * coefficient j input +
          P.ν * P.w / P.poolStar * coefficient j (reflecting m (x t)) -
          P.ν * P.g * (∑ i, phi j i) - P.ν * coefficient j (x t) := by
        simp only [coefficient, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [coefficient_eigen P.dimension_pos, phi_sum_zero P.dimension_pos j hj]
        dsimp [decayRate, HeldParameters.χ]
        ring
  rw [halg] at hd
  convert! hd using 1

theorem zero_mode_excess (j : Fin m) (hj : j.val = 0)
    (t : ℝ) (ht : t ∈ Icc 0 H) :
    coefficient j (fun i ↦ x t i - P.S / (m : ℝ)) = 0 := by
  have hj0 : j = ⟨0, P.dimension_pos⟩ := Fin.ext hj
  subst j
  change (∑ i, phi ⟨0, P.dimension_pos⟩ i * (x t i - P.S / (m : ℝ))) = 0
  simp_rw [phi_zero P.dimension_pos]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, F.total_invariant t ht]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast P.dimension_pos.ne'
  field_simp
  ring

theorem nonconstant_expansion (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin m) :
    x t i - P.S / (m : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val ≠ 0),
        coefficient j (x t) * phi j i := by
  classical
  have hr := reconstruct P.dimension_pos (fun i ↦ x t i - P.S / (m : ℝ)) i
  rw [← hr]
  symm
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val ≠ 0),
        coefficient j (fun i ↦ x t i - P.S / (m : ℝ)) * phi j i := by
      apply Finset.sum_congr rfl
      intro j hj
      have hn := (Finset.mem_filter.mp hj).2
      have hc := coefficient_constant P.dimension_pos j hn (P.S / (m : ℝ))
      have he : (fun i ↦ x t i - P.S / (m : ℝ)) = x t - (fun _ ↦ P.S / (m : ℝ)) := rfl
      rw [he, map_sub, hc, sub_zero]
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have hz : j.val = 0 := by simpa only [Finset.mem_filter, Finset.mem_univ,
        true_and, not_not] using hj
      rw [F.zero_mode_excess j hz t ht, zero_mul]

end HeldPhase

def exposureInput {m : ℕ} (P : HeldParameters m) (U : ℝ) (a : Fin m) : Fin m → ℝ :=
  fun i ↦ P.c + U * centredPulse a i

theorem exposure_coefficient {m : ℕ} (P : HeldParameters m) (U : ℝ) (a j : Fin m)
    (hj : j.val ≠ 0) : coefficient j (exposureInput P U a) = U * phi j a := by
  have he : exposureInput P U a = (fun _ ↦ P.c) + U • centredPulse a := rfl
  rw [he, map_add, map_smul, coefficient_constant P.dimension_pos j hj,
    pulse_coefficient P.dimension_pos a j hj, zero_add]
  rfl

theorem evaluated_response {m : ℕ} (P : HeldParameters m) (U L d : ℝ) (a : Fin m)
    (x y : ℝ → Fin m → ℝ)
    (exposure : HeldPhase P L (exposureInput P U a) x)
    (delay : HeldPhase P d (fun _ ↦ P.c) y)
    (hstart : ∀ i, x 0 i = P.S / (m : ℝ))
    (handoff : y 0 = x L) (i : Fin m) :
    y d i - P.S / (m : ℝ) = P.ν * U / P.poolStar *
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val ≠ 0),
        phi j i * phi j a *
          ((1 - Real.exp (-decayRate P.ν P.χ j * L)) / decayRate P.ν P.χ j) *
            Real.exp (-decayRate P.ν P.χ j * d) := by
  have hχ : 0 ≤ P.χ := div_nonneg P.link_pos.le P.poolStar_pos.le
  have hχ1 : P.χ < 1 := P.stable
  have hmodes (j : Fin m) (hj : j.val ≠ 0) :
      coefficient j (y d) = P.ν * U / P.poolStar * phi j a *
        ((1 - Real.exp (-decayRate P.ν P.χ j * L)) / decayRate P.ν P.χ j) *
          Real.exp (-decayRate P.ν P.χ j * d) := by
    have hΩ := (decayRate_pos P.rate_pos hχ hχ1 j).ne'
    have he := solve_decay hΩ exposure.duration (exposure.mode_equation j hj)
    have hd := solve_decay hΩ delay.duration (delay.mode_equation j hj)
    have hz : coefficient j (x 0) = 0 := by
      have hh : x 0 = fun _ ↦ P.S / (m : ℝ) := funext hstart
      rw [hh, coefficient_constant P.dimension_pos j hj]
    rw [hz, exposure_coefficient P U a j hj, zero_mul, zero_add] at he
    rw [handoff, he, coefficient_constant P.dimension_pos j hj] at hd
    rw [hd]
    ring
  rw [delay.nonconstant_expansion d ⟨delay.duration, le_rfl⟩ i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hmodes j (Finset.mem_filter.mp hj).2]
  ring

end
end MindFormal.ConditionalNewsChain
