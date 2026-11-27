import MindFormal.Tools.A617Judgment.EpisodeResolvent
set_option linter.style.header false

/-! Irreducibility makes every finite resolvent entry strictly positive,
even when the primitive conditional table has zero entries. -/
namespace MindFormal.A617Judgment.Episodes.Generator
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem resolvent_pos (G : Generator I) (hir : G.Irreducible) {z : ℝ}
    (hz : 0 < z) (i j : I) : 0 < G.resolvent z i j := by
  let : Nonempty I := ⟨i⟩
  let v := G.rateSolution z (Pi.single j 1)
  have hv : ∀ k, 0 ≤ v k := G.rateSolution_nonneg hz _
    (by intro k; simp only [Pi.single_apply]; split_ifs <;> norm_num)
  have hs (k : I) : z*v k-(G.Q *ᵥ v) k = (Pi.single j (1 : ℝ) : I → ℝ) k :=
    G.rateSolution_spec hz (Pi.single j 1) k
  have hsum (k : I) (hk : v k = 0) : ∀ l, 0 ≤ G.Q k l*v l := by
    intro l
    by_cases hkl : k=l
    · subst l; rw [hk,mul_zero]
    · exact mul_nonneg (G.off_nonneg k l hkl) (hv l)
  have hedge (k l : I) (hk : v k = 0) (hkl : 0 < G.Q k l) : v l = 0 := by
    have he := hs k
    have hP : 0 ≤ (Pi.single j (1 : ℝ) : I → ℝ) k := by
      simp only [Pi.single_apply]; split_ifs <;> norm_num
    rw [hk,mul_zero,zero_sub] at he
    have hle : (∑ l, G.Q k l*v l) ≤ 0 := by
      change (G.Q *ᵥ v) k ≤ 0
      linarith
    have hzero : (∑ l, G.Q k l*v l) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun l _ ↦ hsum k hk l)
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ ↦ hsum k hk l)).mp hzero l (mem_univ l)
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hkl)
  have hj : v j ≠ 0 := by
    intro hj
    have he := hs j
    simp only [hj,mul_zero,zero_sub,Pi.single_eq_same] at he
    have hh : 0 ≤ ∑ l : I, G.Q j l*v l := Finset.sum_nonneg fun l _ ↦ hsum j hj l
    change 0 ≤ (G.Q *ᵥ v) j at hh
    linarith
  have hi : v i ≠ 0 := by
    intro hi
    apply hj
    have hprop {l : I} (hp : Relation.ReflTransGen (fun k l ↦ 0 < G.Q k l) i l) : v l = 0 := by
      induction hp with
      | refl => exact hi
      | @tail k l hp hkl ih => exact hedge k l ih hkl
    exact hprop (hir i j)
  have he : G.resolvent z i j = z*v i := by
    simp [resolvent,v,rateSolution]
  rw [he]
  exact mul_pos hz (lt_of_le_of_ne (hv i) (Ne.symm hi))

end
end MindFormal.A617Judgment.Episodes.Generator
