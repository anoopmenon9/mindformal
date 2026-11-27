import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter Matrix
open scoped Topology BigOperators

def predecessor : Fin 3 → Fin 3 := ![2,0,1]
def successor : Fin 3 → Fin 3 := ![1,2,0]

theorem predecessor_injective : Function.Injective predecessor := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [predecessor] at h ⊢

theorem predecessor_ne (i : Fin 3) : predecessor i ≠ i := by
  fin_cases i <;> decide

theorem successor_predecessor (i : Fin 3) : successor (predecessor i)=i := by
  fin_cases i <;> decide

theorem predecessor_three (i : Fin 3) : predecessor (predecessor (predecessor i))=i := by
  fin_cases i <;> decide

/-- These are exactly the two support best-reply inequalities for
act-0 probability p: act 0 pays v_i against successor act 1, and act 1
pays one against successor act 0. -/
def mismatchNash (v p : Fin 3 → ℝ) : Prop :=
  ∀ i, p i ∈ Icc (0:ℝ) 1 ∧
    (0 < p i → p (successor i) ≤ v i*(1-p (successor i))) ∧
    (p i < 1 → v i*(1-p (successor i)) ≤ p (successor i))

/-- The interior equilibrium of the cyclic binary mismatch family. -/
def mismatchEquilibrium (v : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  v (predecessor i)/(1+v (predecessor i))

theorem predecessor_successor (i : Fin 3) : predecessor (successor i)=i := by
  fin_cases i <;> decide

theorem mismatch_interior (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i) (i : Fin 3) :
    mismatchEquilibrium v i ∈ Ioo (0:ℝ) 1 := by
  have hd : 0 < 1+v (predecessor i) := by linarith [hv (predecessor i)]
  exact ⟨div_pos (hv _) hd,(div_lt_one hd).mpr (by linarith)⟩

theorem mismatch_unique (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i) (p : Fin 3 → ℝ) :
    mismatchNash v p ↔ p=mismatchEquilibrium v := by
  constructor
  · intro hp
    have hzero (i : Fin 3) (hi : p i=0) : p (predecessor i)=1 := by
      have h := hp (predecessor i)
      apply le_antisymm h.1.2
      by_contra hn
      have hh := h.2.2 (lt_of_not_ge hn)
      rw [successor_predecessor,hi] at hh
      nlinarith [hv (predecessor i)]
    have hone (i : Fin 3) (hi : p i=1) : p (predecessor i)=0 := by
      have h := hp (predecessor i)
      apply le_antisymm _ h.1.1
      by_contra hn
      have hh := h.2.1 (lt_of_not_ge hn)
      rw [successor_predecessor,hi] at hh
      norm_num at hh
    have interior (i : Fin 3) : p i ∈ Ioo (0:ℝ) 1 := by
      have hz : p i ≠ 0 := by
        intro hi
        have hh := hzero _ (hone _ (hzero i hi))
        rw [predecessor_three,hi] at hh
        norm_num at hh
      have ho : p i ≠ 1 := by
        intro hi
        have hh := hone _ (hzero _ (hone i hi))
        rw [predecessor_three,hi] at hh
        norm_num at hh
      exact ⟨lt_of_le_of_ne (hp i).1.1 (Ne.symm hz),
        lt_of_le_of_ne (hp i).1.2 ho⟩
    funext i
    have h := hp (predecessor i)
    have h1 := h.2.1 (interior _).1
    have h2 := h.2.2 (interior _).2
    rw [successor_predecessor] at h1 h2
    unfold mismatchEquilibrium
    apply (eq_div_iff (by linarith [hv (predecessor i)] : 1+v (predecessor i) ≠ 0)).mpr
    nlinarith
  · rintro rfl i
    have hi := mismatch_interior v hv i
    have hd : 1+v i ≠ 0 := by linarith [hv i]
    have he : v i*(1-mismatchEquilibrium v (successor i))=
        mismatchEquilibrium v (successor i) := by
      simp only [mismatchEquilibrium,predecessor_successor]
      field_simp
      ring
    exact ⟨⟨hi.1.le,hi.2.le⟩,fun _ ↦ he.ge,fun _ ↦ he.le⟩

theorem mismatch_change (v : Fin 3 → ℝ) (i : Fin 3) {t : ℝ} (ht : t ≠ 1) :
    mismatchEquilibrium (Function.update v (predecessor i) (t/(1-t)))=
      Function.update (mismatchEquilibrium v) i t := by
  ext j
  by_cases hj : j=i
  · subst j
    simp only [mismatchEquilibrium,Function.update_self]
    have hd : 1-t ≠ 0 := fun h ↦ ht (by linarith)
    field_simp
    ring
  · have hp : predecessor j ≠ predecessor i := fun h ↦ hj (predecessor_injective h)
    simp [mismatchEquilibrium,hj,hp]

/-- An uncoupled field component sees its own payoff parameter and the
strategy profile. Universal equilibrium vanishing forces its own
diagonal derivative to be zero. Opponents' parameter changes supply the
nearby equilibria, so diagonal vanishing is a conclusion. -/
theorem uncoupled_diagonal (F : Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ)
    (vanishes : ∀ v : Fin 3 → ℝ, (∀ i, 0 < v i) →
      ∀ i, F i (v i) (mismatchEquilibrium v)=0)
    (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i) (i : Fin 3) :
    deriv (fun t ↦ F i (v i) (Function.update (mismatchEquilibrium v) i t))
      (mismatchEquilibrium v i)=0 := by
  have hi := mismatch_interior v hv i
  have he : (fun t ↦ F i (v i) (Function.update (mismatchEquilibrium v) i t))
      =ᶠ[𝓝 (mismatchEquilibrium v i)] (fun _ ↦ (0:ℝ)) := by
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with t ht
    let w := Function.update v (predecessor i) (t/(1-t))
    have hw (j : Fin 3) : 0 < w j := by
      by_cases hj : j=predecessor i
      · subst j
        simpa [w] using div_pos ht.1 (sub_pos.mpr ht.2)
      · simpa [w,hj] using hv j
    have hwi : w i=v i := Function.update_of_ne (Ne.symm (predecessor_ne i)) _ _
    have h := vanishes w hw i
    rw [hwi,mismatch_change v i (ne_of_lt ht.2)] at h
    exact h
  rw [he.deriv_eq]
  simp

theorem zero_trace_not_stable (J : Matrix (Fin 3) (Fin 3) ℂ) (hJ : J.trace=0) :
    ¬ ∀ z ∈ J.charpoly.roots, z.re < 0 := by
  intro h
  have hc := (IsAlgClosed.splits J.charpoly).natDegree_eq_card_roots
  have hn : J.charpoly.roots ≠ 0 := by
    intro hz
    rw [hz,Multiset.card_zero] at hc
    simp at hc
  have negative (s : Multiset ℂ) (hne : s ≠ 0)
      (hs : ∀ z ∈ s, z.re < 0) : (s.map Complex.re).sum < 0 := by
    induction s using Multiset.induction_on with
    | empty => exact (hne rfl).elim
    | @cons a s ih =>
      have ha := hs a (Multiset.mem_cons_self a s)
      have htail : ∀ z ∈ s, z.re < 0 := fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)
      by_cases hz : s=0
      · simpa [hz] using ha
      · have hh := ih hz htail
        simp only [Multiset.map_cons,Multiset.sum_cons]
        linarith
  have hsum := negative _ hn h
  have ht := congrArg Complex.re (Matrix.trace_eq_sum_roots_charpoly J)
  rw [hJ] at ht
  have hmap (s : Multiset ℂ) : (s.map Complex.re).sum=s.sum.re := by
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons a s ih => simp [ih]
  have he : (J.charpoly.roots.map Complex.re).sum=0 := by
    rw [hmap]
    exact ht.symm
  linarith

end
end MindFormal.A630EncounterLaws
