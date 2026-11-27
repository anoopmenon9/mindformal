import MindFormal.Tools.AfriatEnvelope
import Mathlib.Topology.MetricSpace.Lipschitz

set_option linter.style.header false

namespace MindFormal.A695LearningValue.AntitoneInterpolation
noncomputable section
open Set
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq
variable {I B : Type*} [Fintype I] [Nonempty I] [Fintype B]

def deficit (x z : B → ℝ) : ℝ := ∑ b, max (x b-z b) 0

theorem deficit_nonnegative (x z : B → ℝ) : 0 ≤ deficit x z :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

theorem deficit_zero_iff (x z : B → ℝ) : deficit x z=0 ↔ x ≤ z := by
  rw [deficit,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_right _ _)]
  simp only [Finset.mem_univ,true_implies,max_eq_right_iff,sub_nonpos,Pi.le_def]

def coefficient (x : I → B → ℝ) (y : I → ℝ) : ℝ :=
  ∑ i, ∑ j, max ((y j-y i)/deficit (x i) (x j)) 0

omit [Nonempty I] in
theorem coefficient_nonnegative (x : I → B → ℝ) (y : I → ℝ) :
    0 ≤ coefficient x y :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

omit [Nonempty I] in
/-- Every finite coordinatewise antitone data set has a finite nonnegative
penalty coefficient. Incomparable points pay their positive coordinate deficit. -/
theorem coefficient_sufficient (x : I → B → ℝ) (y : I → ℝ)
    (h : ∀ i j, x i ≤ x j → y j ≤ y i) (i j : I) :
    y j ≤ y i+coefficient x y*deficit (x i) (x j) := by
  by_cases hz : deficit (x i) (x j)=0
  · rw [hz,mul_zero,add_zero]
    exact h i j ((deficit_zero_iff _ _).mp hz)
  · have hd : 0 < deficit (x i) (x j) :=
      lt_of_le_of_ne (deficit_nonnegative _ _) (Ne.symm hz)
    have hb : (y j-y i)/deficit (x i) (x j) ≤ coefficient x y := by
      unfold coefficient
      apply (le_max_left _ 0).trans
      exact (Finset.single_le_sum
        (fun k _ ↦ le_max_right ((y k-y i)/deficit (x i) (x k)) 0)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (fun k _ ↦ Finset.sum_nonneg fun j _ ↦
            le_max_right ((y j-y k)/deficit (x k) (x j)) 0)
          (Finset.mem_univ i))
    have hh := (div_le_iff₀ hd).mp hb
    linarith

def plane (x : I → B → ℝ) (y : I → ℝ) (L : ℝ) (i : I) (v : B → ℝ) : ℝ :=
  y i+L*deficit (x i) v

def read (x : I → B → ℝ) (y : I → ℝ) (L : ℝ) (v : B → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ plane x y L i v)

theorem read_le (x : I → B → ℝ) (y : I → ℝ) (L : ℝ) (i : I) (v : B → ℝ) :
    read x y L v ≤ plane x y L i v := Finset.inf'_le _ (Finset.mem_univ i)

theorem read_data (x : I → B → ℝ) (y : I → ℝ)
    (h : ∀ i j, x i ≤ x j → y j ≤ y i) (j : I) :
    read x y (coefficient x y) (x j)=y j := by
  apply le_antisymm
  · simpa [plane,deficit] using read_le x y (coefficient x y) j (x j)
  · exact Finset.le_inf' _ _ fun i _ ↦ coefficient_sufficient x y h i j

theorem read_antitone (x : I → B → ℝ) (y : I → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Antitone (read x y L) := by
  intro v w hvw
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i ↦ plane x y L i v)
  apply (read_le x y L i w).trans
  change plane x y L i w ≤ read x y L v
  rw [read,hi]
  unfold plane deficit
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hL
  exact Finset.sum_le_sum fun b _ ↦ max_le_max (sub_le_sub_left (hvw b) _) le_rfl

theorem deficit_distance (x v w : B → ℝ) :
    |deficit x v-deficit x w| ≤ (Fintype.card B : ℝ)*‖v-w‖ := by
  unfold deficit
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ b : B, ‖v-w‖ := by
      apply Finset.sum_le_sum
      intro b _
      have hh := (LipschitzWith.id.max_const (0:ℝ)).dist_le_mul (x b-v b) (x b-w b)
      have hp := norm_le_pi_norm (v-w) b
      simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hh
      have he : x b-v b-(x b-w b)=-(v b-w b) := by ring
      rw [he,abs_neg] at hh
      exact hh.trans hp
    _ = _ := by simp

omit [Fintype I] [Nonempty I] in
theorem plane_distance (x : I → B → ℝ) (y : I → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (i : I) (v w : B → ℝ) :
    |plane x y L i v-plane x y L i w| ≤ L*(Fintype.card B : ℝ)*‖v-w‖ := by
  have he : plane x y L i v-plane x y L i w=L*(deficit (x i) v-deficit (x i) w) := by
    dsimp [plane]
    ring
  rw [he,abs_mul,abs_of_nonneg hL]
  exact (mul_le_mul_of_nonneg_left (deficit_distance (x i) v w) hL).trans_eq (by ring)

theorem read_distance (x : I → B → ℝ) (y : I → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (v w : B → ℝ) : |read x y L v-read x y L w| ≤ L*(Fintype.card B : ℝ)*‖v-w‖ := by
  have hone (a b : B → ℝ) :
      read x y L a-read x y L b ≤ L*(Fintype.card B : ℝ)*‖a-b‖ := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i ↦ plane x y L i b)
    have hb : read x y L b=plane x y L i b := hi
    rw [hb]
    exact (sub_le_sub_right (read_le x y L i a) _).trans
      ((le_abs_self _).trans (plane_distance x y hL i a b))
  apply abs_le.mpr
  constructor
  · have hh := hone w v
    rw [norm_sub_rev] at hh
    linarith
  · exact hone v w

theorem read_lipschitz (x : I → B → ℝ) (y : I → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith ⟨L*(Fintype.card B : ℝ),mul_nonneg hL (Nat.cast_nonneg _)⟩
      (read x y L) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  change |read x y L v-read x y L w| ≤ L*(Fintype.card B : ℝ)*‖v-w‖
  exact read_distance x y hL v w

end
end MindFormal.A695LearningValue.AntitoneInterpolation
