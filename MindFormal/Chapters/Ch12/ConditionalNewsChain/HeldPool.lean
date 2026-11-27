import MindFormal.Chapters.Ch12.ConditionalNewsChain.ChainAlgebra
set_option linter.style.header false

/-! AN4's invariant total is derived from the complete normalized equation.
It is not a supplied fixed-pool balance along the unknown comparison path. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open Set
open scoped BigOperators

structure HeldParameters (m : ℕ) where
  ν : ℝ
  B : ℝ
  c : ℝ
  w : ℝ
  g : ℝ
  S : ℝ
  length : 2 ≤ m
  rate_pos : 0 < ν
  background_pos : 0 < B
  drive_pos : 0 < c
  link_pos : 0 < w
  cutoff_nonneg : 0 ≤ g
  total_pos : 0 < S
  matched : S = ((m : ℝ) * c + w * S) / (B + (m : ℝ) * c + w * S) - (m : ℝ) * g
  stable : w / (B + (m : ℝ) * c + w * S) < 1

namespace HeldParameters
variable {m : ℕ} (P : HeldParameters m)

def poolStar : ℝ := P.B + (m : ℝ) * P.c + P.w * P.S
def χ : ℝ := P.w / P.poolStar
def completePool (input x : Fin m → ℝ) : ℝ :=
  P.B + ∑ i, (input i + P.w * reflecting m x i)

include P
theorem dimension_pos : 0 < m := by have := P.length; omega
theorem poolStar_pos : 0 < P.poolStar := by
  unfold poolStar
  have := P.background_pos
  have := P.drive_pos
  have := P.link_pos
  have := P.total_pos
  positivity

theorem completePool_sum (input x : Fin m → ℝ)
    (hi : ∑ i, input i = (m : ℝ) * P.c) :
    P.completePool input x = P.B + (m : ℝ) * P.c + P.w * ∑ i, x i := by
  simp only [completePool, Finset.sum_add_distrib, ← Finset.mul_sum,
    reflecting_sum P.dimension_pos, hi]
  ring

theorem completePool_pos (input x : Fin m → ℝ)
    (hi : ∑ i, input i = (m : ℝ) * P.c) (hx : ∀ i, 0 ≤ x i) :
    0 < P.completePool input x := by
  rw [P.completePool_sum input x hi]
  have := P.background_pos
  have := P.drive_pos
  have := P.link_pos
  have hs : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ ↦ hx i
  positivity

end HeldParameters

structure HeldPhase {m : ℕ} (P : HeldParameters m) (H : ℝ)
    (input : Fin m → ℝ) (x : ℝ → Fin m → ℝ) : Prop where
  duration : 0 ≤ H
  matched_input : ∑ i, input i = (m : ℝ) * P.c
  initial_total : ∑ i, x 0 i = P.S
  activity_nonneg : ∀ t ∈ Icc 0 H, ∀ i, 0 ≤ x t i
  positive_branch : ∀ t ∈ Icc 0 H, ∀ i,
    0 ≤ (input i + P.w * reflecting m (x t) i) / P.completePool input (x t) - P.g
  equation : ∀ t ∈ Icc 0 H, ∀ i, HasDerivAt (fun s ↦ x s i)
    (P.ν * (max ((input i + P.w * reflecting m (x t) i) /
      P.completePool input (x t) - P.g) 0 - x t i)) t

namespace HeldPhase
variable {m : ℕ} {P : HeldParameters m} {H : ℝ}
  {input : Fin m → ℝ} {x : ℝ → Fin m → ℝ} (F : HeldPhase P H input x)

include F
theorem sum_equation (t : ℝ) (ht : t ∈ Icc 0 H) :
    HasDerivAt (fun s ↦ ∑ i, x s i)
      (P.ν * (((m : ℝ) * P.c + P.w * ∑ i, x t i) /
        P.completePool input (x t) - (m : ℝ) * P.g - ∑ i, x t i)) t := by
  have hd : HasDerivAt (fun s ↦ ∑ i, x s i)
      (∑ i, P.ν * (((input i + P.w * reflecting m (x t) i) /
        P.completePool input (x t) - P.g) - x t i)) t := by
    simpa only [Finset.sum_apply] using
      (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ by
        simpa only [max_eq_left (F.positive_branch t ht i)] using F.equation t ht i))
  convert! hd using 1
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, reflecting_sum P.dimension_pos,
    F.matched_input]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact scalar displacement equation before asserting invariance. The
coefficient is positive because the full background stays in the pool. -/
theorem sum_displacement (t : ℝ) (ht : t ∈ Icc 0 H) :
    let y := ∑ i, x t i
    let actual := P.completePool input (x t)
    let a := 1 - P.w * P.B / (actual * P.poolStar)
    0 < a ∧
      P.ν * (((m : ℝ) * P.c + P.w * y) / actual - (m : ℝ) * P.g - y) =
        -P.ν * a * (y - P.S) := by
  let y := ∑ i, x t i
  let actual := P.completePool input (x t)
  have hact : actual = P.B + (m : ℝ) * P.c + P.w * y :=
    P.completePool_sum input (x t) F.matched_input
  have ha : 0 < actual := P.completePool_pos input (x t) F.matched_input
    (F.activity_nonneg t ht)
  have hs := P.poolStar_pos
  have hB : P.B ≤ actual := by
    rw [hact]
    have hy : 0 ≤ y := Finset.sum_nonneg fun i _ ↦ F.activity_nonneg t ht i
    have := P.drive_pos
    have := P.link_pos
    nlinarith [mul_nonneg (Nat.cast_nonneg m) P.drive_pos.le,
      mul_nonneg P.link_pos.le hy]
  have hw : P.w < P.poolStar := (div_lt_one hs).mp P.stable
  have hb : P.w * P.B < actual * P.poolStar :=
    (mul_le_mul_of_nonneg_left hB P.link_pos.le).trans_lt (by nlinarith)
  have hc : 0 < 1 - P.w * P.B / (actual * P.poolStar) := by
    have := (div_lt_one (mul_pos ha hs)).mpr hb
    linarith
  refine ⟨hc, ?_⟩
  have hmatched : ((m : ℝ) * P.c + P.w * P.S) / P.poolStar =
      P.S + (m : ℝ) * P.g := by
    have hm := P.matched
    change P.S = ((m : ℝ) * P.c + P.w * P.S) / P.poolStar - (m : ℝ) * P.g at hm
    linarith
  have hfrac : ((m : ℝ) * P.c + P.w * y) / actual -
      ((m : ℝ) * P.c + P.w * P.S) / P.poolStar =
        P.w * P.B * (y - P.S) / (actual * P.poolStar) := by
    field_simp [ha.ne', hs.ne']
    rw [hact]
    dsimp [HeldParameters.poolStar]
    ring
  change P.ν * (((m : ℝ) * P.c + P.w * y) / actual - (m : ℝ) * P.g - y) = _
  calc
    _ = P.ν * ((((m : ℝ) * P.c + P.w * y) / actual -
        ((m : ℝ) * P.c + P.w * P.S) / P.poolStar) - (y - P.S)) := by rw [hmatched]; ring
    _ = _ := by rw [hfrac]; ring

theorem total_invariant (t : ℝ) (ht : t ∈ Icc 0 H) : ∑ i, x t i = P.S := by
  let q := fun s ↦ (∑ i, x s i) - P.S
  let a := fun s ↦ 1 - P.w * P.B / (P.completePool input (x s) * P.poolStar)
  have hd : ∀ s ∈ Icc 0 H, HasDerivAt q (-P.ν * a s * q s) s := by
    intro s hs
    have hh := (F.sum_equation s hs).sub_const P.S
    rw [(F.sum_displacement s hs).2] at hh
    exact hh
  have hsq : ∀ s ∈ Icc 0 H, HasDerivAt (fun s ↦ q s ^ 2)
      (-2 * P.ν * a s * q s ^ 2) s := by
    intro s hs
    convert! (hd s hs).pow 2 using 1
    ring
  have hnonpos : ∀ s ∈ Icc 0 H, -2 * P.ν * a s * q s ^ 2 ≤ 0 := by
    intro s hs
    have hν := P.rate_pos
    have ha : 0 < a s := (F.sum_displacement s hs).1
    have hmul : 0 ≤ 2 * P.ν * a s * q s ^ 2 := by positivity
    linarith
  have hanti : AntitoneOn (fun s ↦ q s ^ 2) (Icc 0 H) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 H)
      (fun s hs ↦ (hsq s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hsq s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ hnonpos s (interior_subset hs))
  have hb := hanti (show 0 ∈ Icc (0 : ℝ) H from ⟨le_rfl, F.duration⟩) ht ht.1
  have hq0 : q 0 = 0 := by dsimp [q]; rw [F.initial_total]; ring
  change q t ^ 2 ≤ q 0 ^ 2 at hb
  rw [hq0, zero_pow (by decide : 2 ≠ 0)] at hb
  have hq : q t = 0 := by nlinarith [sq_nonneg (q t)]
  exact sub_eq_zero.mp hq

theorem fixed_complete_pool (t : ℝ) (ht : t ∈ Icc 0 H) :
    P.completePool input (x t) = P.poolStar := by
  rw [P.completePool_sum input (x t) F.matched_input, F.total_invariant t ht]
  rfl

end HeldPhase
end
end MindFormal.ConditionalNewsChain
