import MindFormal.Example.Overlap.TrainingRows
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Why the final blank interval actually clears the recurrent pool.
The learned primary column is small; no value or native-focus reset is used. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def clearingCap : ℝ := Real.exp (-L)+16*bN
theorem clearing_cap_positive : 0 < clearingCap := by
  have := bN_pos
  dsimp [clearingCap]
  positivity

theorem partial_bank_le_weight (B : Bank) (t : ℝ) (l : Fin 324) :
    partialBank B B.edges t l ≤ B.weight l := by
  have hh := (partial_bank_bounds B B.edges t l).2
  rw [edge_sum B B.edges B.edges_nodup] at hh
  split_ifs at hh
  · exact hh
  · exact hh.trans (B.nonnegative l)

theorem partial_primary_column_zero (B : Bank) (t : ℝ) (i : Fin 18) :
    partialBank B B.edges t (edgeIndex i 16) = 0 := by
  have hh := partial_bank_le_weight B t (edgeIndex i 16)
  rw [B.no_primary _ (Or.inr (edge_decode i 16).2)] at hh
  exact le_antisymm hh (partial_bank_bounds B B.edges t _).1

theorem clearing_prediction {z : State} (hz : teachingBox z)
    (hx : ∀ j, j ≠ 16 → mindActivity z j ≤ clearingCap)
    (hcol : ∀ i, |mindRelation z i 16| ≤ gamma/4) (i : Fin 18) :
    prediction z i ≤ gamma/4+n*K*clearingCap := by
  have hmain : mindRelation z i 16*mindActivity z 16 ≤ gamma/4 := by
    have hh := mul_le_mul (hcol i) (hz.2.1 16) (hz.1.1 16)
      (by have := gamma_pos; positivity : 0 ≤ gamma/4)
    rw [mul_one] at hh
    have he : |mindRelation z i 16*mindActivity z 16| ≤ gamma/4 := by
      rw [abs_mul,abs_of_nonneg (hz.1.1 16)]
      exact hh
    exact (le_abs_self _).trans he
  have hother : (∑ j ∈ (Finset.univ : Finset (Fin 18)).erase 16,
      mindRelation z i j*mindActivity z j) ≤ 17*K*clearingCap := by
    calc
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin 18)).erase 16, K*clearingCap := by
        apply Finset.sum_le_sum
        intro j hj
        have hh := mul_le_mul (hz.2.2.2 i j) (hx j (Finset.ne_of_mem_erase hj))
          (hz.1.1 j) (by norm_num [K] : 0 ≤ K)
        have he : |mindRelation z i j*mindActivity z j| ≤ K*clearingCap := by
          rw [abs_mul,abs_of_nonneg (hz.1.1 j)]
          exact hh
        exact (le_abs_self _).trans he
      _ = _ := by simp; ring
  have he := Finset.add_sum_erase Finset.univ
    (fun j ↦ mindRelation z i j*mindActivity z j) (Finset.mem_univ 16)
  have hc : 0 ≤ K*clearingCap := mul_nonneg (by norm_num [K]) clearing_cap_positive.le
  dsimp [prediction,n]
  linarith

theorem full_targets_zero {q : Fin 18 → ℝ} {z : State}
    (hraw : ∀ i, raw (fun _ ↦ 0) q z i ≤ gate) :
    ∀ i, fullTarget (fun _ ↦ 0) q z i = 0 := by
  let J := fun i ↦ max (raw (fun _ ↦ 0) q z i) 0
  have hJ (i : Fin 18) : 0 ≤ J i := le_max_right _ _
  have hP : 0 < pool 1 J := pool_pos 1 J (by norm_num) hJ
  have hP1 : 1 ≤ pool 1 J := by
    have hh : 0 ≤ ∑ i, J i := Finset.sum_nonneg (fun i _ ↦ hJ i)
    dsimp [pool]
    linarith
  intro i
  change max (J i/pool 1 J-gate) 0 = 0
  apply max_eq_right
  have hJi : J i ≤ gate := max_le (hraw i) (by norm_num [gate])
  have hshare : J i/pool 1 J ≤ gate := (div_le_iff₀ hP).mpr (hJi.trans
    (by have := mul_le_mul_of_nonneg_left hP1 (by norm_num [gate] : 0 ≤ gate); simpa using this))
  linarith

/-- All eighteen targets, including the previously primed primary,
vanish under the printed cooldown bound. Learned III values are arbitrary. -/
theorem clearing_targets {q : Fin 18 → ℝ} {z : State} (hz : teachingBox z)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (hx : ∀ j, j ≠ 16 → mindActivity z j ≤ clearingCap)
    (hcol : ∀ i, |mindRelation z i 16| ≤ gamma/4) :
    ∀ i, fullTarget (fun _ ↦ 0) q z i = 0 := by
  apply full_targets_zero
  intro i
  have hd : drive 0 (q i) (mindValue z i) = a*q i := by
    simp [drive,Saturation.magnitude,Saturation.ratio]
  have hpred := clearing_prediction hz hx hcol i
  have ha := a_pos
  have hr := hz.2.2.1 i
  have hraw : raw (fun _ ↦ 0) q z i ≤ 2*a+gamma/4+n*K*clearingCap := by
    dsimp only [raw]
    rw [hd]
    nlinarith [(hq i).2]
  exact hraw.trans cooldown_bounds.2.2.2.le

end
end MindFormal.OverlapSource
