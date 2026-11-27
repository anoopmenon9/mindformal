import MindFormal.Example.A617Judgment.EpisodeQueryFrozen
import MindFormal.Tools.A617Judgment.EpisodeQueryIntegral
set_option linter.style.header false

/-! The complete signed pool in N4, with its self term and every positive
competitor term. No nonnegative-matrix assumption is made. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped BigOperators
variable {N : ℕ}

def queryB (a : ℝ) (G : Fin N → Fin N → ℝ) (e : Fin N) : ℝ :=
  a*(G e e+∑ j ∈ Finset.univ.erase e, max (G j e) 0)

def queryC (a : ℝ) (G : Fin N → Fin N → ℝ) (e i : Fin N) : ℝ :=
  a*max (G i e) 0

theorem raw_firstQuery {ν σ a t : ℝ} (hν : 0 ≤ ν) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (G : Fin N → Fin N → ℝ) (e : Fin N) (hself : a * |G e e| < σ) (i : Fin N) :
    raw σ G e (firstQuery ν a e t) i =
      if i=e then σ+G e e*(a*firstTail ν t)
      else max (G i e) 0*(a*firstTail ν t) := by
  have hq : 0 ≤ a*firstTail ν t := mul_nonneg ha (firstTail_nonneg hν ht)
  have hqa : a*firstTail ν t ≤ a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (firstTail_le_one ν t) ha
  have hprod : |G e e*(a*firstTail ν t)| ≤ a*|G e e| := by
    rw [abs_mul,abs_of_nonneg hq]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hqa (abs_nonneg (G e e))
  have hpos : 0 < σ+G e e*(a*firstTail ν t) := by
    linarith [neg_abs_le (G e e*(a*firstTail ν t))]
  simp only [raw,firstQuery,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases hi : i=e
  · simp only [hi,ite_true,max_eq_left hpos.le]
  · simp only [hi,ite_false,zero_add]
    rw [max_mul_of_nonneg _ _ hq,zero_mul]

theorem pool_firstQuery {ν σ a t : ℝ} (hν : 0 ≤ ν) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (G : Fin N → Fin N → ℝ) (e : Fin N) (hself : a * |G e e| < σ) :
    pool σ (raw σ G e (firstQuery ν a e t)) = 2*σ+queryB a G e*firstTail ν t := by
  have hr := raw_firstQuery hν ha ht G e hself
  have hs : (∑ j, raw σ G e (firstQuery ν a e t) j) =
      σ+G e e*(a*firstTail ν t)+
        ∑ j ∈ Finset.univ.erase e, max (G j e) 0*(a*firstTail ν t) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ raw σ G e (firstQuery ν a e t) j) (Finset.mem_univ e)]
    rw [hr e,ite_eq_left rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hr j,ite_eq_right (Finset.mem_erase.mp hj).1]
  unfold pool
  rw [hs,← Finset.sum_mul]
  unfold queryB
  ring

theorem query_D_pos {σ a : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a)
    (G : Fin N → Fin N → ℝ) (e : Fin N) (hself : a * |G e e| < σ) :
    0 < 2*σ+queryB a G e := by
  have hs : 0 ≤ ∑ j ∈ Finset.univ.erase e, max (G j e) 0 :=
    Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  have hneg := mul_le_mul_of_nonneg_left (neg_abs_le (G e e)) ha
  unfold queryB
  nlinarith [mul_nonneg ha hs]

theorem field_firstQuery {ν σ g t : ℝ} (hν : 0 ≤ ν) (ha : 0 ≤ 1 / 2 - g)
    (ht : 0 ≤ t) (G : Fin N → Fin N → ℝ) (e i : Fin N) (hie : i ≠ e)
    (hself : (1 / 2 - g) * |G e e| < σ) :
    field σ g G e (firstQuery ν (1 / 2 - g) e t) i =
      max (queryShare ν (2*σ) (queryB (1 / 2 - g) G e)
        (queryC (1 / 2 - g) G e i) t-g) 0 := by
  change max (raw σ G e (firstQuery ν (1 / 2 - g) e t) i /
    pool σ (raw σ G e (firstQuery ν (1 / 2 - g) e t))-g) 0 = _
  rw [pool_firstQuery hν ha ht G e hself,raw_firstQuery hν ha ht G e hself i,
    ite_eq_right hie,queryShare_filter_form]
  unfold queryC
  congr 2
  ring

theorem secondQuery_closed {ν σ g H : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 < g) (ha : 0 ≤ 1 / 2 - g) (hH : 0 ≤ H)
    (G : Fin N → Fin N → ℝ) (e i : Fin N) (hie : i ≠ e)
    (hself : (1 / 2 - g) * |G e e| < σ) :
    secondQuery ν σ g G e H i = closedQuery ν g (2*σ)
      (queryB (1 / 2 - g) G e) (queryC (1 / 2 - g) G e i) H := by
  have he : secondQuery ν σ g G e H i = expConv ν 0
      (fun s ↦ max (queryShare ν (2*σ) (queryB (1 / 2 - g) G e)
        (queryC (1 / 2 - g) G e i) s-g) 0) H := by
    unfold secondQuery expConv
    congr 2
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hH] at hs
    dsimp only
    rw [field_firstQuery hν.le ha hs.1 G e i hie hself]
  rw [he]
  exact clipped_query_integral hν hg (by positivity) (query_D_pos hσ ha G e hself)
    (mul_nonneg ha (le_max_right _ _)) hH

theorem query_self_bound {σ g M : ℝ} (hσ : 0 < σ) (hg : 0 < g)
    (hM : 0 ≤ M) (G : Fin N → Fin N → ℝ) (e : Fin N)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1) :
    (1 / 2 - g) * |G e e| < σ := by
  have he : |G e e| ≤ M :=
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (G e j)) (Finset.mem_univ e)).trans
      (hrow e)
  have hr : ((N : ℝ)+1)*M < σ := (div_lt_one hσ).mp hL
  have hmσ : M < σ := by nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hM]
  have ha : 1 / 2 - g ≤ 1 := by linarith
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans_lt (he.trans_lt hmσ)

end
end MindFormal.A617Judgment.EpisodeFamily
