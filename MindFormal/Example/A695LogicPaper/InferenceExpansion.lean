import MindFormal.Example.A695LogicPaper.QueryClock
import MindFormal.Tools.A695LogicPaper.InferenceDeadlines

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.ShortQuery
noncomputable section
open Set A617Judgment.Episodes A617Judgment.EpisodeFamily PageReductions.Query
open scoped BigOperators NNReal

theorem entry_bound (G : Fin 4 → Fin 4 → ℝ)
    (hrow : ∀ i,∑ j,|G i j| ≤ 2) (i j : Fin 4) : |G i j| ≤ 2 := by
  exact (Finset.single_le_sum (fun k _ ↦ abs_nonneg (G i k))
    (Finset.mem_univ j)).trans (hrow i)

theorem short_remainder_bound {g h : ℝ} (hg : 0 ≤ g)
    (hh : 0 ≤ h) (G : Fin 4 → Fin 4 → ℝ) (e i : Fin 4)
    (hrow : ∀ i,∑ j,|G i j| ≤ 2) (hpos : ∀ i j,0 ≤ G i j) :
    (1/2-g)*(rate 4 100 2)^2/(1-rate 4 100 2)*thirdTail 1 h+
      (1+rate 4 100 2)*g+
      queryC (1/2) G e i*queryB (1/2) G e/(2*100)^2*h*secondTail 1 h+
      G i e/(4*100)*|secondTail 1 h-h^2/2| ≤ remainder h+2*g := by
  have he (a b : Fin 4) : G a b ≤ 2 := (le_abs_self _).trans (entry_bound G hrow a b)
  have hcol : ∑ j,G j e ≤ 8 := by
    calc
      _ ≤ ∑ _ : Fin 4,(2:ℝ) := Finset.sum_le_sum fun j _ ↦ he j e
      _ = 8 := by norm_num
  have hB : queryB (1/2) G e ≤ 4 := by
    unfold queryB
    simp only [max_eq_left (hpos _ _)]
    have hs : G e e+∑ j ∈ Finset.univ.erase e,G j e=∑ j,G j e := by
      rw [add_comm,Finset.sum_erase_add _ _ (Finset.mem_univ e)]
    rw [hs]
    linarith
  have hB0 : 0 ≤ queryB (1/2) G e := by
    unfold queryB
    exact mul_nonneg (by norm_num)
      (add_nonneg (hpos e e) (Finset.sum_nonneg fun j _ ↦ le_max_right _ _))
  have hC : queryC (1/2) G e i ≤ 1 := by
    unfold queryC
    rw [max_eq_left (hpos i e)]
    linarith [he i e]
  have hC0 : 0 ≤ queryC (1/2) G e i := by unfold queryC; positivity
  have hCB : queryC (1/2) G e i*queryB (1/2) G e ≤ 4 := by
    nlinarith
  have hthird := thirdTail_nonneg (by norm_num : (0:ℝ) ≤ 1) hh
  have hsecond := secondTail_nonneg (by norm_num : (0:ℝ) ≤ 1) hh
  have h1 : (1/2-g)*(rate 4 100 2)^2/(1-rate 4 100 2)*thirdTail 1 h ≤
      thirdTail 1 h/100 := by norm_num [rate]; nlinarith
  have h2 : (1+rate 4 100 2)*g ≤ 2*g := by norm_num [rate]; linarith
  have h3 : queryC (1/2) G e i*queryB (1/2) G e/(2*100)^2*h*secondTail 1 h ≤
      h*secondTail 1 h/10000 := by
    have hm := mul_le_mul_of_nonneg_right hCB (mul_nonneg hh hsecond)
    nlinarith
  have h4 : G i e/(4*100)*|secondTail 1 h-h^2/2| ≤
      |secondTail 1 h-h^2/2|/200 := by
    have hm := mul_le_mul_of_nonneg_right (he i e) (abs_nonneg (secondTail 1 h-h^2/2))
    nlinarith
  unfold remainder
  linarith

/-- A uniform full-pool quadratic enclosure for every acquired positive
four-port bank with row bound two. -/
theorem physical_expansion_100 {ν g : ℝ} (hν : 0 < ν) (hg : 0 < g)
    (hg1 : g < 1/2) (H : ℝ≥0) (G : Fin 4 → Fin 4 → ℝ) (e : Fin 4)
    (hrow : ∀ i,∑ j,|G i j| ≤ 2) (hpos : ∀ i j,0 ≤ G i j) :
    ∃ x : C(ℝ,Fin 4 → ℝ),
      (∀ t ∈ Icc (0:ℝ) H,∀ i,
        x t i=expConv ν 0 (fun s ↦ field 100 g G e (x s) i) t) ∧
      ∀ t ∈ Icc (0:ℝ) H,∀ i,i ≠ e →
        |x t i-G i e/800*(ν*t)^2| ≤ remainder (ν*t)+2*g := by
  obtain ⟨x,hx,_,_,he⟩ := physical_frozen_expansion hν
    (by norm_num : (0:ℝ) < 100) hg hg1
    (by norm_num : (0:ℝ) ≤ 2) H G e hrow (by norm_num [rate]) hpos
    (by linarith [entry_bound G hrow e e])
  refine ⟨x,hx,fun t ht i hie ↦ ?_⟩
  simpa only [show (8*100:ℝ)=800 by norm_num] using (he t ht i hie).trans
    (short_remainder_bound hg.le (mul_nonneg hν.le ht.1) G e i hrow hpos)

end
end MindFormal.A695LogicPaper.ShortQuery
