import MindFormal.Example.A617Judgment.EpisodeQueryPool
set_option linter.style.header false

/-! The signed full-pool second iterate at rest and the finite N4
comparison, with the self-input condition derived from contraction. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped NNReal BigOperators
variable {N : ℕ}

theorem field_second_zero {σ g : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g)
    (ha : 0 ≤ 1 / 2 - g) (G : Fin N → Fin N → ℝ) (e i : Fin N) (hie : i ≠ e)
    (hself : (1 / 2 - g) * |G e e| < σ) :
    field σ g G e (field σ g G e 0) i =
      max (queryC (1 / 2 - g) G e i/(2*σ+queryB (1 / 2 - g) G e)-g) 0 := by
  let a := 1 / 2 - g
  have hz : field σ g G e 0 = fun j ↦ if j=e then a else 0 := by
    rw [field_zero hσ hg]
    simp only [max_eq_left ha,a]
  have hpos : 0 < σ+G e e*a := by
    have hh := mul_le_mul_of_nonneg_right (neg_abs_le (G e e)) ha
    dsimp only [a]
    nlinarith
  have hr (j : Fin N) : raw σ G e (field σ g G e 0) j =
      if j=e then σ+G e e*a else max (G j e) 0*a := by
    simp only [raw,hz,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    by_cases hj : j=e
    · simp only [hj,ite_true,max_eq_left hpos.le]
    · simp only [hj,ite_false,zero_add]
      rw [max_mul_of_nonneg _ _ ha,zero_mul]
  have hp : pool σ (raw σ G e (field σ g G e 0)) = 2*σ+queryB a G e := by
    have hs : (∑ j, raw σ G e (field σ g G e 0) j) =
        σ+G e e*a+∑ j ∈ Finset.univ.erase e, max (G j e) 0*a := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ raw σ G e (field σ g G e 0) j) (Finset.mem_univ e)]
      rw [hr e,ite_eq_left rfl]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [hr j,ite_eq_right (Finset.mem_erase.mp hj).1]
    unfold pool
    rw [hs,← Finset.sum_mul]
    unfold queryB
    ring
  change max (raw σ G e (field σ g G e 0) i /
    pool σ (raw σ G e (field σ g G e 0))-g) 0 = _
  rw [hp,hr i,ite_eq_right hie]
  unfold queryC
  congr 2
  ring

theorem frozen_closed_enclosure {ν σ g M : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 < g) (hga : g < 1 / 2) (hM : 0 ≤ M) (H : ℝ≥0)
    (G : Fin N → Fin N → ℝ) (e : Fin N)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1) :
    ∃ x : C(ℝ, Fin N → ℝ),
      (∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        x t i = expConv ν 0 (fun s ↦ field σ g G e (x s) i) t) ∧
      (∀ t ∈ Icc (0 : ℝ) H, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1-g) ∧ x 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) H, ∀ i, i ≠ e →
        |x t i-closedQuery ν g (2*σ) (queryB (1 / 2 - g) G e)
          (queryC (1 / 2 - g) G e i) t| ≤
          (1 / 2 - g)*(rate N σ M)^2/(1-rate N σ M)*thirdTail ν t) := by
  obtain ⟨x,hx,hb,hz,he⟩ := frozen_second_enclosure hν hσ hg hga hM H G e hrow hL
  refine ⟨x,hx,hb,hz,?_⟩
  intro t ht i hie
  rw [← secondQuery_closed hν hσ hg (by linarith) ht.1 G e i hie
    (query_self_bound hσ hg hM G e hrow hL)]
  exact (show |x t i-secondQuery ν σ g G e t i| ≤ ‖x t-secondQuery ν σ g G e t‖ from
    by simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      norm_le_pi_norm (x t-secondQuery ν σ g G e t) i).trans
      (he t ht)

theorem frozen_closed_rest {σ g M : ℝ} (hσ : 0 < σ) (hg : 0 < g)
    (hga : g < 1 / 2) (hM : 0 ≤ M) (G : Fin N → Fin N → ℝ) (e : Fin N)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1) :
    ∃ x : Fin N → ℝ, field σ g G e x=x ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ 1-g) ∧
      (∀ y, field σ g G e y=y → y=x) ∧
      (∀ i, i ≠ e →
        |x i-max (queryC (1 / 2 - g) G e i/(2*σ+queryB (1 / 2 - g) G e)-g) 0| ≤
          (1 / 2 - g)*(rate N σ M)^2/(1-rate N σ M)) := by
  obtain ⟨x,hx,hb,hu,he⟩ := frozen_rest_enclosure hσ hg hga hM G e hrow hL
  refine ⟨x,hx,hb,hu,?_⟩
  intro i hie
  rw [← field_second_zero hσ hg.le (by linarith) G e i hie
    (query_self_bound hσ hg hM G e hrow hL)]
  exact (show |x i-field σ g G e (field σ g G e 0) i| ≤
      ‖x-field σ g G e (field σ g G e 0)‖ from
    by simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      norm_le_pi_norm (x-field σ g G e (field σ g G e 0)) i).trans he

end
end MindFormal.A617Judgment.EpisodeFamily
