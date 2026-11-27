import MindFormal.Example.PageReductions.FrozenQuery
import MindFormal.Example.PageReductions.QueryMargin
set_option linter.style.header false

/-! TR3's uniform rival bound, with the original eta_path=M*L/(2*sigma). -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N : ℕ}

theorem base_trajectory_bounds {ν σ g M : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 < g) (hg1 : g < 1) (hM : 0 ≤ M) (h : ℝ≥0)
    (G : Fin N → Fin N → ℝ) (p : Fin N) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) (x : C(ℝ, Fin N → ℝ))
    (he : ∀ t ∈ Icc (0 : ℝ) h, ∀ i,
      x t i = expConv ν 0 (fun r ↦ field σ g G p (x r) i) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) h, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1 - g) :
    ∀ t ∈ Icc (0:ℝ) h, ∀ i,
      x t i ≤ (if i = p then max (1/2-g) 0 else 0)+rate N σ M := by
  have hF := (contract hσ hM g G p hrow hL).2.continuous
  have hL0 : 0 ≤ rate N σ M := by unfold rate; positivity
  have htarg : ∀ t ∈ Icc (0:ℝ) h, ∀ i,
      field σ g G p (x t) i ≤ (if i = p then max (1/2-g) 0 else 0)+rate N σ M := by
    intro t ht i
    have hn : ‖x t‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      rw [Real.norm_eq_abs,abs_of_nonneg (hb t ht j).1]
      linarith [(hb t ht j).2]
    have hl := field_lipschitz hσ hM g G p hrow (x t) 0
    rw [sub_zero] at hl
    have hi := norm_le_pi_norm (field σ g G p (x t)-field σ g G p 0) i
    rw [field_zero hσ hg.le] at hi hl
    simp only [Pi.sub_apply,Real.norm_eq_abs] at hi
    have hnum := mul_le_mul_of_nonneg_left hn hL0
    linarith [(abs_le.mp (hi.trans hl)).2]
  intro t ht i
  rw [he t ht i]
  have hi := expConv_bounds hν ht.1 le_rfl
    (((continuous_apply i).comp (hF.comp x.continuous)).intervalIntegrable 0 t)
    (fun r _ ↦ (field_bounds hσ hg hg1 G p (x r) i).1)
    (fun r hr ↦ htarg r ⟨hr.1,hr.2.trans ht.2⟩ i)
  have hnon : 0 ≤ (if i = p then max (1/2-g) 0 else 0)+rate N σ M := by
    split_ifs <;> positivity
  simpa only [Function.comp_def,max_eq_right hnon] using hi.2

/-- The source's full-pool upper bound for every absent role, at every time. -/
theorem rival_field_bound {σ g M L : ℝ} (hσ : 0 < σ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (G : Fin N → Fin N → ℝ) (p q : Fin N) (hqp : q ≠ p)
    (hG : ∀ i j, 0 ≤ G i j) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (x : Fin N → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (hx : ∀ i, x i ≤ (if i = p then (1 / 2 : ℝ) else 0) + L) :
    field σ g G p x q ≤ max (G q p/(4*σ)-g) 0+M*L/(2*σ) := by
  have hr (i : Fin N) : raw σ G p x i = (if i = p then σ else 0)+∑ j, G i j*x j := by
    exact max_eq_left (add_nonneg (by split_ifs <;> positivity)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hG i j) (hx0 j)))
  have hpool : 2*σ ≤ pool σ (raw σ G p x) := by
    have hs := Finset.single_le_sum (s := Finset.univ)
      (fun j _ ↦ show 0 ≤ raw σ G p x j from le_max_right _ _) (Finset.mem_univ p)
    rw [hr p,ite_eq_left rfl] at hs
    have hp := Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ mul_nonneg (hG p j) (hx0 j))
    unfold pool
    linarith
  have hrecur : ∑ j, G q j*x j ≤ G q p/2+M*L := by
    calc
      _ ≤ ∑ j, G q j*((if j = p then (1/2:ℝ) else 0)+L) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx j) (hG q j)
      _ = G q p/2+(∑ j, |G q j|)*L := by
        simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
          Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_mul,
          abs_of_nonneg (hG q _)]
        ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (hrow q) hL]
  have hc : raw σ G p x q/pool σ (raw σ G p x) ≤ (G q p/2+M*L)/(2*σ) := by
    apply (div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hpool).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    change raw σ G p x q ≤ _
    rw [hr q,ite_eq_right hqp,zero_add]
    exact hrecur
  have he := max_le_max_right 0 (sub_le_sub_right hc g)
  have hML : 0 ≤ M*L/(2*σ) := by positivity
  change max (_-g) 0 ≤ _
  apply he.trans
  apply max_le
  · have hm := le_max_left (G q p/(4*σ)-g) 0
    nlinarith [show (G q p/2+M*L)/(2*σ)-g =
      G q p/(4*σ)-g+M*L/(2*σ) by ring]
  · exact add_nonneg (le_max_right _ _) hML

/-- Integrating the rival target preserves the uniform path bound. -/
theorem rival_trajectory_bound {ν σ g M : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 < g) (hg1 : g < 1) (hM : 0 ≤ M) (h : ℝ≥0)
    (G : Fin N → Fin N → ℝ) (p q : Fin N) (hqp : q ≠ p)
    (hG : ∀ i j, 0 ≤ G i j) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) (x : C(ℝ, Fin N → ℝ))
    (he : ∀ t ∈ Icc (0 : ℝ) h, ∀ i,
      x t i = expConv ν 0 (fun r ↦ field σ g G p (x r) i) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) h, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1 - g) :
    ∀ t ∈ Icc (0:ℝ) h,
      x t q ≤ max (G q p/(4*σ)-g) 0+M*rate N σ M/(2*σ) := by
  have hbase := base_trajectory_bounds hν hσ hg hg1 hM h G p hrow hL x he hb
  have hL0 : 0 ≤ rate N σ M := by unfold rate; positivity
  have hF := (contract hσ hM g G p hrow hL).2.continuous
  intro t ht
  rw [he t ht q]
  have htarg : ∀ r ∈ Icc (0:ℝ) t,
      field σ g G p (x r) q ≤ max (G q p/(4*σ)-g) 0+M*rate N σ M/(2*σ) := by
    intro r hr
    have hrh : r ∈ Icc (0:ℝ) h := ⟨hr.1,hr.2.trans ht.2⟩
    apply rival_field_bound hσ hM hL0 G p q hqp hG hrow (x r)
      (fun i ↦ (hb r hrh i).1)
    intro i
    apply (hbase r hrh i).trans
    split_ifs <;> linarith [max_le (by linarith : 1/2-g ≤ (1/2:ℝ)) (by norm_num : (0:ℝ) ≤ 1/2)]
  have hh := expConv_bounds hν ht.1 le_rfl
    (((continuous_apply q).comp (hF.comp x.continuous)).intervalIntegrable 0 t)
    (fun r _ ↦ (field_bounds hσ hg hg1 G p (x r) q).1) htarg
  have hz : 0 ≤ max (G q p/(4*σ)-g) 0+M*rate N σ M/(2*σ) := by positivity
  simpa only [Function.comp_def,max_eq_right hz] using hh.2

end
end MindFormal.PageReductions.Query
