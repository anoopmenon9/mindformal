import MindFormal.Example.ReasoningPreparations.OddTables
import MindFormal.Example.ReasoningPreparations.BeliefTables
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option maxRecDepth 8192
namespace MindFormal.ReasoningPreparations
noncomputable section
open Set

def oddLo : Fin 4 → ℚ := ![10531607/100000000,10465416/100000000,
  2020269/100000000,2020269/100000000]
def oddHi : Fin 4 → ℚ := ![10531610/100000000,10465419/100000000,
  2020272/100000000,2020272/100000000]
def oddLower (a : Fin 4) (t : ℚ) (i : Fin 15) : ℚ := oddTarget a i*(1-1/expLower t)
def oddUpper (a : Fin 4) (t : ℚ) (i : Fin 15) : ℚ := oddTarget a i*(1-1/expUpper t)

set_option maxHeartbeats 800000 in
-- The finite rational Taylor checks certify every report and every rival.
theorem odd_margin_data :
    (∀ a, 0≤oddLo a ∧ oddLo a≤oddHi a ∧ oddHi a≤1 ∧
      0<expLower (oddLo a) ∧ 0<expLower (oddHi a) ∧ (oddWinner a).val<7) ∧
    (∀ a i, i.val<7 → 0<oddTarget a i) ∧
    (∀ a, (∀ i, i.val<7 → oddUpper a (oddLo a) i<1/1000-1/10^12) ∧
      1/1000+1/10^12<oddLower a (oddHi a) (oddWinner a) ∧
      ∀ i, i.val<7 → i≠oddWinner a → oddUpper a (oddHi a) i<1/1000-1/10^12) := by
  norm_num [Fin.forall_fin_succ,oddLo,oddHi,oddLower,oddUpper,oddTarget,oddAnchor,
    oddWinner,oddZ,oddRule,expUpper,expLower,Finset.sum_range_succ]

theorem odd_endpoint (a : Fin 4) (i : Fin 15) (hi : i.val<7) (t : ℚ)
    (ht : 0≤t) (ht1 : t≤1) (hl : 0<expLower t) :
    (oddLower a t i:ℝ)≤oddReference a t i ∧ oddReference a t i≤(oddUpper a t i:ℝ) := by
  have hn : (0:ℝ)≤oddTarget a i := by exact_mod_cast (odd_target_data a).1 i |>.1
  obtain ⟨he1,he2⟩ := negative_exp_bounds t ht ht1 hl
  have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_left he2 1) hn
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left he1 1) hn
  simpa [oddLower,oddUpper,oddReference,hi] using And.intro h1 h2

theorem odd_margins (a : Fin 4) :
    (∀ t ∈ Icc (0:ℝ) (oddLo a), ∀ i, i.val<7 → oddReference a t i<1/1000-1/10^12) ∧
    1/1000+1/10^12<oddReference a (oddHi a) (oddWinner a) ∧
    (∀ t ∈ Icc (0:ℝ) (oddHi a), ∀ i, i.val<7 → i≠oddWinner a →
      oddReference a t i<1/1000-1/10^12) := by
  have ht := odd_margin_data.1 a
  have hn := odd_margin_data.2.2 a
  have mono (i : Fin 15) (hi : i.val<7) : Monotone (fun t ↦ oddReference a t i) := by
    intro s t hst
    simp only [oddReference,ite_eq_left hi]
    have he := Real.exp_le_exp.mpr (neg_le_neg hst)
    have hT : (0:ℝ)≤oddTarget a i := by exact_mod_cast (odd_target_data a).1 i |>.1
    exact (show (oddTarget a i:ℝ)*(1-Real.exp (-s))≤
      (oddTarget a i:ℝ)*(1-Real.exp (-t)) from
      mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) hT)
  refine ⟨?_,?_,?_⟩
  · intro t htt i hi
    have hb := (odd_endpoint a i hi (oddLo a) ht.1 (ht.2.1.trans ht.2.2.1) ht.2.2.2.1).2
    have hh : (oddUpper a (oddLo a) i:ℝ)<1/1000-1/10^12 := by
      have h := (Rat.cast_lt (K:=ℝ)).mpr (hn.1 i hi)
      norm_num at h ⊢
      exact h
    exact ((mono i hi htt.2).trans hb).trans_lt hh
  · have hb := (odd_endpoint a (oddWinner a) ht.2.2.2.2.2 (oddHi a)
      (ht.1.trans ht.2.1) ht.2.2.1 ht.2.2.2.2.1).1
    have hh : (1/1000+1/10^12:ℝ)<oddLower a (oddHi a) (oddWinner a) := by
      have h := (Rat.cast_lt (K:=ℝ)).mpr hn.2.1
      norm_num at h ⊢
      exact h
    exact hh.trans_le hb
  · intro t htt i hi hne
    have hb := (odd_endpoint a i hi (oddHi a) (ht.1.trans ht.2.1) ht.2.2.1 ht.2.2.2.2.1).2
    have hh : (oddUpper a (oddHi a) i:ℝ)<1/1000-1/10^12 := by
      have h := (Rat.cast_lt (K:=ℝ)).mpr (hn.2.2 i hi hne)
      norm_num at h ⊢
      exact h
    exact ((mono i hi htt.2).trans hb).trans_lt hh

end
end MindFormal.ReasoningPreparations
