import MindFormal.Tools.A595Carried.OmissionLeading
import Mathlib.Data.Set.Finite.Lemmas

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.OmissionLeading
noncomputable section
open Set Filter Topology

def blockNet (β : ℝ) (k : ℕ) (γ : ℝ) : ℝ :=
  net β ((k : ℝ)*(10+γ)+10)-net β ((k : ℝ)*(10+γ))

theorem derivative_net (β t : ℝ) : HasDerivAt (net β) (rate β t) t := by
  convert (((derivative_J11 t).const_mul β).sub
    ((derivative_J01 t).const_mul (2*(1-β)))).div_const 8 using 1
  · rfl
  · dsimp only [rate]
    ring

theorem block_integral (β a b : ℝ) :
    (∫ s in a..b,rate β s)=net β b-net β a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ derivative_net β s)
  exact (by unfold rate Z0 Z1; fun_prop : Continuous (rate β)).intervalIntegrable a b

theorem block_decrease (k : ℕ) : blockNet (1/2) k 0<0 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hh := intervalIntegral.integral_pos
    (by linarith : (k : ℝ)*10<(k : ℝ)*10+10)
    (by unfold rate Z0 Z1; fun_prop :
      ContinuousOn (fun s ↦ -rate (1/2) s) (Icc ((k : ℝ)*10) ((k : ℝ)*10+10)))
    (fun s hs ↦ le_of_lt (neg_pos.mpr (decrease_rate (by linarith [hs.1]))))
    ⟨(k : ℝ)*10+5,⟨by linarith,by linarith⟩,
      neg_pos.mpr (decrease_rate (by linarith))⟩
  rw [intervalIntegral.integral_neg,block_integral] at hh
  simpa only [blockNet,add_zero] using neg_pos.mp hh

theorem block_increase (k : ℕ) : 0<blockNet (9/10) k 0 := by
  by_cases hk : k=0
  · subst k
    norm_num [blockNet,net,J01,J11] at ⊢
    have h := ten_margins.2
    norm_num [net,J01,J11] at h
    linarith
  have hkn : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hkn
  have hh := intervalIntegral.integral_pos
    (by linarith : (k : ℝ)*10<(k : ℝ)*10+10)
    (by unfold rate Z0 Z1; fun_prop :
      ContinuousOn (rate (9/10)) (Icc ((k : ℝ)*10) ((k : ℝ)*10+10)))
    (fun s hs ↦ (increase_rate (by linarith [hs.1])).le)
    ⟨(k : ℝ)*10+5,⟨by linarith,by linarith⟩,
      increase_rate (by linarith)⟩
  rw [block_integral] at hh
  simpa only [blockNet,add_zero] using hh

theorem block_continuous (β : ℝ) (k : ℕ) : Continuous (blockNet β k) := by
  unfold blockNet net J01 J11
  fun_prop

/-- One positive margin works for the finitely many blocks in both families.
The actual full-run remainder is charged separately. -/
theorem finite_block_margin (N : ℕ) (hN : 0 < N) :
    ∃ c : ℝ, 0<c ∧ ∀ k : Fin N,
      c ≤ -blockNet (1/2) k 0 ∧ c ≤ blockNet (9/10) k 0 := by
  let f : Fin N → ℝ := fun k ↦ min (-blockNet (1/2) k 0) (blockNet (9/10) k 0)
  obtain ⟨j,_,hj⟩ := Set.exists_min_image (Set.univ : Set (Fin N)) f
    (Set.finite_univ) ⟨⟨0,hN⟩,Set.mem_univ _⟩
  refine ⟨f j,?_,?_⟩
  · exact lt_min (neg_pos.mpr (block_decrease j)) (block_increase j)
  intro k
  have hh := hj k (Set.mem_univ _)
  exact ⟨hh.trans (min_le_left _ _),hh.trans (min_le_right _ _)⟩

end
end MindFormal.A595Carried.OmissionLeading
