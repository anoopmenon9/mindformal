import MindFormal.Tools.ReceiptTiming.Tube
set_option linter.style.header false

/-! A strict numerical NC1 cap closes the temporary relation stop. No
boundedness or successful native enclosure is supplied for the whole run. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set
open scoped Topology
variable {I : Type*} [Finite I]

theorem relation_cap_close {T K B δ : ℝ} (hT : 0 ≤ T) (hK : 0 < K)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hstrict : B + δ < K)
    (x v : ℝ → I → I → ℝ) (hx : Continuous x) (hx0 : x 0 = 0)
    (hv : ∀ t ∈ Icc 0 T, ∀ i j, |v t i j| ≤ B)
    (hstop : ∀ t ∈ Icc 0 T,
      (∀ s ∈ Icc 0 t, ∀ i j, |x s i j| ≤ K) →
      ∀ i j, |x t i j - v t i j| ≤ δ) :
    (∀ t ∈ Icc 0 T, ∀ i j, |x t i j| < K) ∧
    (∀ t ∈ Icc 0 T, ∀ i j, |x t i j - v t i j| ≤ δ) := by
  let := Fintype.ofFinite I
  let X : C(HorizonTime T,(I × I) → ℝ) :=
    ⟨fun t ij ↦ x t ij.1 ij.2,continuous_pi fun ij ↦
      ((continuous_apply ij.2).comp ((continuous_apply ij.1).comp hx)).comp
        continuous_subtype_val⟩
  let Z : C(HorizonTime T,(I × I) → ℝ) := 0
  have hstart : ‖X ⟨0,le_rfl,hT⟩-Z ⟨0,le_rfl,hT⟩‖ < K := by
    change ‖(fun ij : I × I ↦ x 0 ij.1 ij.2) - 0‖ < K
    simp only [hx0,Pi.zero_apply,sub_zero,show (fun _ : I × I ↦ (0 : ℝ)) = 0 from rfl,
      norm_zero]
    exact hK
  have hc := ReceiptTiming.close_first_exit hT X Z hstart (fun t ht ↦ by
    have hp : ∀ s ∈ Icc 0 (t : ℝ), ∀ i j, |x s i j| ≤ K := by
      intro s hs i j
      let s' : HorizonTime T := ⟨s,hs.1,hs.2.trans t.property.2⟩
      have hn := ht s' hs.2
      have hi := norm_le_pi_norm (X s'-Z s') (i,j)
      change ‖x s i j - 0‖ ≤ ‖X s'-Z s'‖ at hi
      rw [sub_zero,Real.norm_eq_abs] at hi
      exact hi.trans hn
    have he := hstop t t.property hp
    apply lt_of_le_of_lt ?_ hstrict
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hB hδ)).mpr
    intro ij
    change ‖x t ij.1 ij.2 - 0‖ ≤ B + δ
    rw [sub_zero,Real.norm_eq_abs]
    calc
      _ = |(x t ij.1 ij.2-v t ij.1 ij.2)+v t ij.1 ij.2| := by congr 1; ring
      _ ≤ |x t ij.1 ij.2-v t ij.1 ij.2|+|v t ij.1 ij.2| := abs_add_le _ _
      _ ≤ B + δ := by linarith [he ij.1 ij.2,hv t t.property ij.1 ij.2])
  have hall : ∀ t ∈ Icc 0 T, ∀ i j, |x t i j| < K := by
    intro t ht i j
    let t' : HorizonTime T := ⟨t,ht⟩
    have hi := norm_le_pi_norm (X t'-Z t') (i,j)
    change ‖x t i j - 0‖ ≤ ‖X t'-Z t'‖ at hi
    rw [sub_zero,Real.norm_eq_abs] at hi
    exact hi.trans_lt (hc t')
  refine ⟨hall,?_⟩
  intro t ht
  exact hstop t ht (fun s hs i j ↦
    (hall s ⟨hs.1,hs.2.trans ht.2⟩ i j).le)

end
end MindFormal.A617Judgment
