import MindFormal.Tools.ReceiptTiming.Tube
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set
open scoped Topology
variable {I : Type*} [Finite I]

/-- One first-exit argument closes unequal relation and value caps.
The entering native state is retained, and each coordinate has its own error budget. -/
theorem coordinate_cap_close_from {T : ℝ} (hT : 0 ≤ T)
    (cap B δ : I → ℝ) (hcap : ∀ i, 0 < cap i)
    (hstrict : ∀ i, B i + δ i < cap i)
    (x v : ℝ → I → ℝ) (hx : Continuous x) (hx0 : ∀ i, |x 0 i| < cap i)
    (hv : ∀ t ∈ Icc 0 T, ∀ i, |v t i| ≤ B i)
    (hstop : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, ∀ i, |x s i| ≤ cap i) →
      ∀ i, |x t i - v t i| ≤ δ i) :
    (∀ t ∈ Icc 0 T,∀ i,|x t i| < cap i) ∧
      (∀ t ∈ Icc 0 T,∀ i,|x t i-v t i| ≤ δ i) := by
  let := Fintype.ofFinite I
  let X : C(HorizonTime T,I → ℝ) :=
    ⟨fun t i ↦ x t i/cap i,continuous_pi fun i ↦
      (((continuous_apply i).comp hx).comp continuous_subtype_val).div_const _⟩
  let Z : C(HorizonTime T,I → ℝ) := 0
  have hstart : ‖X ⟨0,le_rfl,hT⟩-Z ⟨0,le_rfl,hT⟩‖ < 1 := by
    change ‖(fun i ↦ x 0 i/cap i)-0‖ < 1
    apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
    intro i
    change ‖x 0 i/cap i-0‖ < 1
    rw [sub_zero,Real.norm_eq_abs,abs_div,abs_of_pos (hcap i)]
    exact (div_lt_one (hcap i)).mpr (hx0 i)
  have hc := ReceiptTiming.close_first_exit hT X Z hstart (fun t ht ↦ by
    have hp : ∀ s ∈ Icc 0 (t : ℝ),∀ i,|x s i| ≤ cap i := by
      intro s hs i
      let s' : HorizonTime T := ⟨s,hs.1,hs.2.trans t.property.2⟩
      have hn := (norm_le_pi_norm (X s'-Z s') i).trans (ht s' hs.2)
      change ‖x s i/cap i-0‖ ≤ 1 at hn
      rw [sub_zero,Real.norm_eq_abs,abs_div,abs_of_pos (hcap i)] at hn
      exact (div_le_one (hcap i)).mp hn
    have he := hstop t t.property hp
    apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
    intro i
    change ‖x t i/cap i-0‖ < 1
    rw [sub_zero,Real.norm_eq_abs,abs_div,abs_of_pos (hcap i)]
    apply (div_lt_one (hcap i)).mpr
    calc
      |x t i| ≤ |x t i-v t i|+|v t i| := by
        simpa only [sub_add_cancel] using abs_add_le (x t i-v t i) (v t i)
      _ ≤ δ i+B i := add_le_add (he i) (hv t t.property i)
      _ < cap i := by linarith [hstrict i])
  have hall : ∀ t ∈ Icc 0 T,∀ i,|x t i| < cap i := by
    intro t ht i
    let t' : HorizonTime T := ⟨t,ht⟩
    have hn := (norm_le_pi_norm (X t'-Z t') i).trans_lt (hc t')
    change ‖x t i/cap i-0‖ < 1 at hn
    rw [sub_zero,Real.norm_eq_abs,abs_div,abs_of_pos (hcap i)] at hn
    exact (div_lt_one (hcap i)).mp hn
  exact ⟨hall,fun t ht ↦ hstop t ht (fun s hs i ↦
    (hall s ⟨hs.1,hs.2.trans ht.2⟩ i).le)⟩

end
end MindFormal.A617Judgment.SupportLearning
