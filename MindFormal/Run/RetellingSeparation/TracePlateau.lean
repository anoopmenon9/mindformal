import MindFormal.Run.SupportHistory
set_option linter.style.header false

/-! A small positive D4 rate keeps the actual moving trace near its start.
This uses the complete reflected run and its derived activity bound. -/
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem trace_displacement {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) {t X R L : ℝ} (ht : 0 ≤ t)
    (hXR : X ≤ R) (hL : 0 ≤ L)
    (hr0 : ∀ i l, G.r 0 i l ≤ R)
    (hx : ∀ s ∈ Icc 0 t, ∀ i, G.x s i ≤ X)
    (hrate : ∀ l, G.data.rate l ≤ L) (i : Fin N) (l : Λ) :
    |G.r t i l-G.r 0 i l| ≤ L*R*t := by
  have htrace (s : ℝ) (hs : s ∈ Icc 0 t) :
      0 ≤ G.r s i l ∧ G.r s i l ≤ R :=
    ⟨(G.realPath s).property.2 i l,
      G.trace_le hs.1 hXR hr0 (fun u hu j ↦ hx u ⟨hu.1,hu.2.trans hs.2⟩ j) i l⟩
  have hinc := physicalGlobal_increment G (.inr (.inr (.inr (i,l)))) rfl le_rfl ht
  have hz (u : ℝ≥0) : G.driver u (.inr (.inr (.inr (i,l)))) = 0 := G.driver_trace u i l
  rw [hz, hz] at hinc
  change G.r t i l-G.r 0 i l = _ at hinc
  simp only [sub_self,add_zero] at hinc
  rw [hinc]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (C := L*R) (f := fun s ↦
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inr (i,l)))))
      (by
        intro s hs
        rw [uIoc_of_le ht] at hs
        have hr := htrace s ⟨hs.1.le,hs.2⟩
        have hx0 := (G.realPath s).property.1 i
        change 0 ≤ G.x s i at hx0
        have hx1 := (hx s ⟨hs.1.le,hs.2⟩ i).trans hXR
        change |G.data.rate l*(G.x s i-G.r s i l)| ≤ L*R
        rw [abs_mul,abs_of_nonneg (G.rate_nonneg l)]
        exact mul_le_mul (hrate l) (abs_le.mpr ⟨by linarith,by linarith⟩)
          (abs_nonneg _) hL)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht] using hb

end
end MindFormal.RetellingSeparation
