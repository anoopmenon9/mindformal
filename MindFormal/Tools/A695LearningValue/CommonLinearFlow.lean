import MindFormal.Tools.A695LearningValue.IntegralBarrier

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped BigOperators

theorem decay_from_increment {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (f : ℝ → ℝ) (hc : Continuous f)
    (inc : ∀ s ∈ Icc 0 t, f t - f s = ∫ z in s..t, -k * f z) :
    f t=f 0*Real.exp (-k*t) := by
  let m := fun z : ℝ ↦ f 0*Real.exp (-k*z)
  have hm : Continuous m := by dsimp [m]; fun_prop
  have hd (z : ℝ) : HasDerivAt m (-k*m z) z := by
    convert ((((hasDerivAt_id z).const_mul (-k)).exp).const_mul (f 0)) using 1
    · rfl
    · dsimp [m]
      ring
  have hcD : Continuous (fun z ↦ -k*f z) := continuous_const.mul hc
  have hmD : Continuous (fun z ↦ -k*m z) := continuous_const.mul hm
  have hi (s : ℝ) (hs : s ∈ Icc 0 t) :
      (f t-m t)-(f s-m s)=∫ z in s..t, (-k*f z)-(-k*m z) := by
    rw [intervalIntegral.integral_sub (hcD.intervalIntegrable _ _) (hmD.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hd z)
      (hmD.intervalIntegrable _ _),← inc s hs]
    ring
  have hu := integral_upper_from (K := 0) ht (fun z ↦ f z-m z)
    (fun z ↦ (-k*f z)-(-k*m z)) (hc.sub hm)
    ((hcD.sub hmD).intervalIntegrable _ _) hi (by simp [m]) (by
      intro s _ hs
      nlinarith [mul_nonneg hk hs.le])
  have hl := integral_lower_from (K := 0) ht (fun z ↦ f z-m z)
    (fun z ↦ (-k*f z)-(-k*m z)) (hc.sub hm)
    ((hcD.sub hmD).intervalIntegrable _ _) hi (by simp [m]) (by
      intro s _ hs
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hk hs.le])
  change f t-m t ≤ 0 at hu
  change 0 ≤ f t-m t at hl
  change f t=m t
  linarith

/-- A common linear drift translates every component equally. The sum
decays exponentially; component differences retain their entering offsets. -/
theorem common_linear_flow {C : Type*} [Fintype C] [Nonempty C]
    (f : C → ℝ → ℝ) (hc : ∀ i, Continuous (f i)) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t)
    (inc : ∀ i s, s ∈ Icc 0 t → f i t - f i s = ∫ z in s..t, -a * ∑ j, f j z)
    (i : C) :
    f i t=f i 0+((∑ j,f j 0)/(Fintype.card C:ℝ))*
      (Real.exp (-((Fintype.card C:ℝ)*a)*t)-1) := by
  let S := fun z : ℝ ↦ ∑ j,f j z
  have hS : Continuous S := continuous_finsetSum _ (fun j _ ↦ hc j)
  have hsum (s : ℝ) (hs : s ∈ Icc 0 t) :
      S t-S s=(Fintype.card C:ℝ)*(∫ z in s..t, -a*S z) := by
    calc
      _ = ∑ j,(f j t-f j s) := by simp only [Finset.sum_sub_distrib,S]
      _ = ∑ _j : C,∫ z in s..t, -a*S z := Finset.sum_congr rfl (fun j _ ↦ inc j s hs)
      _ = _ := by simp
  have hsumInc (s : ℝ) (hs : s ∈ Icc 0 t) :
      S t-S s=∫ z in s..t, -((Fintype.card C:ℝ)*a)*S z := by
    rw [hsum s hs,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z _
    ring
  have he := decay_from_increment ht (mul_nonneg (Nat.cast_nonneg _) ha) S hS hsumInc
  have hi := inc i 0 ⟨le_rfl,ht⟩
  have hs := hsum 0 ⟨le_rfl,ht⟩
  have hN : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change f i t=f i 0+(S 0/(Fintype.card C:ℝ))*
    (Real.exp (-((Fintype.card C:ℝ)*a)*t)-1)
  change f i t-f i 0=∫ z in (0:ℝ)..t, -a*S z at hi
  have hprod : (f i t-f i 0)*(Fintype.card C:ℝ)=
      S 0*(Real.exp (-((Fintype.card C:ℝ)*a)*t)-1) := by
    calc
      _ = (Fintype.card C:ℝ)*(∫ z in (0:ℝ)..t, -a*S z) := by rw [hi]; ring
      _ = S t-S 0 := hs.symm
      _ = _ := by rw [he]; ring
  have hfinal := (eq_div_iff hN).mpr hprod
  calc
    _ = f i 0+(f i t-f i 0) := by ring
    _ = _ := by rw [hfinal]; ring

end
end MindFormal.A695LearningValue
