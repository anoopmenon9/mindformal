import MindFormal.Example.A617Market.Prepared.Estimates

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

theorem reference_operator_difference (K : ℝ) (s : MindState Content 2 Unit Unit)
    (t : ℝ) (i : Content) (d : Fin 2) :
    rate d*referencePresence i*(Acquired.comparisonDelivery K t d-(2/5)*mindValue s a d ())-
      rate d*referencePresence i*(Acquired.comparisonDelivery K t d-
        (2/5)*mindValue (reference K t) a d ())=
    -(rate d*referencePresence i*(2/5))*(mindValue s i d ()-
      mindValue (reference K t) i d ()) := by
  by_cases hi : i=a
  · subst i
    ring
  · simp [referencePresence,hi]

theorem RecordedPath.value_estimate {ε K b T : ℝ} (R : RecordedPath ε K)
    (hε : 0 < ε) (hε1 : ε ≤ 1/100) (hb : 0 ≤ b)
    (hK : 0 ≤ K) (hK1 : K ≤ 1) (hT : T ∈ Icc 0 (10:ℝ))
    (box : StopBounds R T) (noise : NoiseBound R b)
    (he : presenceError ε b ≤ 1/1000)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Content) (d : Fin 2) :
    |mindValue (R.state t) i d ()-mindValue (reference K t) i d ()| ≤ valueError ε b := by
  let c : Coord := .inr (.inr (.inl (i,d,())))
  let e := fun s ↦ mindValue (R.state s) i d ()-mindValue (reference K s) i d ()
  let w := fun s ↦ R.noise s c
  let g := fun s ↦ rate d*referencePresence i*(Acquired.comparisonDelivery K s d-
    (2/5)*mindValue (R.state s) a d ())
  let g₀ := fun s ↦ rate d*referencePresence i*(Acquired.comparisonDelivery K s d-
    (2/5)*mindValue (reference K s) a d ())
  let f := fun s ↦ R.drift s c-g s
  let ν := rate d*referencePresence i*(2/5)
  have hn : 0 ≤ ν := mul_nonneg (mul_nonneg (rate_bounds d).1
    (referencePresence_bounds i).1) (by norm_num)
  have hn2 : ν ≤ 2 := by
    dsimp only [ν]
    have hh := mul_le_mul (rate_bounds d).2 (referencePresence_bounds i).2
      (referencePresence_bounds i).1 (by norm_num : (0:ℝ) ≤ 2)
    linarith
  have hg : Continuous g :=
    (continuous_const.sub (((continuous_apply (.inr (.inr (.inl (a,d,()))))).comp
      R.state_continuous).const_mul (2/5))).const_mul (rate d*referencePresence i)
  have hg₀ : Continuous g₀ :=
    (continuous_const.sub (((continuous_apply (.inr (.inr (.inl (a,d,()))))).comp
      (reference_continuous K)).const_mul (2/5))).const_mul (rate d*referencePresence i)
  have hti : t ∈ Icc 0 (11:ℝ) := ⟨ht.1,by linarith [ht.2,hT.2]⟩
  have hf : IntervalIntegrable f volume 0 t :=
    (R.coordinate_integrable c hti).sub (hg.intervalIntegrable 0 t)
  have hec : Continuous e := ((continuous_apply c).comp R.state_continuous).sub
    ((continuous_apply c).comp (reference_continuous K))
  have hwc : Continuous w := (continuous_apply c).comp R.noise_continuous
  have he0 : e 0=0 := by dsimp only [e]; rw [R.state_zero,reference_zero,sub_self]
  have hw0 : w 0=0 := by dsimp only [w]; rw [R.noise_zero]; rfl
  have heq : ∀ u ∈ Icc 0 t,e u-e 0=
      (∫ s in (0:ℝ)..u,-ν*e s+f s)+(w u-w 0) := by
    intro u hu
    have hui : u ∈ Icc 0 (11:ℝ) := ⟨hu.1,hu.2.trans hti.2⟩
    have hactual := R.coordinate_equation c rfl hui
    have href := reference_value_equation K i d u
    have hid : (∫ s in (0:ℝ)..u,-ν*e s+f s)=
        (∫ s in (0:ℝ)..u,R.drift s c)-(∫ s in (0:ℝ)..u,g₀ s) := by
      rw [← intervalIntegral.integral_sub (R.coordinate_integrable c hui) (hg₀.intervalIntegrable 0 u)]
      apply intervalIntegral.integral_congr
      intro s _
      have hh := reference_operator_difference K (R.state s) s i d
      change g s-g₀ s= -ν*e s at hh
      dsimp only [f]
      linarith
    rw [hid,he0,hw0,sub_zero,sub_zero]
    dsimp only [e,w]
    change R.state u c=initial.val c+(∫ s in (0:ℝ)..u,R.drift s c)+R.noise u c at hactual
    change (reference K u) c=initial.val c+(∫ s in (0:ℝ)..u,g₀ s) at href
    change R.state u c-(reference K u) c=_
    linarith
  have hforce : ∀ u ∈ Ioo 0 t,|f u| ≤ 34*presenceError ε b := by
    intro u hu
    have huT : u ∈ Icc 0 T := ⟨hu.1.le,hu.2.le.trans ht.2⟩
    have hu10 : u ∈ Icc 0 (10:ℝ) := ⟨hu.1.le,huT.2.trans hT.2⟩
    dsimp only [f,g,c]
    rw [R.drift_factored hε hu10,valueCoefficient_eq,
      ← R.delivery_fixed ⟨hu.1,hu10.2⟩]
    exact value_residual_bound (by dsimp only [presenceError]; positivity) he
      _ _ (fun d ↦ abs_le.mpr ⟨by linarith [(R.delivery_bounds hK hK1 u d).1],
        (R.delivery_bounds hK hK1 u d).2⟩)
      (fun j ↦ R.activity_estimate hε hε1 hb hK hK1 hT box noise huT j)
      (fun j ↦ R.trace_estimate hε hε1 hb hK hK1 hT box noise huT j)
      (box.value u huT) i d
  have hh := stable_integral_bound ht.1 hn (by dsimp only [presenceError]; positivity) hb
    e w f hec.continuousOn hwc.continuousOn hf (by rw [he0,hw0]) heq hforce
    (fun u hu ↦ noise u ⟨hu.1,hu.2.trans (ht.2.trans hT.2)⟩ c)
  change |e t| ≤ _
  apply hh.trans
  have hμ : 0 ≤ presenceError ε b := by dsimp only [presenceError]; positivity
  have ht10 : t ≤ 10 := ht.2.trans hT.2
  have hprod := mul_le_mul ht10 (show 34*presenceError ε b+ν*b ≤
    34*presenceError ε b+2*b by nlinarith) (by positivity : 0 ≤ 34*presenceError ε b+ν*b)
      (by norm_num : (0:ℝ) ≤ 10)
  dsimp only [valueError,presenceError] at *
  nlinarith

end
end MindFormal.A617Market.Prepared
