import MindFormal.Tools.A641Awareness.ScalarEnclosure
import MindFormal.Tools.ScalarOU

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Integrability of the full target follows from the actual scalar
drift equation and continuous activity; it need not be imposed separately. -/
theorem scalar_target_integrable {H ν : ℝ} (hH : 0≤H)
    (x w : C(HorizonTime H,ℝ)) (T f : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hν : ν≠0)
    (he : ∀ t : HorizonTime H,f t=ν*(T t-x t)) :
    IntervalIntegrable T volume 0 H := by
  have hi := (hx.integrable.const_mul ν⁻¹).add
    ((x.IccExtend hH).continuous.intervalIntegrable 0 H)
  apply hi.congr
  rw [uIoc_of_le hH]
  intro s hs
  have hs' : s∈Icc 0 H := ⟨hs.1.le,hs.2⟩
  have hh := he ⟨s,hs'⟩
  simp only [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem hH x hs']
  dsimp only at hh
  rw [hh]
  field_simp
  ring

/-- The full nonnegative target history is paid once in its convolution.
The additional upper path is a zero-start, zero-target reflected OU driven
by the identical original innovation. No floor term is discarded. -/
theorem scalar_reflection_allowance {H : ℝ} (hH : 0≤H) (ν : ℝ≥0) (hν : 0<ν)
    (x w : C(HorizonTime H,ℝ)) (T f : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f)
    (hf : ∀ t : HorizonTime H,f t=(ν:ℝ)*(T t-x t))
    (hT : IntervalIntegrable T volume 0 H) (hT0 : ∀ t∈Icc 0 H,0≤T t) :
    ∀ t,x t ≤ expConv ν (x ⟨0,le_rfl,hH⟩) T t + scalarOU hH ν 0 0 w t := by
  obtain ⟨m,hm,hd⟩ := reference_dynamics hH (show (0:ℝ)<ν from hν)
    (hx.nonnegative _) T hT hT0
  let z := scalarOU hH ν 0 0 w
  have hz := scalarOU_dynamics hH ν 0 le_rfl w
  have hmi : m ⟨0,le_rfl,hH⟩=x ⟨0,le_rfl,hH⟩ := by rw [hm,expConv_zero]
  have hz0 : z ⟨0,le_rfl,hH⟩=0 := scalarOU_initial hH ν 0 le_rfl w
  let j : ℝ → ℝ := fun s ↦ (ν:ℝ)*(T s-expConv ν (x ⟨0,le_rfl,hH⟩) T s)+
    (ν:ℝ)*(0-z.IccExtend hH s)
  have hj : IntervalIntegrable j volume 0 H := by
    exact hd.integrable.add hz.integrable
  obtain ⟨kz,_,hmz,_,hez⟩ := hz.regulator
  have hem' (t) : m t=m ⟨0,le_rfl,hH⟩+
      (∫ s in (0:ℝ)..(t:ℝ),(ν:ℝ)*(T s-expConv ν (x ⟨0,le_rfl,hH⟩) T s)) := by
    -- The reference construction uses the zero regulator.
    rw [hm,hm,expConv_zero]
    have hh := (expConv_integral (ν:=(ν:ℝ))
      (x₀:=x ⟨0,le_rfl,hH⟩) hH hT).2 0 t le_rfl t.property.1 t.property.2
    simpa only [expConv_zero] using (sub_eq_iff_eq_add'.mp hh)
  have hu : ∃ k : C(HorizonTime H,ℝ),Monotone k ∧ ∀ t,
      (m+z) t=(m+z) ⟨0,le_rfl,hH⟩+(∫ s in (0:ℝ)..(t:ℝ),j s)+
        (w t-w ⟨0,le_rfl,hH⟩)+k t := by
    refine ⟨kz,hmz,fun t ↦ ?_⟩
    have hsub : uIcc (0:ℝ) (t:ℝ) ⊆ uIcc 0 H := by
      rw [uIcc_of_le t.property.1,uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl t.property.2
    have hjt := hd.integrable.mono_set hsub
    have hzt := hz.integrable.mono_set hsub
    have hezt := hez t
    change z t=z ⟨0,le_rfl,hH⟩+
      (∫ s in (0:ℝ)..(t:ℝ),(ν:ℝ)*(0-z.IccExtend hH s))+
        (w t-w ⟨0,le_rfl,hH⟩)+kz t at hezt
    have heji : (∫ s in (0:ℝ)..(t:ℝ),j s)=
        (∫ s in (0:ℝ)..(t:ℝ),(ν:ℝ)*(T s-expConv ν (x ⟨0,le_rfl,hH⟩) T s))+
        (∫ s in (0:ℝ)..(t:ℝ),(ν:ℝ)*(0-z.IccExtend hH s)) := by
      exact intervalIntegral.integral_add hjt hzt
    rw [heji]
    change m t+z t=m _+z _+_+_+_
    linarith [hem' t,hezt]
  intro t
  have hh := scalar_dissipative_upper_comparison hH x (m+z) w w f j hx hj
    (fun s ↦ add_nonneg (hd.nonnegative s) (hz.nonnegative s)) hu t (δ:=0) le_rfl
    (by change x _-(m _+z _)≤0;rw [hmi,hz0];simp)
    (by intro s _;simp)
    (by
      intro s _ hs
      rw [hf]
      change (ν:ℝ)*(T s-x s)≤(ν:ℝ)*(T s-expConv ν (x ⟨0,le_rfl,hH⟩) T s)+(ν:ℝ)*(0-z.IccExtend hH s)
      have hze : z.IccExtend hH (s:ℝ)=z s := Set.IccExtend_val hH z s
      rw [hze,← hm]
      change m s+z s≤x s at hs
      nlinarith [ν.coe_nonneg])
  change x t-(m t+z t)≤2*0 at hh
  rw [hm] at hh
  linarith

end
end MindFormal.A641Awareness
