import MindFormal.Example.A695LearningValue.LearningUniform

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped BigOperators NNReal

variable {N : ℕ}

theorem relation_dose_loss (P : Parameters) (D : Display N) {t : ℝ}
    (ht : 0 ≤ t) (i j : Fin N) :
    mindRelation ((reference P D).state t) i j =
      (∫ s in (0 : ℝ)..t,dose P D i j s)-(∫ s in (0 : ℝ)..t,loss P D i j s) := by
  have h := D.program.reference_equation (mind N P 1)
    (admission N P (by norm_num)) (start N) t ht (.inl (i,j))
  change mindRelation ((reference P D).state t) i j=0+_+0 at h
  simp only [zero_add,add_zero] at h
  change mindRelation ((reference P D).state t) i j=
    ∫ s in (0 : ℝ)..t,assembledDrift (reference P D).data ((reference P D).input s)
      ((reference P D).pulse s) ((reference P D).state s) (.inl (i,j)) at h
  rw [h,← intervalIntegral.integral_sub (dose_integrable P D i j le_rfl ht)
    ((loss_continuous P D i j).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr_Ioo_of_le ht
  intro s hs
  linarith [dose_identity P D i j hs.1.le]

theorem loss_integral_mass (P : Parameters) (D : Display N)
    {a t K : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hK : 0 ≤ K) (hhalf : N * K ≤ 1 / 2)
    (hu : ∀ s ∈ Ioc a t, D.input s = 0)
    (hw : ∀ s ∈ Icc 0 t, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) (i j : Fin N) :
    |∫ s in (0 : ℝ)..t,loss P D i j s| ≤ P.m*K*(N+1)*(a+2) := by
  have ht := ha.trans hat
  have hx (l : Fin N) : Continuous (fun s ↦ mindActivity ((reference P D).state s) l) :=
    (continuous_apply _).comp (reference P D).state.continuous
  have hxs : Continuous (fun s ↦ ∑ l,mindActivity ((reference P D).state s) l) :=
    continuous_finsetSum _ fun l _ ↦ hx l
  have hmass (l : Fin N) := reference_activity_mass P D ha hat hK hhalf hu
    (fun s hs ↦ hw s ⟨ha.trans hs.1,hs.2⟩) l
  have hs : (∑ l,∫ s in (0 : ℝ)..t,mindActivity ((reference P D).state s) l) ≤
      N*(a+2) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ hmass l)
    simpa [mul_add] using hh
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht
    ((loss_continuous P D i j).abs.intervalIntegrable 0 t)
    (((hxs.add (hx i)).const_mul (P.m*K)).intervalIntegrable 0 t)
    (fun s hs' ↦ loss_bound_mass P D hs'.1 hK (hw s hs') i j)
  simp only [Pi.add_apply] at hi
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hxs.intervalIntegrable 0 t) ((hx i).intervalIntegrable 0 t),
    intervalIntegral.integral_finsetSum (fun l _ ↦ (hx l).intervalIntegrable 0 t)] at hi
  have hb := mul_le_mul_of_nonneg_left (add_le_add hs (hmass i))
    (mul_nonneg P.m_pos.le hK)
  exact (intervalIntegral.abs_integral_le_integral_abs ht).trans (hi.trans (by nlinarith))

theorem dose_integral_mass (P : Parameters) (D : Display N)
    {a t K : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hK : 0 ≤ K) (hhalf : N * K ≤ 1 / 2)
    (hu : ∀ s ∈ Ioc a t, D.input s = 0)
    (hw : ∀ s ∈ Icc 0 t, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) (i j : Fin N) :
    |(∫ s in (0 : ℝ)..t,dose P D i j s)-P.m*coefficient P D i j t| ≤
      P.m*(N^2*K+P.m^2)*(3*a+2) := by
  have ht := ha.trans hat
  have hm0 := P.m_pos
  have hx : Continuous (fun s ↦ mindActivity ((reference P D).state s) i) :=
    (continuous_apply _).comp (reference P D).state.continuous
  have huI := input_integrable D i 0 t
  have hxI : IntervalIntegrable (fun s ↦ mindActivity ((reference P D).state s) i)
      volume 0 t := hx.intervalIntegrable 0 t
  have hrI : IntervalIntegrable (baseR D j) volume 0 t :=
    (baseR_continuousOn D j ht).intervalIntegrable_of_Icc ht
  have hd := dose_integrable P D i j le_rfl ht
  have hc := (coefficient_integrable P D i j ht).const_mul P.m
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht (hd.sub hc).abs
    (((huI.add hxI).add hrI).const_mul (P.m*(N^2*K+P.m^2))) (by
      intro s hs
      exact dose_bound_mass P D hs.1 hK
        (fun u h ↦ hw u ⟨h.1,h.2.trans hs.2⟩) i j)
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun s ↦ dose P D i j s-
      P.m*(baseR D j s*((1-P.β)*D.input s i+P.β*baseX D i s))) ht
  rw [intervalIntegral.integral_sub hd hc,intervalIntegral.integral_const_mul] at habs
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (huI.add hxI) hrI,
    intervalIntegral.integral_add huI hxI] at hi
  have h1 := input_mass D ha hat hu i
  have h2 := reference_activity_mass P D ha hat hK hhalf hu
    (fun s hs ↦ hw s ⟨ha.trans hs.1,hs.2⟩) i
  have h3 := (base_mass D ht j).trans (baseTarget_mass D ha hat hu j)
  have hb := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h1 h2) h3)
    (by positivity : 0 ≤ P.m*((N : ℝ)^2*K+P.m^2))
  exact habs.trans (hi.trans (by nlinarith))

/-- The integrated error depends on the training duration, independently
of the subsequent blank. Both native writers are charged in this bound. -/
theorem uniform_error (P : Parameters) (D : Display N)
    {a t K : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hK : 0 ≤ K) (hhalf : N * K ≤ 1 / 2)
    (hu : ∀ s ∈ Ioc a t, D.input s = 0)
    (hw : ∀ s ∈ Icc 0 t, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K) (i j : Fin N) :
    |mindRelation ((reference P D).state t) i j-P.m*coefficient P D i j t| ≤
      P.m*(K*(N+1)*(a+2)+(N^2*K+P.m^2)*(3*a+2)) := by
  rw [relation_dose_loss P D (ha.trans hat) i j]
  have he : (∫ s in (0 : ℝ)..t,dose P D i j s)-
      (∫ s in (0 : ℝ)..t,loss P D i j s)-P.m*coefficient P D i j t =
      ((∫ s in (0 : ℝ)..t,dose P D i j s)-P.m*coefficient P D i j t)-
        (∫ s in (0 : ℝ)..t,loss P D i j s) := by ring
  rw [he]
  have hh := (abs_sub _ _).trans (add_le_add
    (dose_integral_mass P D ha hat hK hhalf hu hw i j)
    (loss_integral_mass P D ha hat hK hhalf hu hw i j))
  nlinarith

end
end MindFormal.A695LearningValue.LearningLeading
