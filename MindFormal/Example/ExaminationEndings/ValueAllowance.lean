import MindFormal.Example.ExaminationEndings.Retention
set_option linter.style.header false
set_option linter.style.whitespace false

/-! The complete value equation's discrepancy from its held-presence
reference. The presence derivative, live delivery and both value banks
remain in the actual equation; this is a paid comparison only. -/
namespace MindFormal.ExaminationEndings.EndingCandidate
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

theorem value_drift_error {s : MindState (Fin 1) 2 Unit Unit}
    (hs : InCorridorBox endingStart.val (10001/10000) (10001/10000) 1 20 s)
    (hr : |mindTrace s 0 ()-1| ≤ 1/1000000)
    (u q : Fin 1 → ℝ) (hu : u 0 ∈ Icc (1/10:ℝ) (1/2+small)) :
    |assembledDrift mind.drift u q s (.inr (.inr (.inl (0,0,()))))-
      (1/10:ℝ)*(u 0-mindValue s 0 0 ())| ≤ 1/100000 := by
  let p := mindTrace s 0 ()
  let x := mindActivity s 0
  let v := mindValue s 0 0 ()
  have hp := hs.2.1 0 ()
  have hpd : |small*(x-p)| ≤ 1/10000000 := by
    rw [abs_mul, abs_of_pos small_pos]
    have he : |x-p| ≤ 10001/10000 := abs_le.mpr ⟨by linarith [hs.1 0], by linarith [hs.1 0]⟩
    norm_num [small]
    nlinarith
  have hp1 : |p+1| ≤ 3 := by
    rw [abs_of_nonneg (by dsimp [p]; linarith [hp.1])]
    dsimp [p]
    linarith [hp.2]
  have hcoef : |p*(small*(x-p))-p^2+1| ≤ 4/1000000 := by
    have ha := abs_add_le (p*(small*(x-p))) (-(p-1)*(p+1))
    have heq : p*(small*(x-p))-p^2+1 = p*(small*(x-p))+(-(p-1)*(p+1)) := by ring
    rw [heq]
    have hpp : 0 ≤ p := hp.1
    simp only [abs_mul, abs_neg, abs_of_nonneg hpp] at ha
    have h1 := mul_le_mul hp.2 hpd (abs_nonneg _)
      (by norm_num : (0:ℝ) ≤ 10001/10000)
    rw [abs_mul] at h1
    have h2 := mul_le_mul hr hp1 (abs_nonneg _)
      (by norm_num : (0:ℝ) ≤ 1/1000000)
    linarith
  have hpu : |(p-1)*u 0| ≤ 1/1000000 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ u 0 by linarith [hu.1])]
    have he := mul_le_mul hr hu.2 (by linarith [hu.1])
      (by norm_num : (0:ℝ) ≤ 1/1000000)
    norm_num [small] at he
    linarith
  have hv := box_values hs 0
  have hcv := mul_le_mul hcoef hv (abs_nonneg _)
    (by norm_num : (0:ℝ) ≤ 4/1000000)
  have hcv' : |(p*(small*(x-p))-p^2+1)*v| ≤ (4/1000000:ℝ)*21 := by
    simpa only [abs_mul] using hcv
  have hsum := abs_add_le ((p-1)*u 0) ((p*(small*(x-p))-p^2+1)*v)
  change |mind.presence (mindTrace s 0)*mind.η 0*
    mind.response (assembledResidual mind.drift u s ()) 0-(1/10:ℝ)*(u 0-v)| ≤ _
  rw [presence, response, residual u s hp.1 0]
  have he : mind.η 0 = 1/10 := by
    norm_num [mind, endingMind, endingData, RationalMind.toInstance]
  rw [he]
  change |p*(1/10)*(u 0+(small*(x-p)-p)*v)-(1/10)*(u 0-v)| ≤ _
  have hid : p*(1/10)*(u 0+(small*(x-p)-p)*v)-(1/10)*(u 0-v) =
      (1/10)*((p-1)*u 0+(p*(small*(x-p))-p^2+1)*v) := by ring
  rw [hid, abs_mul]
  norm_num
  nlinarith

def referenceValue (early : Bool) (t : ℝ) : ℝ :=
  expConv (1/10) 1 (offeredDelivery early) t

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A quantitative full III comparison on the original history. Its
error pays the actual D4 motion, full residual and actual act consequence. -/
theorem value_near_reference
    (P : EquationGround Ω Unit) (hP : CompletedEquationGround P)
    (early : Bool) (ω : Ω)
    (hω : (experiment P hP early).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ∈ Icc (0:ℝ) 3,
      InCorridorBox endingStart.val (10001/10000) (10001/10000) 1 20
        (((experiment P hP early).supportHistory ω).state t) ∧
      ∀ c, |((experiment P hP early).supportHistory ω).driver t.toNNReal c| < small)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 3) :
    |mindValue (((experiment P hP early).supportHistory ω).state t) 0 0 ()-
      referenceValue early t| ≤ 1/10000 := by
  let E := experiment P hP early
  let G := E.supportHistory ω
  let c : CoordinateIndex (Fin 1) 2 Unit Unit := .inr (.inr (.inl (0,0,())))
  let v := fun s ↦ mindValue (G.state s) 0 0 ()
  let ξ := fun s : ℝ ↦ G.driver s.toNNReal c
  let D := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c
  let T := fun s ↦ v s+10*D s
  have hv : Continuous v := (continuous_apply _).comp G.state.continuous
  have hξ : Continuous ξ := (continuous_apply _).comp
    (G.driver.continuous.comp (by fun_prop))
  have hT : IntervalIntegrable T volume 0 t :=
    (hv.intervalIntegrable _ _).add
      ((physicalGlobal_drift_coordinate_integrable G c le_rfl ht.1).const_mul 10)
  have hi := damped_history (by norm_num : (0:ℝ)<1/10) ht.1 v ξ T
    hv.continuousOn hξ.continuousOn (by simp [ξ, G.driver_zero]) hT
    (fun a s ha has _ ↦ by
      have he := physicalGlobal_increment G c rfl ha has
      change v s-v a = (∫ z in a..s, D z)+(ξ s-ξ a) at he
      rw [he]
      congr 2
      funext z
      dsimp only [T]
      ring)
  have hv0 : v 0 = 1 := by
    dsimp only [v]
    rw [physicalGlobal_state_zero]
    rfl
  rw [hv0] at hi
  have hξi : IntervalIntegrable ξ volume 0 t := hξ.intervalIntegrable _ _
  have hbound (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      |(T s-ξ s)-offeredDelivery early s| ≤ 1/9000 := by
    have hs3 : s ∈ Icc (0:ℝ) 3 := ⟨hs.1, hs.2.trans ht.2⟩
    have hu := (box P hP early).input_mem hω (mem_univ ω) hs3
    have hd := value_drift_error (hb s hs3).1
      (trace_near_one P hP early ω hb hs3) (G.input s) (G.pulse s) hu
    have hin := ending_input_error rate_pos rate_pos small_pos small_pos noise_pos
      P hP early ω hω hs.1
    have hnoise := (hb s hs3).2 c
    change |D s-(1/10:ℝ)*(G.input s 0-v s)| ≤ _ at hd
    change |G.input s 0-offeredDelivery early s| ≤ small at hin
    have heq : T s-ξ s-offeredDelivery early s =
        10*(D s-(1/10)*(G.input s 0-v s))+
          (G.input s 0-offeredDelivery early s)-ξ s := by dsimp [T]; ring
    rw [heq]
    have hsum := abs_add_le (10*(D s-(1/10)*(G.input s 0-v s)))
      (G.input s 0-offeredDelivery early s)
    have hsub := abs_sub (10*(D s-(1/10)*(G.input s 0-v s))+
      (G.input s 0-offeredDelivery early s)) (ξ s)
    rw [abs_mul] at hsum
    change |ξ s| < small at hnoise
    norm_num [small] at hin hnoise
    norm_num at hsum
    nlinarith [abs_le.mp hd |>.1, abs_le.mp hd |>.2]
  have hc := expConv_sub_le (by norm_num : (0:ℝ)<1/10) ht.1
    (hT.sub hξi) ((offeredDelivery_continuous early).intervalIntegrable _ _)
    (by norm_num : |(1:ℝ)-1| ≤ 0)
  have hi' : (∫ s in (0:ℝ)..t, Real.exp (-(1/10:ℝ)*(t-s))*
      |(T s-ξ s)-offeredDelivery early s|) ≤ (1/9000:ℝ)*t := by
    calc
      _ ≤ ∫ _s in (0:ℝ)..t, (1/9000:ℝ) := by
        apply intervalIntegral.integral_mono_on ht.1
        · exact ((hT.sub hξi).sub
            ((offeredDelivery_continuous early).intervalIntegrable _ _)).abs.continuousOn_mul
              (by fun_prop)
        · exact intervalIntegrable_const
        · intro s hs
          have he := Real.exp_le_one_iff.mpr (show -(1/10:ℝ)*(t-s) ≤ 0 by linarith [hs.2])
          nlinarith [hbound s hs, Real.exp_pos (-(1/10:ℝ)*(t-s)),
            abs_nonneg ((T s-ξ s)-offeredDelivery early s)]
      _ = _ := by simp; ring
  change |v t-referenceValue early t| ≤ _
  rw [hi]
  change |expConv (1/10) 1 (fun s ↦ T s-ξ s) t+ξ t-
    expConv (1/10) 1 (offeredDelivery early) t| ≤ _
  have he := abs_add_le (expConv (1/10) 1 (fun s ↦ T s-ξ s) t-
    expConv (1/10) 1 (offeredDelivery early) t) (ξ t)
  have hnoise := (hb t ht).2 c
  change |ξ t| < small at hnoise
  have hid : expConv (1/10) 1 (fun s ↦ T s-ξ s) t+ξ t-
      expConv (1/10) 1 (offeredDelivery early) t =
      (expConv (1/10) 1 (fun s ↦ T s-ξ s) t-
        expConv (1/10) 1 (offeredDelivery early) t)+ξ t := by ring
  rw [hid]
  norm_num [small] at hnoise
  nlinarith [ht.2]

end
end MindFormal.ExaminationEndings.EndingCandidate
