import MindFormal.Example.A641Practice.PreparationPrimitives
import MindFormal.Example.TaskPreparations.Bounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem presence_eq (ε noise : ℝ) (r : Unit → ℝ) :
    (mind ε noise).drift.presence r=ε*Saturation.ratio (r ()) := rfl

theorem derivative_eq (ε noise : ℝ) (r : Unit → ℝ) (hr : 0≤ r) :
    (mind ε noise).drift.presenceDerivative r ()=ε/(1+r ())^2 := by
  change canonicalPresenceGradient (mind ε noise).presence r ()=_
  rw [show (mind ε noise).presence=presence ε from rfl]
  unfold canonicalPresenceGradient
  rw [presence_fderiv ε r hr,PageFamily.presence_fderiv true r hr]
  simp [div_eq_mul_inv]

theorem presence_bounds {ε : ℝ} (hε : 0≤ε) (noise : ℝ) (r : Unit → ℝ) (hr : 0≤ r) :
    (mind ε noise).drift.presence r∈Icc (0:ℝ) ε := by
  rw [presence_eq]
  have h := Saturation.ratio_bounds (hr ())
  exact ⟨mul_nonneg hε h.1,by nlinarith [mul_le_mul_of_nonneg_left h.2.le hε]⟩

theorem derivative_bounds {ε : ℝ} (hε : 0≤ε) (noise : ℝ) (r : Unit → ℝ) (hr : 0≤ r) :
    (mind ε noise).drift.presenceDerivative r ()∈Icc (0:ℝ) ε := by
  rw [derivative_eq ε noise r hr]
  have hd : 1≤(1+r ())^2 := by
    have hx : (0:ℝ) ≤ r () := hr ()
    nlinarith [sq_nonneg (r ())]
  refine ⟨div_nonneg hε (by positivity),?_⟩
  exact (div_le_iff₀ (by positivity : 0<(1+r ())^2)).mpr (by nlinarith)

theorem reward_eq (ε noise : ℝ) (u : Fin 6 → ℝ) (b : Fin 2) :
    (mind ε noise).drift.reward u b=u (if b=0 then 4 else 5) := by
  change (∑ i : {i // i∈data.primary},(data.delivery b i.val:ℝ)*u i.val)=_
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl) (fun i ↦ (data.delivery b i:ℝ)*u i)]
  fin_cases b <;> norm_num [data]

theorem response_eq (ε noise : ℝ) (z : Fin 2 → ℝ) (b : Fin 2) :
    (mind ε noise).drift.response z b=z b := by
  fin_cases b <;> simp [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,scaledPresence,pageDrive,EquationInstance.drift,RationalMind.toInstance,data]

theorem gain_bounds (ε noise : ℝ) (s : State) (u : Fin 6 → ℝ) :
    (mind ε noise).drift.gain (fun a b ↦ |assembledResidual (mind ε noise).drift u s a b|)∈Ico (1:ℝ) 2 := by
  have hb := PageFamily.gain_bounds (by norm_num : (0:ℝ)<1)
    (fun a b ↦ |assembledResidual (mind ε noise).drift u s a b|) (fun _ _ ↦ abs_nonneg _)
  change 0+PageFamily.gain 1 _ ∈ Ico (1:ℝ) 2
  simpa only [one_mul,mul_one,zero_add,mem_Ico] using hb

/-- Coefficient data only: all activities and D4 traces have the global
1.001 envelope, while neither signed bank is capped. -/
theorem presence_rate_bound {ε : ℝ} (hε : 0≤ε) (noise : ℝ) (s : State)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) (1001/1000)) (i : Fin 6) :
    |assembledPresenceRate (mind ε noise).drift s i|≤(1001/100)*ε := by
  have hdiff : |mindActivity s i-mindTrace s i ()|≤1001/1000 := by
    exact abs_le.mpr ⟨by linarith [(hx i).1,(hr i).2],by linarith [(hx i).2,(hr i).1]⟩
  have hd := derivative_bounds hε noise (mindTrace s i) (fun l ↦ by cases l;exact (hr i).1)
  have hrate : (mind ε noise).drift.rate ()=10 := by
    norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,scaledPresence,pageDrive,EquationInstance.drift,RationalMind.toInstance,data]
  simp only [assembledPresenceRate,Fintype.sum_unique,hrate,abs_mul,abs_of_nonneg hd.1]
  norm_num
  nlinarith [mul_le_mul hd.2 hdiff (abs_nonneg _) hε]

end
end MindFormal.A641Practice.Preparation
