import MindFormal.Example.A641Practice.SymmetricStart

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (relationBank valueBank)

theorem presence_eq (noise : ℝ) (r : Unit → ℝ) : (mind noise).drift.presence r=r () := by
  norm_num [mind,A595Carried.Source.withGain,withDrive,EquationInstance.drift,RationalMind.toInstance,
    data,Preparation.data]

theorem residue_eq (noise : ℝ) (r : Unit → ℝ) : (mind noise).drift.residue r=small*r () := by
  norm_num [mind,A595Carried.Source.withGain,withDrive,EquationInstance.drift,RationalMind.toInstance,
    data,Preparation.data,small]

theorem derivative_eq (noise : ℝ) (r : Unit → ℝ) (hr : 0 ≤ r) :
    (mind noise).drift.presenceDerivative r ()=1 := by
  change (data.drift data_admissible).presenceDerivative r ()=1
  rw [data.presenceDerivative_eq data_admissible r hr]
  norm_num [data]

theorem rate_eq (noise : ℝ) : (mind noise).drift.rate ()=1 := by
  norm_num [mind,A595Carried.Source.withGain,withDrive,EquationInstance.drift,RationalMind.toInstance,data]
theorem nu_eq (noise : ℝ) : (mind noise).drift.activity.ν=1 := by
  norm_num [mind,A595Carried.Source.withGain,withDrive,EquationInstance.drift,RationalMind.toInstance,data]
theorem beta_eq (noise : ℝ) : (mind noise).drift.β=1/2 := by
  norm_num [mind,A595Carried.Source.withGain,withDrive,EquationInstance.drift,RationalMind.toInstance,
    data,Preparation.data]
theorem eta_bound (noise : ℝ) (b : Fin 2) : |(mind noise).drift.η b| ≤ 2 := by
  fin_cases b <;> norm_num [mind,A595Carried.Source.withGain,withDrive,EquationInstance.drift,
    RationalMind.toInstance,data]
theorem tau_eq (noise : ℝ) : (mind noise).drift.τ ()=1 := by
  norm_num [mind,A595Carried.Source.withGain,withDrive,EquationInstance.drift,RationalMind.toInstance,
    data,Preparation.data]

theorem reward_eq (noise : ℝ) (u : Fin 6 → ℝ) (b : Fin 2) :
    (mind noise).drift.reward u b=u (if b=0 then 4 else 5) := by
  change (∑ i : {i // i∈data.primary},(data.delivery b i.val:ℝ)*u i.val)=_
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl) (fun i ↦ (data.delivery b i:ℝ)*u i)]
  fin_cases b <;> norm_num [data,Preparation.data]

theorem response_eq (noise : ℝ) (z : Fin 2 → ℝ) (b : Fin 2) :
    (mind noise).drift.response z b=z b := by
  fin_cases b <;> norm_num [mind,A595Carried.Source.withGain,withDrive,EquationInstance.drift,
    RationalMind.toInstance,data,Preparation.data]

theorem gain_bounds (noise : ℝ) (s : State) (u : Fin 6 → ℝ) :
    (mind noise).drift.gain (fun a b ↦ |assembledResidual (mind noise).drift u s a b|)∈Ico (1:ℝ) 2 := by
  change 0+PageFamily.gain 1 _∈Ico (1:ℝ) 2
  simpa only [zero_add,mul_one,mem_Ico] using PageFamily.gain_bounds (by norm_num : (0:ℝ) < 1)
    (fun a b ↦ |assembledResidual (mind noise).drift u s a b|) (fun _ _ ↦ abs_nonneg _)

theorem relation_field_bound (noise : ℝ) (s : State) (u q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) (1001/1000))
    (hu : ∀ i,u i∈Icc (0:ℝ) 10) (hq : ∀ i,q i∈({0,1}:Set ℝ)) (i j : Fin 6) :
    |assembledDrift (mind noise).drift u q s (.inl (i,j))| ≤ 13+8*‖relationBank s‖ := by
  let d := (mind noise).drift
  have hc : |d.presence (mindTrace s j)| ≤ 1001/1000 := by
    rw [presence_eq,abs_of_nonneg (hr j).1]
    exact (hr j).2
  have he : |d.drive (u i) (q i) (mindValue s i)| ≤ 11 := by
    change |drive (u i) (q i) (mindValue s i)| ≤ 11
    have hb := drive_bounds (hu i).1 (hq i) (mindValue s i)
    rw [abs_of_nonneg ((hu i).1.trans hb.1)]
    norm_num [small] at hb
    linarith [(hu i).2]
  have hw : |mindRelation s i j| ≤ ‖relationBank s‖ := by
    simpa only [relationBank,Real.norm_eq_abs] using norm_le_pi_norm (relationBank s) (i,j)
  have hp := Preparation.prediction_bound s hx i
  have h1 : |(1-d.β)*d.presence (mindTrace s j)*
      (d.drive (u i) (q i) (mindValue s i)-∑ k,mindRelation s i k*mindActivity s k)| ≤
      (1/2)*(1001/1000)*(11+(3003/500)*‖relationBank s‖) := by
    rw [abs_mul,abs_mul,beta_eq]
    norm_num only [show (1-(1/2:ℝ))=1/2 by norm_num,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    convert mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 1/2))
      ((abs_sub _ _).trans (add_le_add he hp)) (abs_nonneg _) (by norm_num) using 1; norm_num
  have h2 : |d.β*mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j)| ≤
      (1/2)*(1001/1000)*(1001/1000+‖relationBank s‖) := by
    rw [abs_mul,abs_mul,beta_eq,abs_of_nonneg (hx i).1]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    convert mul_le_mul (mul_le_mul_of_nonneg_left (hx i).2 (by norm_num : (0:ℝ) ≤ 1/2))
      ((abs_sub _ _).trans (add_le_add hc hw)) (abs_nonneg _) (by norm_num) using 1; norm_num
  have hm := gain_bounds noise s u
  have hM : |d.gain (fun a b ↦ |assembledResidual d u s a b|)| ≤ 2 :=
    (abs_of_nonneg (by linarith [hm.1])).trans_le hm.2.le
  have hs := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hh := mul_le_mul hs hM (abs_nonneg _) (by positivity)
  change |(_+_)*_| ≤ _
  rw [abs_mul]
  dsimp only [d] at hh
  nlinarith [norm_nonneg (relationBank s)]

theorem residual_bound (noise : ℝ) (s : State) (u : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) (1001/1000))
    (hu : ∀ b,|u (if b=(0:Fin 2) then 4 else 5)| ≤ 1/5) (b : Fin 2) :
    |assembledResidual (mind noise).drift u s () b| ≤ 1/5+13*‖valueBank s‖ := by
  let d := (mind noise).drift
  have hd (j : Fin 6) : assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ ()=
      mindActivity s j-2*mindTrace s j () := by
    unfold assembledPresenceRate
    rw [Fintype.sum_unique]
    change (mind noise).drift.presenceDerivative (mindTrace s j) ()*(mind noise).drift.rate ()*
      (mindActivity s j-mindTrace s j ())-(mind noise).drift.presence (mindTrace s j)/(mind noise).drift.τ ()=_
    simp only [derivative_eq noise (mindTrace s j)
      (fun l ↦ by cases l;exact (hr j).1),rate_eq,presence_eq,tau_eq,one_mul,div_one]
    ring
  have hs := TaskPreparations.sum_bound
    (fun j ↦ (assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ ())*mindValue s j b ())
    (fun j ↦ by
      rw [hd,abs_mul]
      have ha : |mindActivity s j-2*mindTrace s j ()| ≤ 1001/500 :=
        abs_le.mpr ⟨by linarith [(hx j).1,(hr j).2],by linarith [(hx j).2,(hr j).1]⟩
      exact mul_le_mul ha (show |mindValue s j b ()| ≤ ‖valueBank s‖ by
        simpa only [valueBank,Real.norm_eq_abs] using norm_le_pi_norm (valueBank s) (j,b))
        (abs_nonneg _) (by norm_num))
  have he := (abs_add_le _ _).trans (add_le_add (show |d.reward u b| ≤ 1/5 by
    rw [reward_eq];exact hu b) hs)
  change |d.reward u b+∑ j,_| ≤ _
  norm_num at he
  nlinarith [norm_nonneg (valueBank s)]

theorem value_field_bound (noise : ℝ) (s : State) (u q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) (1001/1000))
    (hu : ∀ b,|u (if b=(0:Fin 2) then 4 else 5)| ≤ 1/5) (i : Fin 6) (b : Fin 2) :
    |assembledDrift (mind noise).drift u q s (.inr (.inr (.inl (i,b,()))))| ≤ 1+27*‖valueBank s‖ := by
  have hc : |(mind noise).drift.presence (mindTrace s i)| ≤ 1001/1000 := by
    rw [presence_eq,abs_of_nonneg (hr i).1]
    exact (hr i).2
  have hδ := residual_bound noise s u hx hr hu b
  change |(mind noise).drift.presence _*(mind noise).drift.η _*(mind noise).drift.response _ _| ≤ _
  rw [response_eq,abs_mul,abs_mul]
  have hh := mul_le_mul (mul_le_mul hc (eta_bound noise b) (abs_nonneg _) (by norm_num))
    hδ (abs_nonneg _) (by norm_num)
  nlinarith [norm_nonneg (valueBank s)]

end
end MindFormal.A641Practice.Symmetric
