import MindFormal.Chapters.Ch07.A595Carried.CT1ProbeError

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation AccessibleOutcome
open scoped NNReal BigOperators

variable {N : ℕ}

theorem native_activity_blank (P : Parameters) (e : ℝ) (s : State N) (i : Fin N) :
    assembledDrift (coefficients N P e) 0 0 s (.inr (.inl i))=
      (P.ν : ℝ)*(frozenTarget (mindRelation s) (mindActivity s) i-mindActivity s i) := by
  have hcoef : (coefficients N P e).activity.ν=(P.ν : ℝ) ∧
      (coefficients N P e).activity.σ=(17/1000 : ℝ) ∧
      (coefficients N P e).activity.g=(1/10 : ℝ) := by
    norm_num [coefficients,canonicalPresenceData,mind,RationalMind.toInstance,
      EquationInstance.drift,rationalData]
  simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,hcoef.1,hcoef.2.1,hcoef.2.2]
  have hin : assembledInputs (coefficients N P e) 0 0 s=
      frozenInputs (mindRelation s) (mindActivity s) := by
    funext j
    rw [formation_inputs]
    simp only [frozenInputs,Pi.zero_apply,zero_add]
  rw [hin]
  rfl

namespace ControlledBank
variable {P : Parameters} {H : ℝ≥0} {S : PhysicalState N 1 Unit Unit}
    {x : ℝ → Fin N → ℝ} (B : ControlledBank P H S x (fun _ ↦ 0))

theorem innovation_coordinate (e : ℝ) (E : PhysicalCouplingData H N 1 Unit Unit)
    (hE : E.data=coefficients N P e) (hS : E.start=S)
    (hu : ∀ t ∈ Icc (0 : ℝ) H,E.world.input (emptyHistory (Fin N)) t=0)
    (t : HorizonTime H) (c : CoordinateIndex (Fin N) 1 Unit Unit) :
    referenceInnovation E B.path (fun t ↦ B.physical t t.property) t c=
      B.state t c-S.val c-
        ∫ s in (0 : ℝ)..(t : ℝ),assembledDrift (coefficients N P e) 0 0 (B.state s) c := by
  have hq := quietForcing_integrable E B.path (fun t ↦ B.physical t t.property)
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (H : ℝ) := by
    rw [uIcc_of_le t.property.1,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl t.property.2
  have hi := (ContinuousLinearMap.proj c : State N →L[ℝ] ℝ).intervalIntegral_comp_comm
    (μ := volume) (hq.mono_set hsub)
  change (∫ s in (0 : ℝ)..(t : ℝ),quietForcing E B.path s c)=
    (∫ s in (0 : ℝ)..(t : ℝ),quietForcing E B.path s) c at hi
  change (B.state t-E.start.val-(∫ s in (0 : ℝ)..(t : ℝ),quietForcing E B.path s)) c=_
  simp only [Pi.sub_apply,hS]
  rw [← hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  have hsH : s ∈ Icc (0 : ℝ) H := ⟨hs.1,hs.2.trans t.property.2⟩
  dsimp only [quietForcing]
  rw [show B.path.IccExtend H.coe_nonneg s=B.path ⟨s,hsH⟩ from
    Set.IccExtend_val H.coe_nonneg B.path ⟨s,hsH⟩,hE,hu s hsH]
  rfl

/-- II, III and D4 have zero reference defect because they were
integrated from the entering full state. Only I is compared with the
frozen-bank activity equation, and its entire pool error is paid. -/
theorem probe_innovation_bound (e : ℝ) (E : PhysicalCouplingData H N 1 Unit Unit)
    (hE : E.data=coefficients N P e) (hS : E.start=S)
    (hu : ∀ t ∈ Icc (0 : ℝ) H,E.world.input (emptyHistory (Fin N)) t=0)
    (hν : (P.ν : ℝ)=1) (W : Bank N)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    (heq : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i=x 0 i+
      ∫ s in (0 : ℝ)..t,frozenTarget W (x s) i-x s i)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hW : ∀ t ∈ Icc (0 : ℝ) H,∀ i j,|mindRelation (B.state t) i j-W i j| ≤ ρ)
    (t : HorizonTime H) :
    ‖referenceInnovation E B.path (fun t ↦ B.physical t t.property) t‖ ≤
      (H : ℝ)*((N : ℝ)^2/(17/1000)*ρ) := by
  have hC : 0 ≤ (N : ℝ)^2/(17/1000)*ρ := by positivity
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg H.coe_nonneg hC)).mpr
  intro c
  change |referenceInnovation E B.path (fun t ↦ B.physical t t.property) t c| ≤ _
  rw [B.innovation_coordinate e E hE hS hu]
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · change |mindRelation (B.state t) i j-mindRelation S.val i j-(_)| ≤ _
    rw [B.native_relation_equation e t i j]
    simp only [mindRelation,add_sub_cancel_left,sub_self,abs_zero]
    positivity
  · have hfield (s : ℝ) : assembledDrift (coefficients N P e) 0 0 (B.state s) (.inr (.inl i))=
        frozenTarget (mindRelation (B.state s)) (x s) i-x s i := by
      rw [native_activity_blank,hν,one_mul,B.activity,
        show mindActivity (B.state s)=x s from funext (B.activity s)]
    have hc : Continuous (fun s ↦ frozenTarget W (x s) i-x s i) :=
      ((continuous_apply i).comp ((frozenTarget_continuous W).comp B.activity_continuous)).sub
        ((continuous_apply i).comp B.activity_continuous)
    have hnative : IntervalIntegrable
        (fun s ↦ assembledDrift (coefficients N P e) 0 0 (B.state s) (.inr (.inl i)))
        volume 0 (t : ℝ) := by
      have hwc (k l : Fin N) : Continuous (fun s ↦ mindRelation (B.state s) k l) := by
        change Continuous (fun s ↦ B.state s (.inl (k,l)))
        exact (continuous_apply (.inl (k,l))).comp B.continuous
      have hxc : Continuous x := B.activity_continuous
      have hcont : Continuous (fun s ↦ frozenTarget (mindRelation (B.state s)) (x s) i-x s i) := by
        unfold frozenTarget frozenInputs normalizedTarget pool
        apply Continuous.sub _ ((continuous_apply i).comp B.activity_continuous)
        apply Continuous.max _ continuous_const
        apply Continuous.sub _ continuous_const
        apply Continuous.div
        · fun_prop
        · fun_prop
        · intro s
          have hn : 0 ≤ ∑ l : Fin N,max (∑ j,mindRelation (B.state s) l j*x s j) 0 :=
            Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
          linarith
      simpa only [hfield] using hcont.intervalIntegrable 0 (t : ℝ)
    have h₀ : mindActivity S.val i=x 0 i := by rw [← B.initial,B.activity]
    change |mindActivity (B.state t) i-mindActivity S.val i-(_)| ≤ _
    rw [B.activity,h₀,heq t t.property i,add_sub_cancel_left,
      ← intervalIntegral.integral_sub (hc.intervalIntegrable 0 (t : ℝ)) hnative]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (t : ℝ)) (C := (N : ℝ)^2/(17/1000)*ρ)
      (f := fun s ↦ (frozenTarget W (x s) i-x s i)-
        assembledDrift (coefficients N P e) 0 0 (B.state s) (.inr (.inl i))) (fun s hs ↦ by
        rw [uIoc_of_le t.property.1] at hs
        have hsH : s ∈ Icc (0 : ℝ) H := ⟨hs.1.le,hs.2.trans t.property.2⟩
        rw [Real.norm_eq_abs,hfield,sub_sub_sub_cancel_right,abs_sub_comm]
        exact frozenTarget_bank_error _ _ (x s) (hx s hsH) hρ (hW s hsH) i)
    have hi' : |∫ s in (0 : ℝ)..(t : ℝ),
        (frozenTarget W (x s) i-x s i)-
          assembledDrift (coefficients N P e) 0 0 (B.state s) (.inr (.inl i))| ≤
        (t : ℝ)*((N : ℝ)^2/(17/1000)*ρ) := by
      simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg t.property.1,mul_comm] using hi
    exact hi'.trans (mul_le_mul_of_nonneg_right t.property.2 hC)
  · change |mindValue (B.state t) i b a-mindValue S.val i b a-(_)| ≤ _
    rw [B.native_value_equation e t i b a]
    simp only [mindValue,add_sub_cancel_left,sub_self,abs_zero]
    positivity
  · cases l
    change |mindTrace (B.state t) i ()-mindTrace S.val i ()-(_)| ≤ _
    rw [B.native_trace_equation e t i]
    simp only [mindTrace,add_sub_cancel_left,sub_self,abs_zero]
    positivity

end ControlledBank
end
end MindFormal.A595Carried.CT1
