import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.PresenceRate
import MindFormal.Example.RetellingSeparation.Symmetric.StableInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! S9: every value coordinate retains its own original innovation.
The scalar residual is obtained from the complete III sum. -/
namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem preparedPresence_sum (f : Contents → ℝ) :
    ∑ i, preparedPresence i*f i = f cue+epsilon*f original+epsilon*f replacement := by
  have hp (i : Contents) : preparedPresence i*f i =
      (if i=cue then f i else 0)+(if i=original then epsilon*f i else 0)+
        (if i=replacement then epsilon*f i else 0) := by
    by_cases hc : i=cue
    · subst i
      norm_num [preparedPresence,cue,original,replacement]
    · by_cases hd : i=original
      · subst i
        norm_num [preparedPresence,cue,original,replacement]
      · by_cases hb : i=replacement
        · subst i
          simp [preparedPresence,hc,hd]
        · simp [preparedPresence,hc,hd,hb]
  simp_rw [hp,Finset.sum_add_distrib]
  simp

theorem reward_eq (s : ℝ) (u : Contents → ℝ) :
    (canonicalPresenceData (mind s).drift).reward u 0 = 10^6*u primary := by
  change (∑ i : {i : Contents // i ∈ ({primary}:Finset Contents)},
    ((10^6:ℚ):ℝ)*u i.val) = _
  norm_num only [Rat.cast_pow,Rat.cast_ofNat]
  apply Finset.sum_eq_single (s := Finset.univ)
    (f := fun i : {i : Contents // i ∈ ({primary}:Finset Contents)} ↦
      (1000000:ℝ)*u i.val) ⟨primary,by simp⟩
  · intro i _ hi
    exfalso
    apply hi
    apply Subtype.ext
    simpa only [Finset.mem_singleton] using i.property
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)

local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

def residual (t : ℝ) : ℝ := level high+t/100-
  (ℛ).v t cue 0 ()-epsilon*(ℛ).v t original 0 ()-epsilon*(ℛ).v t replacement 0 ()

theorem full_residual
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    assembledResidual (ℛ).data ((ℛ).input t) ((ℛ).state t) () 0 =
      residual s hs G hG use sourceQuery high ω t := by
  have hp := trace_plateaus s hs G hG use sourceQuery high ω hb t ht
  have hd := presence_rates s hs G hG use sourceQuery high ω hb t ht
  have hrew : (ℛ).data.reward ((ℛ).input t) 0 = level high+t/100 := by
    change (canonicalPresenceData (mind s).drift).reward ((ℛ).input t) 0 = _
    rw [reward_eq, (ongoing_input s hs G hG use sourceQuery high ω hω t ht).2]
    ring
  have htau : (ℛ).data.τ () = 1 := by
    change ((1:ℚ):ℝ) = 1
    norm_num
  unfold assembledResidual
  rw [hrew]
  simp_rw [hd,htau,zero_sub,div_one]
  have hp' (i : Contents) : (ℛ).data.presence (mindTrace ((ℛ).state t) i) =
      preparedPresence i := hp i
  simp_rw [hp',neg_mul,Finset.sum_neg_distrib]
  rw [preparedPresence_sum]
  change _ = level high+t/100-(ℛ).v t cue 0 ()-
    epsilon*(ℛ).v t original 0 ()-epsilon*(ℛ).v t replacement 0 ()
  simp only [PhysicalGlobalData.v]
  ring

theorem value_drift
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) :
    assembledDrift (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t)
      (.inr (.inr (.inl (i,0,())))) =
      preparedPresence i*residual s hs G hG use sourceQuery high ω t := by
  change (ℛ).p t i * (ℛ).data.η 0 *
    (mind s).response (assembledResidual (ℛ).data ((ℛ).input t) ((ℛ).state t) ()) 0 = _
  rw [mind_response,full_residual s hs G hG use sourceQuery high ω hω hb t ht,
    trace_plateaus s hs G hG use sourceQuery high ω hb t ht i]
  have heta : (ℛ).data.η 0 = 1 := by
    change ((1:ℚ):ℝ) = 1
    norm_num
  rw [heta,mul_one]

theorem values_integral
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) :
    (ℛ).v t i 0 () = initialValue i+
      preparedPresence i*(∫ u in (0:ℝ)..t, residual s hs G hG use sourceQuery high ω u)+
      (ℛ).driver t.toNNReal (.inr (.inr (.inl (i,0,())))) := by
  have he := physicalGlobal_coordinate_equation (ℛ) t ht.1
    (.inr (.inr (.inl (i,0,()))))
  have hi : (∫ u in (0:ℝ)..t,
      assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u)
        (.inr (.inr (.inl (i,0,()))))) =
      preparedPresence i*(∫ u in (0:ℝ)..t, residual s hs G hG use sourceQuery high ω u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro u hu
    exact value_drift s hs G hG use sourceQuery high ω hω hb u
      ⟨hu.1.le,hu.2.le.trans ht.2⟩ i
  rw [hi,experiment_initial] at he
  simpa only [PhysicalGlobalData.v,mindValue,preparation,preparedState,
    Pi.zero_apply,add_zero] using he

theorem zero_presence_values
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents)
    (hi : preparedPresence i = 0) :
    (ℛ).v t i 0 () = initialValue i+
      (ℛ).driver t.toNNReal (.inr (.inr (.inl (i,0,())))) := by
  simpa only [hi,zero_mul,add_zero] using
    values_integral s hs G hG use sourceQuery high ω hω hb t ht i

end
end MindFormal.RetellingSeparation.Symmetric
