import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.ActivityTrace
set_option linter.style.header false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem stepSlope_of_nonpos {z : ℝ} (hz : z ≤ 0) : stepSlope z = 0 := by
  simp [stepSlope,clip_of_nonpos hz]

theorem stepSlope_of_one_le {z : ℝ} (hz : 1 ≤ z) : stepSlope z = 0 := by
  simp [stepSlope,clip_of_one_le hz]

theorem presenceSlope_zero_plateau (r : Unit → ℝ) (hr : r () ≤ 1 / 4) :
    presenceSlope r = 0 := by
  simp [presenceSlope,stepSlope_of_nonpos (show 4*r ()-1 ≤ 0 by linarith),
    stepSlope_of_nonpos (show 2*r ()-3 ≤ 0 by linarith)]

theorem presenceSlope_middle_plateau (r : Unit → ℝ)
    (hr : r () ∈ Icc (1 / 2 : ℝ) (3 / 2)) : presenceSlope r = 0 := by
  simp [presenceSlope,stepSlope_of_one_le (show 1 ≤ 4*r ()-1 by linarith [hr.1]),
    stepSlope_of_nonpos (show 2*r ()-3 ≤ 0 by linarith [hr.2])]

theorem presenceSlope_one_plateau (r : Unit → ℝ) (hr : 2 ≤ r ()) :
    presenceSlope r = 0 := by
  simp [presenceSlope,stepSlope_of_one_le (show 1 ≤ 4*r ()-1 by linarith),
    stepSlope_of_one_le (show 1 ≤ 2*r ()-3 by linarith)]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)

local notation "ℛ" => StateExperiment.supportHistory
  (experiment s hs G hG use sourceQuery high preparation) ω

theorem trace_slopes
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    ∀ t ∈ Icc (0:ℝ) horizon, ∀ i, presenceSlope ((ℛ).r t i) = 0 := by
  intro t ht i
  have hc := abs_le.mp (trace_close s hs G hG use sourceQuery high ω hb t ht i)
  have hsmall : epsilon*3*301 < 1/4 := by norm_num [epsilon]
  by_cases hi : i=cue
  · have hr0 : initialTrace i = 3 := by simp [initialTrace,hi]
    rw [hr0] at hc
    apply presenceSlope_one_plateau
    linarith [hc.1]
  · by_cases hj : i=original ∨ i=replacement
    · have hr0 : initialTrace i = 1 := by simp [initialTrace,hi,hj]
      rw [hr0] at hc
      apply presenceSlope_middle_plateau
      constructor <;> linarith [hc.1,hc.2]
    · have hr0 : initialTrace i = 0 := by simp [initialTrace,hi,hj]
      rw [hr0] at hc
      apply presenceSlope_zero_plateau
      linarith [hc.2]

theorem presence_rates
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    ∀ t ∈ Icc (0:ℝ) horizon, ∀ i,
      assembledPresenceRate (ℛ).data ((ℛ).state t) i = 0 := by
  intro t ht i
  have hr : 0 ≤ (ℛ).r t i := ((ℛ).realPath t).property.2 i
  have hd := presence_fderiv ((ℛ).r t i) hr
  rw [trace_slopes s hs G hG use sourceQuery high ω hb t ht i] at hd
  have hz : (ℛ).data.presenceDerivative ((ℛ).r t i) () = 0 := by
    change canonicalPresenceGradient presence ((ℛ).r t i) () = 0
    simp only [canonicalPresenceGradient,hd,zero_smul,zero_apply]
  simp only [assembledPresenceRate,Fintype.sum_unique]
  change (ℛ).data.presenceDerivative ((ℛ).r t i) () * _ * _ = 0
  rw [hz,zero_mul,zero_mul]

end
end MindFormal.RetellingSeparation.Symmetric
