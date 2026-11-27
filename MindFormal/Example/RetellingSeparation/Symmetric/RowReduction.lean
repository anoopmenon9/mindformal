import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.ActivityTrace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! S11/S13: exact reductions of the complete signed relation writers.
The shared full prediction error cancels only in the stated differences. -/
namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem fullRow_sum (f : Contents → ℝ) :
    ∑ i, f i = f cue+f original+f replacement+
      ∑ i ∈ Finset.univ.filter (fun i ↦ preparedPresence i=0), f i := by
  have hp (i : Contents) : f i = (if i=cue then f i else 0)+
      (if i=original then f i else 0)+(if i=replacement then f i else 0)+
      (if preparedPresence i=0 then f i else 0) := by
    by_cases hc : i=cue
    · subst i
      norm_num [preparedPresence,cue,original,replacement]
    · by_cases hd : i=original
      · subst i
        norm_num [preparedPresence,cue,original,replacement,epsilon]
      · by_cases hb : i=replacement
        · subst i
          norm_num [preparedPresence,cue,original,replacement,epsilon]
        · simp [preparedPresence,hc,hd,hb]
  calc
    _ = ∑ i, ((if i=cue then f i else 0)+(if i=original then f i else 0)+
      (if i=replacement then f i else 0)+(if preparedPresence i=0 then f i else 0)) :=
      Finset.sum_congr rfl (fun i _ ↦ hp i)
    _ = _ := by simp [Finset.sum_add_distrib,Finset.sum_filter]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)

local notation "ℛ" => StateExperiment.supportHistory
  (experiment s hs G hG use sourceQuery high preparation) ω

def rowRemainder (t : ℝ) (i : Contents) : ℝ :=
    ((ℛ).W t i original-epsilon*(ℛ).W t i cue)*(ℛ).x t original+
    ((ℛ).W t i replacement-epsilon*(ℛ).W t i cue)*(ℛ).x t replacement+
    ∑ k ∈ Finset.univ.filter (fun k ↦ preparedPresence k=0), (ℛ).W t i k*(ℛ).x t k

theorem prediction_reduction (t : ℝ) (i : Contents) :
    (∑ k, (ℛ).W t i k*(ℛ).x t k) =
      (ℛ).W t i cue*((ℛ).x t cue+epsilon*((ℛ).x t original+(ℛ).x t replacement))+
        rowRemainder s hs G hG use sourceQuery high ω t i := by
  rw [fullRow_sum]
  unfold rowRemainder
  ring

theorem full_writer
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i j : Contents) :
    assembledDrift (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t) (.inl (i,j)) =
      actualGain (ℛ) t * ((1/2)*preparedPresence j*actualError (ℛ) i t+
        (1/2)*(ℛ).x t i*(preparedPresence j-(ℛ).W t i j)) := by
  rw [actual_writer_drift]
  have hp : actualPresence (ℛ) j t = preparedPresence j :=
    trace_plateaus s hs G hG use sourceQuery high ω hb t ht j
  have hβ : (ℛ).data.β = (1/2:ℝ) := by
    change ((1/2:ℚ):ℝ) = (1/2:ℝ)
    norm_num
  rw [writerFactor,hp,hβ]
  change _ = actualGain (ℛ) t * ((1/2)*preparedPresence j*actualError (ℛ) i t+
    (1/2)*mindActivity ((ℛ).state t) i*
      (preparedPresence j-mindRelation ((ℛ).state t) i j))
  ring

theorem residual_writer
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i z : Contents)
    (hz : z = original ∨ z = replacement) :
    assembledDrift (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t) (.inl (i,z))-
      epsilon*assembledDrift (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t) (.inl (i,cue)) =
      -(1/2)*actualGain (ℛ) t*(ℛ).x t i*((ℛ).W t i z-epsilon*(ℛ).W t i cue) := by
  rw [full_writer s hs G hG use sourceQuery high ω hb t ht,
    full_writer s hs G hG use sourceQuery high ω hb t ht]
  have hpz : preparedPresence z=epsilon := by
    rcases hz with rfl | rfl <;> norm_num [preparedPresence,cue,original,replacement]
  have hpc : preparedPresence cue=1 := by simp [preparedPresence]
  rw [hpz,hpc]
  ring

theorem inactive_writer
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i k : Contents)
    (hk : preparedPresence k = 0) :
    assembledDrift (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t) (.inl (i,k)) =
      -(1/2)*actualGain (ℛ) t*(ℛ).x t i*(ℛ).W t i k := by
  rw [full_writer s hs G hG use sourceQuery high ω hb t ht,hk]
  ring

theorem cue_writer
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) :
    assembledDrift (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t) (.inl (i,cue)) =
      actualGain (ℛ) t * ((1/2)*(ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i)
        (mindValue ((ℛ).state t) i)+(1/2)*(ℛ).x t i-
        (1/2)*rowRemainder s hs G hG use sourceQuery high ω t i-
        (1/2)*((ℛ).x t i+(ℛ).x t cue+epsilon*((ℛ).x t original+(ℛ).x t replacement))*
          (ℛ).W t i cue) := by
  rw [full_writer s hs G hG use sourceQuery high ω hb t ht]
  have hc : preparedPresence cue=1 := by simp [preparedPresence]
  rw [hc]
  unfold actualError
  change actualGain (ℛ) t * ((1/2)*1*
    ((ℛ).data.drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i)-
      ∑ k, (ℛ).W t i k*(ℛ).x t k)+(1/2)*(ℛ).x t i*(1-(ℛ).W t i cue)) = _
  rw [prediction_reduction]
  ring

end
end MindFormal.RetellingSeparation.Symmetric
