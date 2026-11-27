import MindFormal.Example.A630EncounterLaws.OppositePrimitives
import MindFormal.Example.A595Carried.ActiveNoise

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency true

namespace MindFormal.A630EncounterLaws.Opposite
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Carried
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem amplitude_eq (k : Fin 3) (up high : Bool) (ε bar : ℝ)
    (z : InstanceArguments 3 2 Unit Unit) :
    (mind k up high ε bar).amplitude z=PageFamily.matrix ε := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    simp only [mind,Source.withGain,data,Nonidentification.data,RationalMind.toInstance,
      PageFamily.matrix]
  all_goals first | (split_ifs <;> norm_num) | norm_num

def constantNoise (k : Fin 3) (up high : Bool) (ε bar : ℝ) :
    ConstantInstanceNoise (mind k up high ε bar) := ⟨_,amplitude_eq k up high ε bar⟩
def calendar (H : ℝ≥0) : EpisodeCalendar := ⟨0,0,0,H⟩

def experiment {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (k : Fin 3) (up high : Bool) (ε bar : ℝ)
    (hε : 0<ε) (H : ℝ≥0) : StateExperiment Ω 3 2 Unit Unit Coord :=
  episodeExperiment (mind k up high ε bar) (admitted k up high hε bar)
    B hB program (fun p i hi ↦ by
      change i∉(data k up high).sensed at hi
      simp [data,Nonidentification.data] at hi)
    initial (calendar H) (fun _ ↦ ε) (fun _ ↦ hε) (by
      intro z hz c
      rw [amplitude_eq]
      rcases c with c | (c | (c | c)) <;> simp [PageFamily.matrix,sq_nonneg])

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (k : Fin 3) (up high : Bool) (ε bar : ℝ)
  (hε : 0<ε) (H : ℝ≥0)

theorem actual_initial (z : Ω) :
    ((experiment B hB k up high ε bar hε H).supportHistory z).state 0=initial.val :=
  physicalGlobal_state_zero _

theorem actual_pause (z : Ω) (c : Bool) :
    ((experiment B hB k up high ε bar hε H).supportHistory z).pause c=1 := by
  change (mind k up high ε bar).pause c=1
  norm_num [mind,Source.withGain,RationalMind.toInstance,data]

theorem actual_input {z : Ω}
    (hz : (experiment B hB k up high ε bar hε H).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Icc (0:ℝ) H) :
    ((experiment B hB k up high ε bar hε H).supportHistory z).input t=input := by
  rw [physicalGlobal_input_eq _ H t ht]
  change (if (experiment B hB k up high ε bar hε H).own.data.toPhysicalNoiseData.Good z
    then input else 0)=input
  simp only [hz,ite_true]

def bad (b : ℝ) : Set Ω := (experiment B hB k up high ε bar hε H).ownExcursion
  Active.noiseRow (fun _ ↦ b) (fun _ ↦ 0) H

/-- Every original W, x and value row is charged; D4 is exactly noiseless. -/
theorem noise_price {b : ℝ} (hb : 0<b) (hH : 0<H) :
    B.μ.real (bad B hB k up high ε bar hε H b)≤
      36*Real.exp (-(b^2/(2*ε^2*(H:ℝ)))) := by
  have h := (experiment B hB k up high ε bar hε H).ownExcursion_probability
    (constantNoise k up high ε bar) Active.noiseRow (fun _ ↦ b) (fun _ ↦ hb)
    (isStoppingTime_const B.filtration (0:ℝ≥0)) H hH
    (Filter.Eventually.of_forall fun _ ↦ by simp [experiment,episodeExperiment,
      calendar,EpisodeCalendar.boundary])
  have hf : Finset.univ.filter (fun d : Active.NoiseRows ↦
      (constantNoise k up high ε bar).matrix (Active.noiseRow d)≠0)=Finset.univ := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact Active.row_nonzero hε d
  change B.μ.real (bad B hB k up high ε bar hε H b)≤_ at h
  rw [hf] at h
  simp only [constantNoise,Active.row_square,Finset.sum_const,Finset.card_univ,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat] at h
  nlinarith

theorem noise_window {b : ℝ} (hb : 0≤b) :
    ∀ᵐ z∂B.μ,z∉bad B hB k up high ε bar hε H b →
      ∀ t : HorizonTime (H:ℝ),
        ‖((experiment B hB k up high ε bar hε H).supportHistory z).driver
          ⟨t,t.property.1⟩‖≤b := by
  filter_upwards [physicalBrownian_good_ae
    (experiment B hB k up high ε bar hε H).own.data.toPhysicalNoiseData] with z hz hn t
  have htNN : (t:ℝ).toNNReal=⟨(t:ℝ),t.property.1⟩ :=
    Subtype.ext (Real.coe_toNNReal _ t.property.1)
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  rintro (⟨i,j⟩ | (i | (⟨i,b',τ⟩ | ⟨i,l⟩)))
  · have h := (experiment B hB k up high ε bar hε H).driver_of_no_excursion
      Active.noiseRow (fun _ ↦ b) hz hn (r:=(t:ℝ)) (by simp) (.inl (.inl (i,j)))
    simpa only [Real.norm_eq_abs,htNN,
      ((experiment B hB k up high ε bar hε H).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,Active.noiseRow,PageFamily.billedRow] using h
  · have h := (experiment B hB k up high ε bar hε H).driver_of_no_excursion
      Active.noiseRow (fun _ ↦ b) hz hn (r:=(t:ℝ)) (by simp) (.inl (.inr i))
    simpa only [Real.norm_eq_abs,htNN,
      ((experiment B hB k up high ε bar hε H).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,Active.noiseRow,PageFamily.billedRow] using h
  · cases τ
    have h := (experiment B hB k up high ε bar hε H).driver_of_no_excursion
      Active.noiseRow (fun _ ↦ b) hz hn (r:=(t:ℝ)) (by simp) (.inr (i,b'))
    simpa only [Real.norm_eq_abs,htNN,
      ((experiment B hB k up high ε bar hε H).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,Active.noiseRow] using h
  · have h := ((experiment B hB k up high ε bar hε H).supportHistory z).driver_trace
      ⟨(t:ℝ),t.property.1⟩ i l
    change |(((experiment B hB k up high ε bar hε H).supportHistory z).driver
      ⟨(t:ℝ),t.property.1⟩) (.inr (.inr (.inr (i,l))))|≤b
    change (((experiment B hB k up high ε bar hε H).supportHistory z).driver
      ⟨(t:ℝ),t.property.1⟩) (.inr (.inr (.inr (i,l))))=0 at h
    rw [h]
    simpa using hb

end
end MindFormal.A630EncounterLaws.Opposite
