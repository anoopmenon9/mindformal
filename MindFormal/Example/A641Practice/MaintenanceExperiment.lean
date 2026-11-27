import MindFormal.Example.A641Practice.MaintenancePrimitives
import MindFormal.Tools.A640Settings.NoiseChoice

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Maintenance
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (ε : ℝ) (hε : 0<ε) (paid positive : Bool)

theorem actual_initial (z : Ω) :
    ((experiment B hB ε hε paid positive).supportHistory z).state 0=(initial positive).val :=
  physicalGlobal_state_zero _

theorem actual_pause (z : Ω) (c : Bool) :
    ((experiment B hB ε hε paid positive).supportHistory z).pause c=1 := by
  change (mind ε).pause c=1
  norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,A595Carried.Source.withDrive,data,
    A595Carried.Nonidentification.data,RationalMind.toInstance]

theorem actual_return {z : Ω}
    (hz : (experiment B hB ε hε paid positive).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Ioc (0:ℝ) horizon) :
    ((experiment B hB ε hε paid positive).supportHistory z).input t=after positive := by
  let G := (experiment B hB ε hε paid positive).supportHistory z
  rw [A595Carried.first_return G horizon 0
    (initial_events G positive (actual_initial B hB ε hε paid positive z) rfl horizon false) ht
    (by rw [actual_pause];exact ht.2.trans (by norm_num [horizon]))]
  change (if (experiment B hB ε hε paid positive).own.data.toPhysicalNoiseData.Good z
    then returned paid positive (A595Carried.firstRecord 0) else 0)=_
  simp only [hz,ite_true]
  simp [returned,A595Carried.firstRecord]

theorem actual_focus (z : Ω) {t : ℝ} (ht : t∈Icc (0:ℝ) horizon) :
    ((experiment B hB ε hε paid positive).supportHistory z).pulse t=focus := by
  let G := (experiment B hB ε hε paid positive).supportHistory z
  exact A595Carried.first_focus G horizon 0
    (initial_events G positive (actual_initial B hB ε hε paid positive z) rfl horizon true) ht
    (by rw [actual_pause];exact lt_of_le_of_lt ht.2 (by norm_num [horizon]))

def bad (b : ℝ) : Set Ω := (experiment B hB ε hε paid positive).ownExcursion
  A595Carried.Active.noiseRow (fun _ ↦ b) (fun _ ↦ 0) horizon

/-- Every original nontrace coordinate is charged. -/
theorem noise_price {b : ℝ} (hb : 0<b) (hH : 0<horizon) :
    B.μ.real (bad B hB ε hε paid positive b)≤
      36*Real.exp (-(b^2/(2*ε^2*(horizon:ℝ)))) := by
  have h := (experiment B hB ε hε paid positive).ownExcursion_probability
    (constantNoise ε) A595Carried.Active.noiseRow (fun _ ↦ b) (fun _ ↦ hb)
    (isStoppingTime_const B.filtration (0:ℝ≥0)) horizon hH
    (Filter.Eventually.of_forall fun _ ↦ by simp [experiment,A595Carried.episodeExperiment,
      A595Carried.EpisodeCalendar.boundary])
  have hf : Finset.univ.filter (fun d : A595Carried.Active.NoiseRows ↦
      (constantNoise ε).matrix (A595Carried.Active.noiseRow d)≠0)=Finset.univ := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact A595Carried.Active.row_nonzero hε d
  change B.μ.real (bad B hB ε hε paid positive b)≤_ at h
  rw [hf] at h
  simp only [constantNoise,A595Carried.Active.row_square,Finset.sum_const,Finset.card_univ,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat] at h
  nlinarith

theorem noise_window {b : ℝ} (hb : 0≤b) :
    ∀ᵐ z∂B.μ,z∉bad B hB ε hε paid positive b →
      ∀ t : HorizonTime (horizon:ℝ),
        ‖((experiment B hB ε hε paid positive).supportHistory z).driver
          ⟨t,t.property.1⟩‖≤b := by
  filter_upwards [physicalBrownian_good_ae
    (experiment B hB ε hε paid positive).own.data.toPhysicalNoiseData] with z hz hn t
  have htNN : (t:ℝ).toNNReal=⟨(t:ℝ),t.property.1⟩ :=
    Subtype.ext (Real.coe_toNNReal _ t.property.1)
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  rintro (⟨i,j⟩ | (i | (⟨i,b',τ⟩ | ⟨i,l⟩)))
  · have h := (experiment B hB ε hε paid positive).driver_of_no_excursion
      A595Carried.Active.noiseRow (fun _ ↦ b) hz hn
      (r:=(t:ℝ)) (by simp) (.inl (.inl (i,j)))
    simpa only [Real.norm_eq_abs,htNN,
      ((experiment B hB ε hε paid positive).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,A595Carried.Active.noiseRow,PageFamily.billedRow] using h
  · have h := (experiment B hB ε hε paid positive).driver_of_no_excursion
      A595Carried.Active.noiseRow (fun _ ↦ b) hz hn
      (r:=(t:ℝ)) (by simp) (.inl (.inr i))
    simpa only [Real.norm_eq_abs,htNN,
      ((experiment B hB ε hε paid positive).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,A595Carried.Active.noiseRow,PageFamily.billedRow] using h
  · cases τ
    have h := (experiment B hB ε hε paid positive).driver_of_no_excursion
      A595Carried.Active.noiseRow (fun _ ↦ b) hz hn
      (r:=(t:ℝ)) (by simp) (.inr (i,b'))
    simpa only [Real.norm_eq_abs,htNN,
      ((experiment B hB ε hε paid positive).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,A595Carried.Active.noiseRow] using h
  · have h := ((experiment B hB ε hε paid positive).supportHistory z).driver_trace
      ⟨(t:ℝ),t.property.1⟩ i l
    change |(((experiment B hB ε hε paid positive).supportHistory z).driver
      ⟨(t:ℝ),t.property.1⟩) (.inr (.inr (.inr (i,l))))|≤b
    change (((experiment B hB ε hε paid positive).supportHistory z).driver
      ⟨(t:ℝ),t.property.1⟩) (.inr (.inr (.inr (i,l))))=0 at h
    rw [h]
    simpa using hb

end
end MindFormal.A641Practice.Maintenance
