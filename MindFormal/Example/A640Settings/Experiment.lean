import MindFormal.Example.A640Settings.InitialEvents
import MindFormal.Example.A595Carried.ActiveNoise

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings.Native
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def calendar (H : ℝ≥0) : A595Carried.EpisodeCalendar := ⟨0,0,0,H⟩

def experiment {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (mode : Fin 3) (high : Bool) (ε a : ℝ)
    (hε : 0<ε) (ha : 0≤a) (H : ℝ≥0) : StateExperiment Ω 3 2 Unit Unit Coord :=
  A595Carried.episodeExperiment (mind mode high ε a) (admitted mode high hε ha)
    B hB (program mode) (fun p i hi ↦ by
      change i∉(data mode high).sensed at hi
      fin_cases mode <;> fin_cases i <;> simp [data] at hi
      change returned 1 p.2 0=0
      unfold returned
      split_ifs <;> rfl)
    (initial mode) (calendar H) (fun _ ↦ ε) (fun _ ↦ hε) (by
      intro z hz c
      rw [amplitude_eq]
      rcases c with c | (c | (c | c)) <;> simp [PageFamily.matrix,sq_nonneg])

theorem reads_eq (mode : Fin 3) (high : Bool) (ε a : ℝ) :
    (mind mode high ε a).reads=(mind mode high 1 a).reads := rfl

theorem drift_eq (mode : Fin 3) (high : Bool) (ε a : ℝ) :
    (mind mode high ε a).drift=(mind mode high 1 a).drift := rfl

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (mode : Fin 3) (high : Bool) (ε a : ℝ)
  (hε : 0<ε) (ha : 0≤a) (H : ℝ≥0)

theorem actual_initial (z : Ω) :
    ((experiment B hB mode high ε a hε ha H).supportHistory z).state 0=(initial mode).val :=
  physicalGlobal_state_zero _

theorem actual_pause (z : Ω) (c : Bool) :
    ((experiment B hB mode high ε a hε ha H).supportHistory z).pause c=1 := by
  change (mind mode high ε a).pause c=1
  norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,smoothDriveInstance,data,A595Carried.Nonidentification.data,
    RationalMind.toInstance]

theorem actual_return {z : Ω}
    (hz : (experiment B hB mode high ε a hε ha H).own.data.toPhysicalNoiseData.Good z)
    (ha1 : a≤1/4) {t : ℝ} (ht : t∈Ioc (0:ℝ) H) (ht1 : t≤1) :
    ((experiment B hB mode high ε a hε ha H).supportHistory z).input t=after mode := by
  let G := (experiment B hB mode high ε a hε ha H).supportHistory z
  rw [A595Carried.first_return G H 2
    (initial_events G mode high a ha1 (actual_initial B hB mode high ε a hε ha H z)
      (reads_eq mode high ε a) H false) ht
    (by rw [actual_pause];exact ht1)]
  change (if (experiment B hB mode high ε a hε ha H).own.data.toPhysicalNoiseData.Good z
    then returned mode (A595Carried.firstRecord 2) else 0)=_
  simp only [hz,ite_true]
  simp [returned,A595Carried.firstRecord]

def bad (b : ℝ) : Set Ω := (experiment B hB mode high ε a hε ha H).ownExcursion
  A595Carried.Active.noiseRow (fun _ ↦ b) (fun _ ↦ 0) H

/-- Every original nontrace coordinate is charged. -/
theorem noise_price {b : ℝ} (hb : 0<b) (hH : 0<H) :
    B.μ.real (bad B hB mode high ε a hε ha H b)≤
      36*Real.exp (-(b^2/(2*ε^2*(H:ℝ)))) := by
  have h := (experiment B hB mode high ε a hε ha H).ownExcursion_probability
    (constantNoise mode high ε a) A595Carried.Active.noiseRow (fun _ ↦ b) (fun _ ↦ hb)
    (isStoppingTime_const B.filtration (0:ℝ≥0)) H hH
    (Filter.Eventually.of_forall fun _ ↦ by simp [experiment,A595Carried.episodeExperiment,
      calendar,A595Carried.EpisodeCalendar.boundary])
  have hf : Finset.univ.filter (fun d : A595Carried.Active.NoiseRows ↦
      (constantNoise mode high ε a).matrix (A595Carried.Active.noiseRow d)≠0)=Finset.univ := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact A595Carried.Active.row_nonzero hε d
  change B.μ.real (bad B hB mode high ε a hε ha H b)≤_ at h
  rw [hf] at h
  simp only [constantNoise,A595Carried.Active.row_square,Finset.sum_const,Finset.card_univ,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat] at h
  nlinarith

theorem noise_window {b : ℝ} (hb : 0≤b) :
    ∀ᵐ z∂B.μ,z∉bad B hB mode high ε a hε ha H b →
      ∀ t : HorizonTime (H:ℝ),
        ‖((experiment B hB mode high ε a hε ha H).supportHistory z).driver
          ⟨t,t.property.1⟩‖≤b := by
  filter_upwards [physicalBrownian_good_ae
    (experiment B hB mode high ε a hε ha H).own.data.toPhysicalNoiseData] with z hz hn t
  have htNN : (t:ℝ).toNNReal=⟨(t:ℝ),t.property.1⟩ :=
    Subtype.ext (Real.coe_toNNReal _ t.property.1)
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  rintro (⟨i,j⟩ | (i | (⟨i,b',τ⟩ | ⟨i,l⟩)))
  · have h := (experiment B hB mode high ε a hε ha H).driver_of_no_excursion
      A595Carried.Active.noiseRow (fun _ ↦ b) hz hn
      (r:=(t:ℝ)) (by simp) (.inl (.inl (i,j)))
    simpa only [Real.norm_eq_abs,htNN,
      ((experiment B hB mode high ε a hε ha H).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,A595Carried.Active.noiseRow,PageFamily.billedRow] using h
  · have h := (experiment B hB mode high ε a hε ha H).driver_of_no_excursion
      A595Carried.Active.noiseRow (fun _ ↦ b) hz hn
      (r:=(t:ℝ)) (by simp) (.inl (.inr i))
    simpa only [Real.norm_eq_abs,htNN,
      ((experiment B hB mode high ε a hε ha H).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,A595Carried.Active.noiseRow,PageFamily.billedRow] using h
  · cases τ
    have h := (experiment B hB mode high ε a hε ha H).driver_of_no_excursion
      A595Carried.Active.noiseRow (fun _ ↦ b) hz hn
      (r:=(t:ℝ)) (by simp) (.inr (i,b'))
    simpa only [Real.norm_eq_abs,htNN,
      ((experiment B hB mode high ε a hε ha H).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,A595Carried.Active.noiseRow] using h
  · have h := ((experiment B hB mode high ε a hε ha H).supportHistory z).driver_trace
      ⟨(t:ℝ),t.property.1⟩ i l
    change |(((experiment B hB mode high ε a hε ha H).supportHistory z).driver
      ⟨(t:ℝ),t.property.1⟩) (.inr (.inr (.inr (i,l))))|≤b
    change (((experiment B hB mode high ε a hε ha H).supportHistory z).driver
      ⟨(t:ℝ),t.property.1⟩) (.inr (.inr (.inr (i,l))))=0 at h
    rw [h]
    simpa using hb

end
end MindFormal.A640Settings.Native
