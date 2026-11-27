import MindFormal.Example.A595Carried.OmissionExperiment
import MindFormal.Example.A595Carried.OmissionCorridor
import MindFormal.Example.PageRoleNoise
import MindFormal.Tools.A595Carried.SmallNoise

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N)
  {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Sources N))
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0 < ε) (H : ℝ≥0)

structure CertifiedPath (error : ℝ) (z : Ω) : Prop where
  state : ∀ t ∈ Icc (0 : ℝ) H,
    ‖((experiment P D B hB hε H).supportHistory z).state t-(reference P D).state t‖ ≤ error
  clocks : ∀ c k,(((((experiment P D B hB hε H).supportHistory z).native H c).search k).event)=none
  input : ∀ t ∈ Icc (0 : ℝ) H,
    ((experiment P D B hB hε H).supportHistory z).input t = D.input t
  original : ∀ t : ℝ≥0,t ≤ H → ∀ c : Coord N,
    ((experiment P D B hB hε H).supportHistory z).driver t c =
      ∑ j,(constantNoise N P ε).matrix c j*B.brownian j t z

theorem corridor_event (hH : 0 < H)
    (hbox : ∀ t ∈ Icc (0 : ℝ) H, ‖(reference P D).state t‖ ≤ 1)
    {b : ℝ} (hb : 0 < b) (hble : b ≤ 1 / 4)
    (hclose : 2 * b * Real.exp (2 * referenceL P D * H) < 1) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-2*(N^2+2*N : ℝ)*Real.exp (-(b^2/(2*ε^2*(H : ℝ)))) ≤ B.μ.real good ∧
      ∀ z ∈ good,CertifiedPath P D B hB hε H (2*b*Real.exp (2*referenceL P D*H)) z := by
  let := B.probability
  have hp : ∀ᵐ z ∂B.μ,z ∉ bad P D B hB hε H b → z ∈ (univ : Set Ω) →
      CertifiedPath P D B hB hε H (2*b*Real.exp (2*referenceL P D*H)) z := by
    filter_upwards [noise_window P D B hB hε H hb.le,
      physicalBrownian_good_ae (experiment P D B hB hε H).own.data.toPhysicalNoiseData,
      (experiment P D B hB hε H).ownPath_constant (constantNoise N P ε)] with z hn hg hor hb' _
    have hc := full_corridor P D ((experiment P D B hB hε H).supportHistory z) H rfl rfl
      (actual_initial P D B hB hε H z)
      (fun t ht ↦ actual_input P D B hB hε H z hg ht.1) hbox hb.le hble (hn hb') hclose
    refine ⟨hc.2,hc.1,fun t ht ↦ actual_input P D B hB hε H z hg ht.1,?_⟩
    intro t ht c
    rw [(experiment P D B hB hε H).own_driver_eq hg,hor t (by
      simpa [experiment,episodeExperiment,EpisodeCalendar.boundary] using ht)]
    rfl
  obtain ⟨good,hm,hp',hg⟩ := Page.certified_event B.μ (bad P D B hB hε H b) univ
    (CertifiedPath P D B hB hε H (2*b*Real.exp (2*referenceL P D*H)))
    (ε := 0) (noise_price P D B hB hε H hH hb) (by simp) hp
  exact ⟨good,hm,by simpa using hp',hg⟩

/-- Fix the finite complete reference first, then choose positive original
innovations to meet arbitrary independent state and failure allowances. -/
theorem exists_corridor (hH : 0 < H)
    (hbox : ∀ t ∈ Icc (0 : ℝ) H, ‖(reference P D).state t‖ ≤ 1)
    {stateAllowance failureAllowance : ℝ} (hs : 0 < stateAllowance) (hf : 0 < failureAllowance) :
    ∃ ε : ℝ,∃ hε : 0 < ε,
      ∀ (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B),
        ∃ good : Set Ω,MeasurableSet good ∧ 1-failureAllowance ≤ B.μ.real good ∧
          ∀ z ∈ good,CertifiedPath P D B hB hε H stateAllowance z := by
  let E := Real.exp (2*referenceL P D*H)
  let d := min 1 stateAllowance
  let b := d/(4*E)
  have hE : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp (by
    have hL := referenceL_nonneg P D
    positivity)
  have hd : 0 < d := lt_min (by norm_num) hs
  have hb : 0 < b := div_pos hd (by positivity)
  have hble : b ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*E)).mpr
    have hd1 : d ≤ 1 := min_le_left _ _
    linarith
  have he : 2*b*E = d/2 := by dsimp only [b]; field_simp; ring
  have he1 : 2*b*E < 1 := by rw [he]; linarith [min_le_left (1 : ℝ) stateAllowance]
  have hes : 2*b*E ≤ stateAllowance := by rw [he]; linarith [min_le_right (1 : ℝ) stateAllowance]
  obtain ⟨ε,hε,hprice⟩ := exists_positive_noise
    (K := 2*(N^2+2*N : ℝ)) (by positivity) hb (show 0 < (H : ℝ) from hH) hf
  refine ⟨ε,hε,fun B hB ↦ ?_⟩
  obtain ⟨good,hm,hp,hg⟩ := corridor_event P D B hB hε H hH hbox hb hble he1
  refine ⟨good,hm,by linarith,fun z hz ↦ ?_⟩
  have hc := hg z hz
  exact ⟨fun t ht ↦ (hc.state t ht).trans hes,hc.clocks,hc.input,hc.original⟩

end
end MindFormal.A595Carried.Omission
