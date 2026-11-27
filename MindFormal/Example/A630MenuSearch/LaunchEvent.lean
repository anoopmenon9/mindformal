import MindFormal.Example.A630MenuSearch.LaunchOutcomes
import MindFormal.Run.PhaseInputs
import MindFormal.Tools.A640Settings.NoiseChoice
import MindFormal.Tools.JudgmentMargins.Calculus
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630MenuSearch.Launch
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

theorem actual_path {noise : ℝ} (hn : 0 < noise) (two : Bool) {ω : Ω}
    (hg : (experiment B hB noise hn two).own.data.toPhysicalNoiseData.Good ω)
    (hd : ∀ t ∈ Icc (0 : ℝ) 8, ∀ c,
      |((experiment B hB noise hn two).supportHistory ω).driver t.toNNReal c| ≤ allowance) :
    ∃ P : Path noise two, P.G = (experiment B hB noise hn two).supportHistory ω := by
  refine ⟨⟨(experiment B hB noise hn two).supportHistory ω, rfl, ?_,
    actual_initial B hB noise hn two ω, hd⟩, rfl⟩
  intro t ht
  apply (experiment B hB noise hn two).input_mem_of_history_bound hg ht.1
    (U := {input})
  intro hist _
  simp only [experiment, A595Carried.episodeExperiment, A595Carried.InputProgram.world,
    program, strictPastInput, mem_singleton_iff]

def price (noise : ℝ) : ℝ :=
  Real.exp (-(allowance^2 / (16*noise^2)))

/-- One explicit bill pays all seventy original-coordinate allowances.
Zero trace rows are conservatively included; no independence is used. -/
theorem launch_event {noise : ℝ} (hn : 0 < noise) (two : Bool) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (140*price noise) ≤ B.μ.real good ∧
      ∀ ω ∈ good, Outcome two ((experiment B hB noise hn two).supportHistory ω) := by
  let E := experiment B hB noise hn two
  obtain ⟨good, hm, hp, he⟩ := A641Practice.global_driver_event E
    (H := horizon) (by simp [E, experiment, A595Carried.episodeExperiment,
      A595Carried.EpisodeCalendar.boundary]) (fun _ ↦ allowance) (fun _ ↦ noise)
    (fun _ ↦ by norm_num [allowance]) (by
      intro z c
      change ∑ j, ((mind noise).amplitude z c j)^2 ≤ noise^2
      simp only [amplitude_eq]
      rcases c with c | (c | (c | c)) <;> simp [sq_nonneg])
  have hcard : Fintype.card Coord = 70 := by simp [Coord, CoordinateIndex]
  refine ⟨good, hm, ?_, ?_⟩
  · convert hp using 1 <;>
      norm_num [E, experiment, A595Carried.episodeExperiment, ne_of_gt hn,
        Finset.sum_const, hcard, price, horizon, mul_comm, mul_left_comm, mul_assoc]
    congr 1
    ring
  · intro ω hω
    obtain ⟨P, hP⟩ := actual_path B hB hn two (he ω hω).1
      (fun t ht c ↦ ((he ω hω).2 t (by simpa [horizon] using ht) c).le)
    rw [← hP]
    exact P.outcome

/-- The same admitted seven-content family realizes both strict launches
with failure below any positive allowance. Their native histories share
one Brownian ground; all actual pulses, both writers and D4 continue. -/
theorem paired_event {ε : ℝ} (hε : 0 < ε) :
    ∃ noise : ℝ, ∃ hn : 0 < noise, ∃ good : Set Ω,
      MeasurableSet good ∧ 1-ε ≤ B.μ.real good ∧
      ∀ ω ∈ good, ∀ two : Bool,
        Outcome two ((experiment B hB noise hn two).supportHistory ω) := by
  obtain ⟨noise, hn, hp⟩ := A640Settings.positive_noise_choice
    (by norm_num [allowance] : 0 < allowance) (by norm_num : (0 : ℝ) < 8)
    (show 0 < ε*72/280 by positivity)
  have hprice : 280*price noise < ε := by
    dsimp only [price]
    have he : 2*noise^2*8 = 16*noise^2 := by ring
    rw [he] at hp
    linarith
  let := B.probability
  choose good hm hp he using fun two : Bool ↦ launch_event B hB hn two
  obtain ⟨hmass, hprob⟩ := JudgmentMargins.intersection_mass B.μ good
    (fun _ : Bool ↦ min 1 (140*price noise)) hm hp
  refine ⟨noise, hn, ⋂ two, good two, hmass, ?_, ?_⟩
  · have hb : min 1 (∑ _ : Bool, min 1 (140*price noise)) ≤ 280*price noise := by
      apply (min_le_right _ _).trans
      simp only [Fintype.sum_bool]
      linarith [min_le_right (1 : ℝ) (140*price noise)]
    linarith
  · intro ω hω two
    exact he two ω (mem_iInter.mp hω two)

end
end MindFormal.A630MenuSearch.Launch
