import MindFormal.Example.A910SearchReturns.CueNative
import MindTag
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot

/-- 11.6.1. A cue can bring a learned thought to awareness or leave it below
the bar despite a connecting path. One admitted instance (two contents, the
cue 0 and the thought 1; ν=σ=λ=1, g=α=1/20000, β=1/2, ψ=[·]₊, zero residue,
c(r)=r, D=u+q, constant write gain 1/50000, no primary delivery, Y=O=x with
attention and action bars 1) with eight original independent Brownian
sources (every activity, relation and value coordinate its own, amplitudes in
(0,10⁻¹⁰]), started empty (no activity, trace, link or value). Native
acquisition: the world presents both contents at 1 until 200, nothing until
212, then the cue alone, at 1 in run R and at 1/2500 in run F; the two runs
share instance, noise and start. On one measurable event of probability at
least 1-16exp(-2000): both runs use the original innovations and never
focus; every link, written by II from zero, is at least 13/20000 on
[200,218] in both runs (a connecting path both ways); in R the thought is
below the bar at 212 and above it (≥1/12000) at 218, the cue at ≥93/200; in
F the cue is aware at 218 (≥3/10000) while the thought stays below the bar
throughout [212,218]. Values, both writers and both clocks stay live. -/
@[clause "11.6" 1]
theorem result_11_6_1_L910 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) [IsProbabilityMeasure D.μ]
    {ε : Fin 8 → ℝ} (P : CueProtocol D ε) :
    (cueRun D 1 zero_le_one le_rfl).EvaluatedCompleteRun ∧
    (cueRun D (1 / 2500) (by norm_num) (by norm_num)).EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 16 * Real.exp (-2000) ≤ D.μ.real E ∧ ∀ ω ∈ E,
      let R := (cueRun D 1 zero_le_one le_rfl).globalData ω
      let F := (cueRun D (1 / 2500) (by norm_num) (by norm_num)).globalData ω
      (∀ t, R.driver t = D.driver.path t ω) ∧ (∀ t, F.driver t = D.driver.path t ω) ∧
      R.state 0 = 0 ∧ F.state 0 = 0 ∧
      (∀ t, 0 ≤ t → R.input t = cueSched 1 t) ∧ (∀ t, 0 ≤ t → F.input t = cueSched (1 / 2500) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 218, R.pulse t = 0 ∧ F.pulse t = 0) ∧
      (∀ t ∈ Icc (200 : ℝ) 218, ∀ i j, 13 / 20000 ≤ mindRelation (R.state t) i j ∧
        13 / 20000 ≤ mindRelation (F.state t) i j) ∧
      mindActivity (R.state 212) 1 < 1 / 20000 ∧ 1 / 12000 ≤ mindActivity (R.state 218) 1 ∧
      93 / 200 ≤ mindActivity (R.state 218) 0 ∧
      (∀ t ∈ Icc (212 : ℝ) 218, mindActivity (F.state t) 1 < 1 / 20000) ∧
      3 / 10000 ≤ mindActivity (F.state 218) 0 :=
  cue_native D P

end
end MindFormal.A910SearchReturns
