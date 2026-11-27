import MindFormal.Run.A908NativePairs.DepartureTube
import MindFormal.Run.CompanionNoisePilot.OneNoise
import MindFormal.Run.EvaluatedGlobalRun
import MindFormal.Tools.CompanionNoisePilot.MeasurableCore
set_option linter.style.header false

/-! 04.12 (N), (9)–(10) on the primitive stochastic data: the completed
identity-response subclass with four original independent positive
Brownian sources (activity, relation and the two value limbs), zero-only
activity reflection, the actual native IV/V searches and the start
z*+ζe. The finite-noise event E_b(H) is the original-source tube; its
failure is at most 8exp(-b²/(2ε²H)), and on it the pathwise certificate
holds. No path, record, pulse or success event is an input. -/

namespace MindFormal.A908NativePairs
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The printed departure protocol: (D) at (7) with gain 0<m≤1, zero
action-insensitive world, Y=O=x+v₊-v₋ with α=1/10, ι=ω=1/5, ρ=2/5,
θ=7/10, the original four-source independent matrix with positive
amplitudes, and the deterministic start z*+ζe. -/
structure DepartureProtocol (D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4))
    (m μ : ℝ) (e : DepVecState) (ζ : ℝ) (ε : Fin 4 → ℝ) : Prop where
  m_pos : 0 < m
  m_le : m ≤ 1
  data : D.data = depData m
  world : ∀ t h ω, D.world t h ω = 0
  reads : D.reads = pilotReads 1 (1 / 10) (1 / 5) (1 / 5)
  focus_pause : D.pause true = 2 / 5
  action_pause : D.pause false = 7 / 10
  matrix : D.noise.matrix = oneMatrix ε
  ε_pos : ∀ j, 0 < ε j
  start : ∀ ω, (D.start ω).val = depBar e μ ζ 0
  sources : BrownianFiltration D.μ D.filtration D.noise.brownian

variable {D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4)} {m μ ζ : ℝ} {e : DepVecState}
  {ε : Fin 4 → ℝ}

theorem DepartureProtocol.setup (P : DepartureProtocol D m μ e ζ ε) (ω : Ω) :
    DepartureSetup (D.globalData ω) m := by
  classical
  refine ⟨P.m_pos, P.m_le, P.data, ?_, P.reads, P.focus_pause, P.action_pause⟩
  intro t
  change (if D.Good ω then D.world (max t 0) _ ω else 0) = 0
  rw [P.world]
  split_ifs <;> rfl

theorem DepartureProtocol.state_zero (P : DepartureProtocol D m μ e ζ ε) (ω : Ω) :
    (D.globalData ω).state 0 = depBar e μ ζ 0 := by
  rw [physicalGlobal_state_zero]
  exact P.start ω

/-- The four original sources are complete: the native run satisfies
every field of I--V and D4 with its supplied noise. -/
theorem DepartureProtocol.complete_run (P : DepartureProtocol D m μ e ζ ε) :
    D.EvaluatedCompleteRun := by
  apply physicalBrownian_evaluatedCompleteRun
  intro r _
  simpa [P.data, pilotData, presenceDifferential] using
    (hasFDerivAt_apply () r).hasFDerivWithinAt

/-- On the original-source tube every innovation, all five coordinates,
stays below b through H. -/
theorem departure_driver_tube (P : DepartureProtocol D m μ e ζ ε) {H : ℝ≥0} {b : ℝ} (ω : Ω)
    (htube : ω ∈ rawTube D.noise.brownian ε H b) (hb : 0 ≤ b) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |(D.globalData ω).driver t.toNNReal c| ≤ b := by
  classical
  intro t ht c
  have hle : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hb' (j : Fin 4) : |ε j * D.noise.brownian j t.toNNReal ω| ≤ b :=
    (htube j t.toNNReal hle).le
  by_cases hg : D.Good ω
  · have he : (D.globalData ω).driver t.toNNReal c =
        constantLoading (oneMatrix ε) D.noise.brownian t.toNNReal ω c := by
      simp only [PhysicalNoiseData.globalData, hg, dite_eq_left, ite_true, ContinuousMap.coe_mk]
      change constantLoading D.noise.matrix D.noise.brownian t.toNNReal ω c = _
      rw [P.matrix]
    rw [he]
    clear he
    revert c
    apply dep_coord_cases
    · simpa [constantLoading, oneMatrix, Fin.sum_univ_four] using hb' 1
    · simpa [constantLoading, oneMatrix, Fin.sum_univ_four] using hb' 0
    · intro h
      fin_cases h
      · simpa [constantLoading, oneMatrix, Fin.sum_univ_four] using hb' 2
      · simpa [constantLoading, oneMatrix, Fin.sum_univ_four] using hb' 3
    · simpa [constantLoading, oneMatrix, Fin.sum_univ_four] using hb
  · simp [PhysicalNoiseData.globalData, hg, hb]

/-- (N): the explicit finite-noise bill, and its δ form. -/
theorem departure_bill {b H εmax δ : ℝ} (hH : 0 < H) (hε : 0 < εmax)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hεδ : εmax ≤ b / Real.sqrt (2 * H * Real.log (8 / δ))) :
    8 * Real.exp (-b ^ 2 / (2 * εmax ^ 2 * H)) ≤ δ := by
  have hL : 0 < Real.log (8 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hq : 0 < 2 * H * Real.log (8 / δ) := by positivity
  have hs : 0 < Real.sqrt (2 * H * Real.log (8 / δ)) := Real.sqrt_pos.mpr hq
  have h1 : εmax * Real.sqrt (2 * H * Real.log (8 / δ)) ≤ b := by
    rwa [le_div_iff₀ hs] at hεδ
  have h2 : εmax ^ 2 * (2 * H * Real.log (8 / δ)) ≤ b ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, Real.sq_sqrt hq.le] at this
  have h3 : Real.log (8 / δ) ≤ b ^ 2 / (2 * εmax ^ 2 * H) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h4 : Real.exp (-b ^ 2 / (2 * εmax ^ 2 * H)) ≤ δ / 8 := by
    calc Real.exp (-b ^ 2 / (2 * εmax ^ 2 * H)) ≤ Real.exp (-Real.log (8 / δ)) := by
          apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
      _ = δ / 8 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  linarith

/-- The whole native departure: on a measurable event of probability at
least 1-8exp(-b²/(2ε²H)) built from the original sources, the drivers are
the original noise and the pathwise certificate (10) holds. -/
theorem departure_native (D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4))
    [IsProbabilityMeasure D.μ] {m μ ζ b H εmax : ℝ} {e : DepVecState} {ε : Fin 4 → ℝ}
    (P : DepartureProtocol D m μ e ζ ε) (Bd : DepartureBudget m μ e ζ b H) (hb : 0 < b)
    (hε : ∀ j, ε j ≤ εmax) :
    D.EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧
      1 - 8 * Real.exp (-b ^ 2 / (2 * εmax ^ 2 * H)) ≤ D.μ.real E ∧
      ∀ ω ∈ E,
        (∀ t, (D.globalData ω).driver t = D.driver.path t ω) ∧
        (∀ t ∈ Icc 0 H, ∀ c, |(D.globalData ω).driver t.toNNReal c| ≤ b) ∧
        (∀ t ∈ Icc 0 H, ‖(D.globalData ω).state t - depBar e μ ζ t‖ ≤ ζ / 8) ∧
        (∀ t ∈ Icc 0 H, ‖(D.globalData ω).state t - depStar‖ ≤ 17 / 8 * ζ ∧
          DepState ((D.globalData ω).state t) ∧ (D.globalData ω).pulse t = (fun _ ↦ 1) ∧
          0 < mindActivity ((D.globalData ω).state t) 0) ∧
        15 / 8 * ζ ≤ ‖(D.globalData ω).state H - depStar‖ ∧
        (∀ k : ℕ, (k : ℝ) * (2 / 5) ≤ H →
          (((D.globalData ω).native H true).search k).event = some ((k : ℝ) * (2 / 5), 0)) ∧
        (∀ k : ℕ, (k : ℝ) * (7 / 10) ≤ H →
          (((D.globalData ω).native H false).search k).event =
            some ((k : ℝ) * (7 / 10), 0)) := by
  have hH := Bd.H_pos
  let Hn : ℝ≥0 := ⟨H, hH.le⟩
  have hεm : 0 < εmax := (P.ε_pos 0).trans_le (hε 0)
  have hm : MeasurableSet {ω | D.Good ω} :=
    (D.filtration.le 0) _ (physicalBrownian_good_measurable D)
  have hbill := finite_tube_failure_uniform D.noise.brownian P.sources.brownian ε P.ε_pos
    εmax hεm hε Hn (by change (0 : ℝ) < H; exact hH) b hb
  obtain ⟨E, hE, hp, hs⟩ := measurable_success_core D.μ
    (rawTube D.noise.brownian ε Hn b) {ω | D.Good ω} hm (physicalBrownian_good_ae D) _
    (by simpa [Hn] using hbill)
  have hHn : ((Hn : ℝ≥0) : ℝ) = H := rfl
  rw [hHn] at hp
  refine ⟨P.complete_run, E, hE, by linarith, ?_⟩
  intro ω hω
  have hg : D.Good ω := (hs hω).2
  have hi (t : ℝ≥0) : (D.globalData ω).driver t = D.driver.path t ω := by
    simp [PhysicalNoiseData.globalData, hg]
  have hn := departure_driver_tube P (H := Hn) ω (hs hω).1 hb.le
  have hc := dep_certificate (P.setup ω) Bd (P.state_zero ω) hn
  exact ⟨hi, hn, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

end
end MindFormal.A908NativePairs
