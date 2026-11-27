import MindFormal.Example.A908NativePairs.DepartureNative
import MindTag
set_option linter.style.header false

namespace MindFormal.A908NativePairs
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot

/-- 04.12.3. The instability has the printed finite-horizon positive-noise
departure certificate. Every admitted primitive instance of the completed
identity-response subclass (D) at (7), with any gain 0<m≤1, the zero
action-insensitive world, Y=O=x+v₊-v₋, α=1/10, ι=ω=1/5, ρ=2/5, θ=7/10 and
four original independent Brownian sources with positive amplitudes at
most ε, started at z*+ζe: (4) has a positive root with a real unit
eigenvector of the full derivative J; the complete assembled drift has
L=5 and K₂=16 on the sup box of radius 1/200 (8). For any positive real
eigenvalue μ of J with unit real eigenvector e, H=log 2/μ, ζ and b as in
(9), any 0<δ<1 and ε≤b/√(2H log(8/δ)): on a measurable event of
probability at least 1-8exp(-b²/(2ε²H)) and at least 1-δ, the drivers are
the original innovations, every innovation stays within b through H, the
actual state stays within ζ/8 of z*+ζe^{μt}e on [0,H] (10), never leaves
the box (activity positive, so the zero-floor push is inactive, and the
native pulse is one), ends at least 15ζ/8 from the equilibrium, and the
actual IV and V searches release at their own pauses kρ and kθ. Both
writers, both value limbs and both clocks stay live. Finite departure only. -/
@[clause "04.12" 3]
theorem result_04_12_3_L908 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4)) [IsProbabilityMeasure D.μ]
    {m μ ζ b H εmax δ : ℝ} {e : DepVecState} {ε : Fin 4 → ℝ}
    (P : DepartureProtocol D m μ e ζ ε) (Bd : DepartureBudget m μ e ζ b H) (hb : 0 < b)
    (hε : ∀ j, ε j ≤ εmax) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hεδ : εmax ≤ b / Real.sqrt (2 * H * Real.log (8 / δ))) :
    (∃ μ' : ℝ, 0 < μ' ∧ depChar m μ' = 0 ∧
      depLin m (depVec m μ') = μ' • depVec m μ' ∧ ‖depVec m μ'‖ = 1) ∧
    (∀ s s' : DepVecState, DepState s → DepState s' →
      ‖assembledDrift (depData m) 0 (fun _ ↦ 1) s -
        assembledDrift (depData m) 0 (fun _ ↦ 1) s'‖ ≤ 5 * ‖s - s'‖) ∧
    (∀ h : DepVecState, ‖h‖ ≤ 1 / 200 →
      ‖assembledDrift (depData m) 0 (fun _ ↦ 1) (depStar + h) -
        assembledDrift (depData m) 0 (fun _ ↦ 1) depStar - depLin m h‖ ≤ 16 * ‖h‖ ^ 2) ∧
    D.EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧
      1 - 8 * Real.exp (-b ^ 2 / (2 * εmax ^ 2 * H)) ≤ D.μ.real E ∧ 1 - δ ≤ D.μ.real E ∧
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
  have hm := P.m_pos
  have hm1 := P.m_le
  obtain ⟨μ', hμ', -, hroot⟩ := depChar_root hm
  refine ⟨⟨μ', hμ', hroot, depLin_eigen hm hμ' hroot, depVec_norm hm hμ'⟩, ?_, ?_, ?_⟩
  · intro s s' B B'
    rw [dep_assembled_eq m B, dep_assembled_eq m B']
    exact depFull_lip hm hm1 B B'
  · intro h hh
    have B : DepState (depStar + h) := depState_of_near (by simpa using hh)
    rw [dep_assembled_eq m B, dep_assembled_eq m depStar_mem, depFull_star, sub_zero]
    exact depFull_taylor hm hm1 hh
  obtain ⟨hrun, E, hE, hp, hω⟩ := departure_native D P Bd hb hε
  have hεm : 0 < εmax := (P.ε_pos 0).trans_le (hε 0)
  have hbill := departure_bill Bd.H_pos hεm hδ hδ1 hεδ
  exact ⟨hrun, E, hE, hp, by linarith, hω⟩

end
end MindFormal.A908NativePairs
