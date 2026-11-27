import MindFormal.Example.A908NativePairs.PersistNative
import MindTag
set_option linter.style.header false

namespace MindFormal.A908NativePairs
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot

/-- 05.20.1. Value-sensitive drive and attention can improve a thought's
persistence at its rival's expense, but the equations do not require that
ordering. One admitted instance of the shared family (D(u,q,v)=u+q(1/2+
v²/(1+v²)), Y=O=x+v, eight original positive-amplitude sources, zero world
input) and three synchronously coupled runs from the same preparation
(activities and traces 6/5 and 3/10, no links, rival value 7/4) that differ
only in the thought's initial value: 3 (A), 1 (B), -3 (C). On a measurable
event of probability at least 1-16exp(-25), with the original innovations:
A's actual IV selects the thought at every release through 2; B's selects
it at 0 and the rival at ρ=1; C's selects the rival at every release.
Help at the rival's expense (|3|>|1|): at D=2 the thought is usable at 3/10
in A and not in B, while the rival is usable in B and not in A. No required
order (|-3|>|1|): C's larger value magnitude leaves the thought strictly
less active and the rival strictly more active than in B. -/
@[clause "05.20" 1]
theorem result_05_20_1_L908 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) [IsProbabilityMeasure D.μ]
    {ε : Fin 8 → ℝ} (P : PersProtocol D ε) :
    (∀ ω v₀ v₁, ((persRun D v₀ v₁).start ω).val = persStart v₀ v₁) ∧
    (∀ c : RespIndex, (∀ k u, c ≠ .inr (.inr (.inl (0, k, u)))) →
      persStart 3 (7 / 4) c = persStart 1 (7 / 4) c ∧ persStart (-3) (7 / 4) c
          = persStart 1 (7 / 4) c) ∧
    (persRun D 3 (7 / 4)).EvaluatedCompleteRun ∧ (persRun D 1 (7 / 4)).EvaluatedCompleteRun ∧
    (persRun D (-3) (7 / 4)).EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 16 * Real.exp (-25) ≤ D.μ.real E ∧ ∀ ω ∈ E,
      (∀ v₀ v₁ t, ((persRun D v₀ v₁).globalData ω).driver t = D.driver.path t ω) ∧
      (∀ k : ℕ, (k : ℝ) ≤ 2 →
        ((((persRun D 3 (7 / 4)).globalData ω).native 2 true).search k).event = some ((k : ℝ), 0)) ∧
      ((((persRun D 1 (7 / 4)).globalData ω).native 2 true).search 0).event = some (0, 0) ∧
      ((((persRun D 1 (7 / 4)).globalData ω).native 2 true).search 1).event = some (1, 1) ∧
      (∀ k : ℕ, (k : ℝ) ≤ 2 →
        ((((persRun D (-3) (7 / 4)).globalData ω).native 2 true).search k).event
            = some ((k : ℝ), 1)) ∧
      (3 / 10 ≤ mindActivity (((persRun D 3 (7 / 4)).globalData ω).state 2) 0 ∧
        mindActivity (((persRun D 3 (7 / 4)).globalData ω).state 2) 1 < 3 / 10 ∧
        mindActivity (((persRun D 1 (7 / 4)).globalData ω).state 2) 0 < 3 / 10 ∧
        3 / 10 ≤ mindActivity (((persRun D 1 (7 / 4)).globalData ω).state 2) 1) ∧
      (mindActivity (((persRun D (-3) (7 / 4)).globalData ω).state 2) 0 <
          mindActivity (((persRun D 1 (7 / 4)).globalData ω).state 2) 0 ∧
        mindActivity (((persRun D 1 (7 / 4)).globalData ω).state 2) 1 <
          mindActivity (((persRun D (-3) (7 / 4)).globalData ω).state 2) 1) := by
  obtain ⟨hrun, E, hE, hp, hω⟩ := pers_native D P
  refine ⟨fun _ _ _ ↦ rfl, ?_, hrun _ _, hrun _ _, hrun _ _, E, hE, hp, fun ω h ↦ ?_⟩
  · intro c hc
    rcases c with _ | _ | ⟨a, k, u⟩ | _
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · have ha : a ≠ 0 := fun h ↦ hc k u (by rw [h])
      simp [persStart, ha]
    · exact ⟨rfl, rfl⟩
  have B := hω ω h
  refine ⟨B.drivers, B.A_events, B.B_events.1, B.B_events.2, B.C_events, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals linarith [B.A0, B.A1, B.B0.1, B.B0.2, B.B1.1, B.B1.2, B.C0, B.C1]

/-- 05.20.6. More refresh drive can raise the usable maximum at fixed
preparation, required activity and return policy. In the same bank, two
synchronously coupled runs from the same preparation (rival value -3, so
the rival never qualifies) differ only in the thought's initial value, 0
(E) or 3 (F). On a measurable event of probability at least 1-16exp(-25):
both actual IV searches select the thought at every release through 2
(the same return policy); throughout [0,2] the thought is attended in both
and its actual refresh drive is strictly larger in F; at required activity
2/5 the usable count at D=2 crosses the next integer, 0 in E and 1 in F. -/
@[clause "05.20" 6]
theorem result_05_20_6_L908 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) [IsProbabilityMeasure D.μ]
    {ε : Fin 8 → ℝ} (P : PersProtocol D ε) :
    (∀ ω v₀ v₁, ((persRun D v₀ v₁).start ω).val = persStart v₀ v₁) ∧
    (persRun D 0 (-3)).EvaluatedCompleteRun ∧ (persRun D 3 (-3)).EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 16 * Real.exp (-25) ≤ D.μ.real E ∧ ∀ ω ∈ E,
      (∀ v₀ v₁ t, ((persRun D v₀ v₁).globalData ω).driver t = D.driver.path t ω) ∧
      (∀ k : ℕ, (k : ℝ) ≤ 2 →
        ((((persRun D 0 (-3)).globalData ω).native 2 true).search k).event = some ((k : ℝ), 0) ∧
        ((((persRun D 3 (-3)).globalData ω).native 2 true).search k).event = some ((k : ℝ), 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ((persRun D 0 (-3)).globalData ω).pulse t 0 = 1 ∧
        ((persRun D 3 (-3)).globalData ω).pulse t 0 = 1 ∧
        persDrive (((persRun D 0 (-3)).globalData ω).state t)
            (((persRun D 0 (-3)).globalData ω).pulse t) 0 <
          persDrive (((persRun D 3 (-3)).globalData ω).state t)
            (((persRun D 3 (-3)).globalData ω).pulse t) 0) ∧
      persCount (((persRun D 0 (-3)).globalData ω).state 2) (2 / 5) = 0 ∧
      persCount (((persRun D 3 (-3)).globalData ω).state 2) (2 / 5) = 1 := by
  obtain ⟨hrun, E, hE, hp, hω⟩ := pers_native D P
  refine ⟨fun _ _ _ ↦ rfl, hrun _ _, hrun _ _, E, hE, hp, fun ω h ↦ ?_⟩
  have B := hω ω h
  refine ⟨B.drivers, fun k hk ↦ ⟨B.E_events k hk, B.F_events k hk⟩,
    fun t ht ↦ ⟨(B.EF_pulse t ht).1, (B.EF_pulse t ht).2, B.EF_drive t ht⟩,
    persCount_zero (by linarith [B.E0]) (by linarith [B.E1]),
    persCount_one (by linarith [B.F0]) (by linarith [B.F1])⟩

/-- 05.20.7. Excessive concentration on one thought can decrease the usable
count. In the same bank, from the same preparation: run A (thought value 3)
concentrates every actual IV release through 2 on the thought, while run B
(thought value 1) has the feasible two-item native cycle, the thought at
release 0 and the rival at ρ=1. On a measurable event of probability at
least 1-16exp(-25), with the original innovations and all preparation,
target and error allowances, the same usable-count test at required
activity 1/5 at D=2 counts strictly fewer items under concentration: 1 in
A against 2 in B. -/
@[clause "05.20" 7]
theorem result_05_20_7_L908 {Ω : Type*} [MeasurableSpace Ω]
    (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) [IsProbabilityMeasure D.μ]
    {ε : Fin 8 → ℝ} (P : PersProtocol D ε) :
    (∀ ω v₀ v₁, ((persRun D v₀ v₁).start ω).val = persStart v₀ v₁) ∧
    (persRun D 3 (7 / 4)).EvaluatedCompleteRun ∧ (persRun D 1 (7 / 4)).EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 16 * Real.exp (-25) ≤ D.μ.real E ∧ ∀ ω ∈ E,
      (∀ v₀ v₁ t, ((persRun D v₀ v₁).globalData ω).driver t = D.driver.path t ω) ∧
      (∀ k : ℕ, (k : ℝ) ≤ 2 →
        ((((persRun D 3 (7 / 4)).globalData ω).native 2 true).search k).event = some ((k : ℝ), 0)) ∧
      ((((persRun D 1 (7 / 4)).globalData ω).native 2 true).search 0).event = some (0, 0) ∧
      ((((persRun D 1 (7 / 4)).globalData ω).native 2 true).search 1).event = some (1, 1) ∧
      persCount (((persRun D 3 (7 / 4)).globalData ω).state 2) (1 / 5) = 1 ∧
      persCount (((persRun D 1 (7 / 4)).globalData ω).state 2) (1 / 5) = 2 := by
  obtain ⟨hrun, E, hE, hp, hω⟩ := pers_native D P
  refine ⟨fun _ _ _ ↦ rfl, hrun _ _, hrun _ _, E, hE, hp, fun ω h ↦ ?_⟩
  have B := hω ω h
  exact ⟨B.drivers, B.A_events, B.B_events.1, B.B_events.2,
    persCount_one (by linarith [B.A0]) (by linarith [B.A1]),
    persCount_two (by linarith [B.B0.1]) (by linarith [B.B1.1])⟩

end
end MindFormal.A908NativePairs
