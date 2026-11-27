import MindFormal.Equations.A876HistoryRepair.ClockMember

set_option linter.style.header false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set
open scoped NNReal

theorem clock_reward (u : Fin 2 → ℝ) (b : Fin 2) :
    clockMind.drift.reward u b = if b = 0 then u 1 else 0 := by
  change (∑ i : {i : Fin 2 // i ∈ Finset.univ},
    (clockData.delivery b i.val : ℝ) * u i.val) = _
  let e : {i : Fin 2 // i ∈ Finset.univ} ≃ Fin 2 :=
    ⟨Subtype.val,fun i ↦ ⟨i,Finset.mem_univ i⟩,fun i ↦ by cases i; rfl,fun _ ↦ rfl⟩
  have he := e.sum_comp (fun i ↦ (clockData.delivery b i : ℝ) * u i)
  change (∑ i : {i : Fin 2 // i ∈ Finset.univ},
    (clockData.delivery b i.val : ℝ) * u i.val) =
    ∑ i : Fin 2, (clockData.delivery b i : ℝ) * u i at he
  rw [he]
  fin_cases b <;> norm_num [clockData,Fin.sum_univ_two]

theorem clock_presence_rate (s : ClockState)
    (hp : ∀ i, plateauPresence (mindTrace s i) = 1 ∧
      canonicalPresenceGradient plateauPresence (mindTrace s i) = 0) (i : Fin 2) :
    assembledPresenceRate clockMind.drift s i = 0 := by
  change (∑ l, canonicalPresenceGradient plateauPresence (mindTrace s i) l *
    clockMind.drift.rate l * (mindActivity s i - mindTrace s i l)) = 0
  simp [hp i |>.2]

/-- Exact III in the finite plateau window. All contents in its
residual remain present, and the reward is the declared primary channel. -/
theorem clock_value_drift (u q : Fin 2 → ℝ) (s : ClockState)
    (hp : ∀ i, plateauPresence (mindTrace s i) = 1 ∧
      canonicalPresenceGradient plateauPresence (mindTrace s i) = 0)
    (i : Fin 2) (b : Fin 2) :
    assembledDrift clockMind.drift u q s (.inr (.inr (.inl (i,b,())))) =
      (if b = 0 then u 1 else 0) - (mindValue s 0 b () + mindValue s 1 b ()) := by
  have hc (j : Fin 2) : clockMind.drift.presence (mindTrace s j) = 1 := (hp j).1
  have hd (j : Fin 2) : assembledPresenceRate clockMind.drift s j = 0 :=
    clock_presence_rate s hp j
  change clockMind.drift.presence (mindTrace s i) * clockMind.drift.η b *
    clockMind.drift.response (assembledResidual clockMind.drift u s ()) b = _
  rw [hc]
  have hη : clockMind.drift.η b = 1 := by
    norm_num [clockMind,EquationInstance.drift,RationalMind.toInstance,clockData]
  rw [hη,one_mul,one_mul]
  have hresp (z : Fin 2 → ℝ) : clockMind.drift.response z b = z b := by
    fin_cases b <;> norm_num [clockMind,EquationInstance.drift,RationalMind.toInstance,
      clockData,Fin.sum_univ_two]
  rw [hresp]
  have hτ : clockMind.drift.τ () = 1 := by
    norm_num [clockMind,EquationInstance.drift,RationalMind.toInstance,clockData]
  simp only [assembledResidual,clock_reward,hc,hd,hτ,div_one,zero_sub,Fin.sum_univ_two]
  ring

theorem clock_read_drift (u q : Fin 2 → ℝ) (s : ClockState)
    (hp : ∀ i, plateauPresence (mindTrace s i) = 1 ∧
      canonicalPresenceGradient plateauPresence (mindTrace s i) = 0) (i : Fin 2) :
    clockRead (assembledDrift clockMind.drift u q s) i =
      u 1 - (clockRead s 0 + clockRead s 1) := by
  unfold clockRead mindValue
  rw [clock_value_drift u q s hp,clock_value_drift u q s hp]
  norm_num
  unfold mindValue
  ring

end
end MindFormal.A876HistoryRepair
