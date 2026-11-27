import MindFormal.Run.A640ImaginedGoal.Native
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set

/-- An unaware, unpresented content has no native pulse and hence zero
direct drive at every pulse strength. Its incoming II increment is zero at
the matched state. This does not suppress other contents' pulses: those can
change the shared pool and the later access indirectly. -/
theorem no_self_bootstrap {N n : ℕ} {T Λ : Type*} [Fintype Λ]
    (d : MindDriftData (Fin N) n T Λ) (F : (Fin n → T → ℝ) → ℝ)
    (reads : PhysicalNativeReads N n T) (z : ℝ → PhysicalState N n T Λ)
    {H ρ t : ℝ}
    (S : NativeSchedule (fun s ↦ reads.guards true (z s))
      (fun s ↦ reads.scores true (z s)) H ρ) (i : Fin N)
    (hunaware : ∀ s ∈ Icc 0 t, mindActivity (z s).val i < reads.awarenessBar)
    (u : Fin N → ℝ) (hu : u i = 0) :
    nativeFocusPulse S t i = 0 ∧
    (∀ strength, (pulseData d F strength).drive (u i) (nativeFocusPulse S t i)
      (mindValue (z t).val i) = 0) ∧
    ∀ a b j,
      assembledDrift (pulseData d F b) u (nativeFocusPulse S t) (z t).val (.inl (i, j)) =
      assembledDrift (pulseData d F a) u (nativeFocusPulse S t) (z t).val (.inl (i, j)) := by
  have hq := unaware_native_pulse reads z S i hunaware
  refine ⟨hq, ?_, ?_⟩
  · intro strength
    rw [hu, hq]
    exact absent_drive d F strength _
  · intro a b j
    apply sub_eq_zero.mp
    rw [matched_writer d F a b u (nativeFocusPulse S t) (z t).val i j, hq]
    ring

end
end MindFormal.A640ImaginedGoal
