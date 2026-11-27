import MindFormal.Run.A640ImaginedGoal.NoBootstrap
import MindTag
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section

/-- 19.68.4; L644. P: the declared pulse-drive family, an original physical
native focus schedule and an unpresented content that has remained unaware
through the time in question. H: the actual awareness guard and its native
empty-history schedule; other contents' pulses remain unrestricted.
C: its own pulse is zero, its direct drive is zero at every value and every
strength, and varying strength creates no incoming II change at the matched
state. Thus its own strength cannot supply its first access. The assertion
permits other contents' earlier pulses to change the pool, learning, input
and subsequent access indirectly; it does not identify those trajectories. -/
@[clause "19.68" 4]
theorem result_19_68_4_L644 {N n : ℕ} {T Λ : Type*} [Fintype Λ]
    (d : MindDriftData (Fin N) n T Λ) (F : (Fin n → T → ℝ) → ℝ)
    (reads : PhysicalNativeReads N n T) (z : ℝ → PhysicalState N n T Λ)
    {H ρ t : ℝ}
    (S : NativeSchedule (fun s ↦ reads.guards true (z s))
      (fun s ↦ reads.scores true (z s)) H ρ) (i : Fin N)
    (hunaware : ∀ s ∈ Set.Icc 0 t, mindActivity (z s).val i < reads.awarenessBar)
    (u : Fin N → ℝ) (hu : u i = 0) :
    nativeFocusPulse S t i = 0 ∧
    (∀ strength, (pulseData d F strength).drive (u i) (nativeFocusPulse S t i)
      (mindValue (z t).val i) = 0) ∧
    ∀ a b j,
      assembledDrift (pulseData d F b) u (nativeFocusPulse S t) (z t).val (.inl (i, j)) =
      assembledDrift (pulseData d F a) u (nativeFocusPulse S t) (z t).val (.inl (i, j)) :=
  no_self_bootstrap d F reads z S i hunaware u hu

end
end MindFormal.A640ImaginedGoal
