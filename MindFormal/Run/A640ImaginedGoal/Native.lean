import MindFormal.Run.A640ImaginedGoal.Matched
import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Run.A595Carried.PreAct
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem native_pulse_of_event {N : ℕ} {g v : ℝ → Fin N → ℝ} {H ρ a t : ℝ}
    (S : NativeSchedule g v H ρ) {k : ℕ} {w : Fin N}
    (he : (S.search k).event = some (a, w)) (hat : a ≤ t) (ht : t < a + ρ) :
    nativeFocusPulse S t = onlyPulse w := by
  funext i
  have hi : (∃ m s, (S.search m).event = some (s, i) ∧ s ≤ t ∧ t < s + ρ) ↔ i = w := by
    constructor
    · rintro ⟨m, s, hm, hst, hts⟩
      rcases lt_trichotomy m k with hmk | hmk | hkm
      · have hh := native_event_separated S hmk hm he
        exfalso
        linarith
      · subst m
        exact congrArg Prod.snd (Option.some.inj (hm.symm.trans he))
      · have hh := native_event_separated S hkm he hm
        exfalso
        linarith
    · intro h
      subst i
      exact ⟨k, a, he, hat, ht⟩
  simp only [nativeFocusPulse, onlyPulse, hi]
  split_ifs <;> rfl

theorem native_pulse_before_first {N : ℕ} {g v : ℝ → Fin N → ℝ} {H ρ a t : ℝ}
    (S : NativeSchedule g v H ρ) {w : Fin N}
    (he : (S.search 0).event = some (a, w)) (ht : t < a) : nativeFocusPulse S t = 0 := by
  funext i
  have hn : ¬ ∃ k s, (S.search k).event = some (s, i) ∧ s ≤ t ∧ t < s + ρ := by
    rintro ⟨k, s, hs, hst, _⟩
    have hh := A595Carried.native_before_first S he k s i hs
    linarith
  simp [nativeFocusPulse, hn]

/-- An actual IV pulse has an attained awareness guard at its own native
event. An unaware content therefore has no pulse of its own in its past.
Pulses of other contents are deliberately unrestricted. -/
theorem unaware_native_pulse {N n : ℕ} {T Λ : Type*}
    (R : PhysicalNativeReads N n T) (z : ℝ → PhysicalState N n T Λ)
    {H ρ t : ℝ}
    (S : NativeSchedule (fun s ↦ R.guards true (z s))
      (fun s ↦ R.scores true (z s)) H ρ) (i : Fin N)
    (hunaware : ∀ s ∈ Icc 0 t, mindActivity (z s).val i < R.awarenessBar) :
    nativeFocusPulse S t i = 0 := by
  have hn : ¬ ∃ k s, (S.search k).event = some (s, i) ∧ s ≤ t ∧ t < s + ρ := by
    rintro ⟨k, s, hs, hst, _⟩
    have hq := ((S.search k).attained s i hs).2.2
    change 0 ≤ min (mindActivity (z s).val i - R.awarenessBar) _ at hq
    have ha := (le_min_iff.mp hq).1
    have hs0 : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg k) S.positive_pause.le).trans
      (native_event_time_lower S k s i hs)
    linarith [hunaware s ⟨hs0, hst⟩]
  simp [nativeFocusPulse, hn]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem native_path_physical (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : A) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (hp : PhysicalMindState (r.path a t.toNNReal ω)) :
    ((retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg t).val =
      r.path a t.toNNReal ω := by
  rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem H.coe_nonneg _ ht]
  exact physicalRetract_of_physical hp

end
end MindFormal.A640ImaginedGoal
