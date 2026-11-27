import MindFormal.Example.A617PaperConsumers.FormationBase

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

theorem regular {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    PresenceIndependentRegularity (mind ε s).drift := by
  let A := base.admission base_admissible hs
  refine {A.regular with
    drive := fun q _ ↦ drive_branch_regular q
    gain := gain_regular ε
    drive_growth := ?_
    gain_bound := ?_}
  · refine ⟨2, by norm_num, fun u hu q hq v ↦ ?_⟩
    have h := drive_bounds hu hq v
    change |drive u q v| ≤ _
    rw [abs_of_nonneg (hu.trans h.1)]
    nlinarith [norm_nonneg v]
  · refine ⟨(1 + ε) / 100, by positivity, fun z hz ↦ ?_⟩
    have h := gain_bounds hε.le z hz
    change |gain ε z| ≤ _
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) h.1)]
    exact h.2

/-- Admission is primitive: full signed relation/value space, x-only reflection,
two unequal positive value rates and every original nontrace innovation.
There is no trajectory, table, event or enclosure premise. -/
theorem admitted {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    InstanceAdmission (mind ε s) := by
  let A := base.admission base_admissible hs
  refine {A with
    regular := regular hε hs
    drive_bounded_lipschitz := drive_regular
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hu hq v).1
    drive_input_monotone := fun q _ v ↦ drive_input_mono q v
    drive_attended := fun u _ v ↦ drive_attended u v
    drive_magnitude_monotone := fun u hu q hq v w h ↦
      drive_magnitude_mono hu hq h
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by norm_num [mind, drive, Saturation.ratio]
    gain_positive := fun z hz ↦ lt_of_lt_of_le (by norm_num) (gain_bounds hε.le z hz).1
    gain_monotone := gain_mono hε.le}
  intro u hu q hq v b t
  refine ⟨u + 201 / 10000, fun r ↦ ?_⟩
  have hall (w : Values) : |drive u q w| ≤ u + 201 / 10000 := by
    have h := drive_bounds hu hq w
    exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  exact hall _

theorem noise_positive {ε s : ℝ} (hs : 0 < s)
    (z : InstanceArguments 6 2 Unit Unit) :
    (∀ i, 0 < (mind ε s).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i j, 0 < (mind ε s).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
    (∀ i b t, 0 < (mind ε s).amplitude z (.inr (.inr (.inl (i, b, t))))
      (.inr (.inr (.inl (i, b, t))))) := by
  simpa [mind, RationalMind.toInstance, base, loading] using
    (show (∀ _ : Fin 6, 0 < s) ∧ (∀ _ _ : Fin 6, 0 < s) ∧
      (∀ (_ : Fin 6) (_ : Fin 2) (_ : Unit), 0 < s) from
      ⟨fun _ ↦ hs, fun _ _ ↦ hs, fun _ _ _ ↦ hs⟩)

def start : PhysicalState 6 2 Unit Unit :=
  ⟨fun c ↦ (initial c : ℝ), by
    constructor <;> intros <;> simp [initial, mindActivity, mindTrace]⟩

theorem independent_noise_count :
    Fintype.card ((Fin 6 × Fin 6) ⊕ (Fin 6 ⊕ (Fin 6 × Fin 2 × Unit))) = 54 := by
  norm_num

end
end MindFormal.A617PaperConsumers.Formation
