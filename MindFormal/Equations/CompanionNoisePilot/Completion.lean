import MindFormal.Equations.AssembledDrift
set_option linter.style.header false

/-! The full declared completion (D). In particular the drive retains its
bounded dependence on both moving value magnitudes at nonzero input.
All diagonal/off-diagonal relations and the full III residual are present. -/

namespace MindFormal.CompanionNoisePilot
noncomputable section
open scoped BigOperators

def pilotDrive (a u q : ℝ) (v : Fin 2 → Unit → ℝ) : ℝ :=
  u + a * q + u / (100 * (1 + u)) *
    ∑ h, (v h ()) ^ 2 / (1 + (v h ()) ^ 2)

@[simp] theorem pilotDrive_zero (a q : ℝ) (v : Fin 2 → Unit → ℝ) :
    pilotDrive a 0 q v = a * q := by simp [pilotDrive]

def pilotTransform : InputTransform where
  ψ z := max z 0
  nonneg _ := le_max_right _ _
  zero_of_nonpos _ h := max_eq_right h
  increasing := by
    intro x hx y hy hxy
    change 0 < x at hx
    change 0 < y at hy
    simpa only [max_eq_left hx.le, max_eq_left hy.le] using hxy

/-- Both ordinary activity constants equal one; the cutoff is explicit. -/
def pilotActivity (g : ℝ) (hg : 0 < g) (hg1 : g < 1) : ActivityParameters :=
  ⟨1, 1, g, by norm_num, by norm_num, hg, hg1⟩

/-- One trace and one value horizon, each of rate one, two equal-rate
value limbs, identity response and fixed strictly positive write gain. -/
def pilotData {N : ℕ} (primary : Fin N) (a m γ g : ℝ)
    (hg : 0 < g) (hg1 : g < 1) : MindDriftData (Fin N) 2 Unit Unit where
  activity := pilotActivity g hg hg1
  transform := pilotTransform
  β := 1 / 2
  η _ := 1
  τ _ := 1
  rate _ := 1
  drive := pilotDrive a
  residue r := γ * r ()
  presence r := r ()
  presenceDerivative _ _ := 1
  reward u _ := u primary
  response δ := δ
  gain _ := m

theorem pilot_presence_rate {N : ℕ} (primary : Fin N) (a m γ g : ℝ)
    (hg : 0 < g) (hg1 : g < 1) (s : MindState (Fin N) 2 Unit Unit) (i : Fin N) :
    assembledPresenceRate (pilotData primary a m γ g hg hg1) s i =
      mindActivity s i - mindTrace s i () := by
  simp [assembledPresenceRate, pilotData]

/-- At the actual zero world input, the retained magnitude term vanishes. -/
theorem pilot_raw_zero {N : ℕ} (primary : Fin N) (a m γ g : ℝ)
    (hg : 0 < g) (hg1 : g < 1) (s : MindState (Fin N) 2 Unit Unit)
    (q : Fin N → ℝ) (i : Fin N) :
    assembledInputs (pilotData primary a m γ g hg hg1) 0 q s i =
      max (a * q i + γ * mindTrace s i () +
        ∑ j, mindRelation s i j * mindActivity s j) 0 := by
  simp [assembledInputs, rawInput, pilotData, pilotTransform]

/-- The complete relation writer, with both prediction error and binding. -/
theorem pilot_relation {N : ℕ} (primary : Fin N) (a m γ g : ℝ)
    (hg : 0 < g) (hg1 : g < 1) (s : MindState (Fin N) 2 Unit Unit)
    (q : Fin N → ℝ) (i j : Fin N) :
    assembledDrift (pilotData primary a m γ g hg hg1) 0 q s (.inl (i,j)) =
      m * ((1 / 2) * mindTrace s j () *
        (a * q i - ∑ l, mindRelation s i l * mindActivity s l) +
        (1 / 2) * mindActivity s i * (mindTrace s j () - mindRelation s i j)) := by
  simp only [assembledDrift, Sum.elim_inl, pilotData, Pi.zero_apply, pilotDrive_zero]
  ring

/-- III retains every content, its actual D4 derivative and both limbs. -/
theorem pilot_value {N : ℕ} (primary : Fin N) (a m γ g : ℝ)
    (hg : 0 < g) (hg1 : g < 1) (s : MindState (Fin N) 2 Unit Unit)
    (q : Fin N → ℝ) (i : Fin N) (h : Fin 2) :
    assembledDrift (pilotData primary a m γ g hg hg1) 0 q s
      (.inr (.inr (.inl (i,h,())))) =
      mindTrace s i () * ∑ j,
        (mindActivity s j - 2 * mindTrace s j ()) * mindValue s j h () := by
  simp [assembledDrift, assembledResidual, pilotData, assembledPresenceRate,
    sub_sub, two_mul]

theorem pilot_one_relation (a m γ : ℝ) (s : MindState (Fin 1) 2 Unit Unit)
    (q : Fin 1 → ℝ) :
    assembledDrift (pilotData 0 a m γ (1 / 5) (by norm_num) (by norm_num)) 0 q s
      (.inl (0,0)) = m / 2 *
        (mindTrace s 0 () * a * q 0 + mindActivity s 0 * mindTrace s 0 () -
          mindActivity s 0 * (mindTrace s 0 () + 1) * mindRelation s 0 0) := by
  rw [pilot_relation]
  simp only [Fin.sum_univ_one]
  ring

theorem pilot_one_value (a m γ : ℝ) (s : MindState (Fin 1) 2 Unit Unit)
    (q : Fin 1 → ℝ) (h : Fin 2) :
    assembledDrift (pilotData 0 a m γ (1 / 5) (by norm_num) (by norm_num)) 0 q s
      (.inr (.inr (.inl (0,h,())))) =
      mindTrace s 0 () * (mindActivity s 0 - 2 * mindTrace s 0 ()) *
        mindValue s 0 h () := by
  rw [pilot_value]
  simp only [Fin.sum_univ_one]
  ring

end
end MindFormal.CompanionNoisePilot
