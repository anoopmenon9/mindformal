import MindFormal.Example.AstraCarried.BatteryReads
import MindFormal.Example.AstraCarried.IdealActivity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

/-- Transfer the whole ideal read, including rejection during the cue
pulse and simultaneous retention after it. All inequalities have enough
clearance for the subsequent positive-gain, positive-noise enclosure. -/
theorem pulse_reference_margins (P : Parameters) (S : Finset (Fin N))
    {seed U τ α η : ℝ} (hs : 0 ≤ seed) (hU : 0 ≤ U) (_hτ : 0 ≤ τ)
    (_hη : 0 ≤ η) (hηα : η < α) (V : Fin N → ℝ) (hV : ∀ i, 0 ≤ V i)
    (W W₀ : RelationBank N) (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i)
    (H : ℝ≥0) (hτH : τ ≤ H) (s : ReadSpec N) (hhold : τ ≤ s.holdFrom)
    (hmiss : ∀ i ∈ s.miss, i ∉ S)
    (good : ∀ i ∈ s.hit, α + 2 * η ≤
      idealActivity P W₀ V hV (cueActivity S seed) (cueActivity_nonnegative S hs) (H - τ) i)
    (bad : ∀ t ∈ Icc 0 ((H : ℝ) - τ), ∀ i ∈ s.miss,
      idealActivity P W₀ V hV (cueActivity S seed) (cueActivity_nonnegative S hs) t i + 2 * η < α)
    (retain : ∀ t ∈ Icc 0 ((H : ℝ) - τ), s.holdFrom - τ ≤ t → ∀ i ∈ s.retain,
      α + 2 * η ≤ idealActivity P W₀ V hV (cueActivity S seed)
        (cueActivity_nonnegative S hs) t i)
    (pulse : ∀ t ∈ Icc 0 τ, ∀ i ∉ S,
      mindActivity (((Calendar.pulseThen (cueActivity S U) V
        (cueActivity_nonnegative S hU) hV τ).reference P
        ⟨blankState W r, blankState_physical W r hr⟩).state t) i = 0)
    (close : ∀ t ∈ Icc 0 ((H : ℝ) - τ), ∀ i,
      |mindActivity (((Calendar.pulseThen (cueActivity S U) V
        (cueActivity_nonnegative S hU) hV τ).reference P
        ⟨blankState W r, blankState_physical W r hr⟩).state (τ + t)) i -
        idealActivity P W₀ V hV (cueActivity S seed) (cueActivity_nonnegative S hs) t i| < η / 2) :
    s.margin H α η (referencePath
      (Calendar.pulseThen (cueActivity S U) V (cueActivity_nonnegative S hU) hV τ) P
      ⟨blankState W r, blankState_physical W r hr⟩ H) := by
  let C := Calendar.pulseThen (cueActivity S U) V (cueActivity_nonnegative S hU) hV τ
  let z : PhysicalState N 1 Unit Unit := ⟨blankState W r, blankState_physical W r hr⟩
  have he (t : ℝ) : τ+(t-τ) = t := by ring
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hh := abs_lt.mp (close (H - τ) ⟨sub_nonneg.mpr hτH,le_rfl⟩ i)
    rw [he] at hh
    have hg := good i hi
    change α+η ≤ mindActivity (referencePath C P z H ⟨H,H.coe_nonneg,le_rfl⟩) i
    rw [referencePath_eval]
    linarith
  · intro t i hi
    change mindActivity (referencePath C P z H t) i+η < α
    rw [referencePath_eval]
    by_cases ht : (t : ℝ) ≤ τ
    · rw [pulse t ⟨t.2.1,ht⟩ i (hmiss i hi)]
      simpa using hηα
    · have ht' : (t : ℝ) - τ ∈ Icc 0 ((H : ℝ) - τ) :=
        ⟨by linarith, sub_le_sub_right t.2.2 τ⟩
      have hh := abs_lt.mp (close ((t : ℝ) - τ) ht' i)
      rw [he] at hh
      have hb := bad ((t : ℝ) - τ) ht' i hi
      linarith
  · intro t ht i hi
    have ht' : (t : ℝ) - τ ∈ Icc 0 ((H : ℝ) - τ) :=
      ⟨by linarith, sub_le_sub_right t.2.2 τ⟩
    have hh := abs_lt.mp (close ((t : ℝ) - τ) ht' i)
    rw [he] at hh
    have hg := retain ((t : ℝ) - τ) ht' (sub_le_sub_right ht τ) i hi
    change α+η ≤ mindActivity (referencePath C P z H t) i
    rw [referencePath_eval]
    linarith

end
end MindFormal.AstraCarried
