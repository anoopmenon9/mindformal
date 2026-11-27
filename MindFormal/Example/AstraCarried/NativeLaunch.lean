import MindFormal.Example.AstraCarried.NativePulse
import MindFormal.Example.AstraCarried.ProbeCalendar
import MindFormal.Example.AstraCarried.BlankState
import MindFormal.Tools.AstraCarried.PulseChoice

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

def launchDuration (ν L seed : ℝ) : ℝ := -Real.log (1 - seed / L) / ν

theorem launchDuration_properties {ν L seed : ℝ}
    (hν : 0 < ν) (hs : 0 < seed) (hsL : seed < L) :
    0 < launchDuration ν L seed ∧
      Real.exp (-ν * launchDuration ν L seed) = 1 - seed / L := by
  have hL := hs.trans hsL
  have hl : 0 < 1 - seed / L := by
    have := (div_lt_one hL).mpr hsL
    linarith
  have hu : 1 - seed / L < 1 := by linarith [div_pos hs hL]
  constructor
  · exact div_pos (neg_pos.mpr (Real.log_neg hl hu)) hν
  · rw [show -ν * launchDuration ν L seed = Real.log (1 - seed / L) by
      unfold launchDuration; field_simp, Real.exp_log hl]

/-- A finite native pulse prepares the fixed feature launch uniformly
over every bank in a primitive bound and every carried nonnegative
trace. Its duration depends only on the seed level and feature count;
its amplitude is chosen once for the declared approximation accuracy. -/
theorem native_launch (P : Parameters) (S : Finset (Fin N)) (hS : 0 < S.card)
    {K seed ζ : ℝ} (hK : 0 ≤ K) (hs : 0 < seed)
    (hsL : seed < 1 / (S.card : ℝ) - 1 / 10) (hζ : 0 < ζ) :
    ∃ (U : ℝ) (hU0 : 0 < U), ∀ (V : Fin N → ℝ) (hV : ∀ i, 0 ≤ V i)
      (W : RelationBank N) (hW : ∀ i j, |W (i,j)| ≤ K)
      (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i),
      let τ := launchDuration P.ν (1 / (S.card : ℝ) - 1 / 10) seed
      let C := Calendar.pulseThen (fun i ↦ if i ∈ S then U else 0) V
        (fun i ↦ by
          split_ifs
          · exact hU0.le
          · exact le_rfl) hV τ
      let z : PhysicalState N 1 Unit Unit := ⟨blankState W r, blankState_physical W r hr⟩
      (∀ i ∈ S, |mindActivity ((C.reference P z).state τ) i - seed| < ζ) ∧
      (∀ t ∈ Icc 0 τ, ∀ i ∉ S, mindActivity ((C.reference P z).state t) i = 0) := by
  let L := 1 / (S.card : ℝ) - 1 / 10
  have hL : 0 < L := hs.trans hsL
  let δ := min (L / 2) (ζ / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδL : δ ≤ L / 2 := min_le_left _ _
  have hδζ : δ ≤ ζ / 2 := min_le_right _ _
  obtain ⟨U,hU,hlo,hhi,hzero⟩ := pulse_amplitude_exists
    (n := (N : ℝ)) (σ := (17 / 1000 : ℝ)) (B := (N : ℝ) * K)
    (by exact_mod_cast hS : (0 : ℝ) < S.card)
    (by norm_num : (0 : ℝ) < 1 / 10) hδ
  have hU0 : 0 < U := (le_max_left _ _).trans_lt hU
  have hUB : (N : ℝ) * K ≤ U := ((le_max_right _ _).trans_lt hU).le
  refine ⟨U,hU0,?_⟩
  intro V hV W hW r hr τ C z
  have hν : (0 : ℝ) < P.ν := by exact_mod_cast P.ν_pos
  obtain ⟨hτ,hexp⟩ := launchDuration_properties hν hs hsL
  have hp := reference_pulse C P z (fun _ ↦ rfl) S hτ.le hK hW hUB
    (show 0 ≤ L - δ by linarith) (show 0 ≤ L + δ by linarith)
    (show L - δ ≤ L + δ by linarith) hlo hhi hzero
    (fun t ht ↦ Calendar.pulseThen_during _ _ _ _ τ ht)
  refine ⟨?_,hp.2⟩
  intro i hi
  have hb := hp.1 τ ⟨hτ.le,le_rfl⟩ i hi
  have hratio : 0 < seed / L := div_pos hs hL
  have hratio1 : seed / L < 1 := (div_lt_one hL).mpr hsL
  have he : L * (seed / L) = seed := by field_simp
  have hexp' : Real.exp (-(P.ν : ℝ) * τ) = 1 - seed / L := hexp
  dsimp only [referenceActivity] at hb
  rw [hexp'] at hb
  rcases hb with ⟨hlo',hhi'⟩
  have herr := mul_lt_mul_of_pos_left hratio1 hδ
  apply abs_lt.mpr
  constructor <;> nlinarith

end
end MindFormal.AstraCarried
