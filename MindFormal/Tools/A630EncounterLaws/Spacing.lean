import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set

/-- Packing an endpoint-inclusive window pays one initially eligible
event. The proof bins elapsed times by the positive native pause. -/
theorem spaced_window_count (S : Set ℕ) (time : ℕ → ℝ) {entry H pause : ℝ}
    (hp : 0 < pause) (window : ∀ n ∈ S, entry ≤ time n ∧ time n ≤ entry+H)
    (spacing : ∀ n ∈ S, ∀ m ∈ S, n < m → time n+pause ≤ time m) :
    S.ncard ≤ 1+⌊H/pause⌋₊ := by
  let bucket := fun n ↦ ⌊(time n-entry)/pause⌋₊
  have maps : ∀ n ∈ S, bucket n ∈ Iic ⌊H/pause⌋₊ := by
    intro n hn
    exact Nat.floor_mono ((div_le_div_iff_of_pos_right hp).mpr (by linarith [(window n hn).2]))
  have inj : InjOn bucket S := by
    intro n hn m hm he
    have ordered {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) : bucket i < bucket j := by
      have hsep := spacing i hi j hj hij
      have hlo := Nat.floor_le (div_nonneg (sub_nonneg.mpr (window i hi).1) hp.le)
      have hup := Nat.lt_floor_add_one ((time j-entry)/pause)
      have hrat : (time i-entry)/pause+1 ≤ (time j-entry)/pause := by
        apply (le_div_iff₀ hp).mpr
        field_simp
        linarith
      by_contra hbad
      have hcoe : (bucket j : ℝ) ≤ bucket i := by exact_mod_cast (not_lt.mp hbad)
      change (⌊(time j-entry)/pause⌋₊ : ℝ) ≤ ⌊(time i-entry)/pause⌋₊ at hcoe
      linarith
    rcases lt_trichotomy n m with h|h|h
    · exact False.elim ((ne_of_lt (ordered hn hm h)) he)
    · exact h
    · exact False.elim ((ne_of_lt (ordered hm hn h)) he.symm)
  have hb := ncard_le_ncard_of_injOn bucket maps inj (finite_Iic _)
  simpa only [ncard_Iic_nat,Nat.add_comm] using hb

/-- Serial implemented events have an elapsed-time price, including the
one-event zero bound. The schedule can skip other intervening events. -/
theorem serial_elapsed {d : ℕ} (hd : 0 < d) (time : Fin d → ℝ) {pause : ℝ}
    (step : ∀ k (hk : k+1 < d), time ⟨k,by omega⟩+pause ≤ time ⟨k+1,hk⟩) :
    ((d-1:ℕ):ℝ)*pause ≤ time ⟨d-1,by omega⟩-time ⟨0,hd⟩ := by
  have h (k : ℕ) (hk : k < d) : time ⟨0,hd⟩+(k:ℝ)*pause ≤ time ⟨k,hk⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hi := ih (by omega)
      have hs := step k hk
      push_cast
      linarith
  linarith [h (d-1) (by omega)]

end
end MindFormal.A630EncounterLaws
