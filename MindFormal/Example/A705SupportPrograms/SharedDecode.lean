import MindFormal.Example.A705SupportPrograms.SharedRuntime

set_option linter.style.header false
set_option linter.style.longLine false

/-! The store's calendar and the program's reference semantics: a time in `[k/4, (k+1)/4)` is in
gate `k`, an act time in `[k/4 + .04, (k+1)/4)` in aperture `k`; the program's reference register
`11 + k` is the NOR of its two named registers, read on the store's register file. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

theorem firstWindow_eq {β : Type*} (l : List (β × Set ℝ)) (d : β) {τ : ℝ} {w : β × Set ℝ}
    (hw : w ∈ l) (hτ : τ ∈ w.2) (huniq : ∀ w' ∈ l, τ ∈ w'.2 → w'.1 = w.1) :
    firstWindow l d τ = w.1 := by
  induction l with
  | nil => cases hw
  | cons w0 l ih =>
    unfold firstWindow
    rw [List.foldr_cons]
    by_cases h0 : τ ∈ w0.2
    · rw [ite_eq_left h0]; exact huniq w0 List.mem_cons_self h0
    · rw [ite_eq_right h0]
      have hw' : w ∈ l := by
        rcases List.mem_cons.mp hw with rfl | h
        · exact absurd hτ h0
        · exact h
      exact ih hw' (fun w' hw'' ↦ huniq w' (List.mem_cons_of_mem _ hw''))

theorem firstWindow_none {β : Type*} (l : List (β × Set ℝ)) (d : β) {τ : ℝ}
    (hn : ∀ w ∈ l, τ ∉ w.2) : firstWindow l d τ = d := by
  induction l with
  | nil => rfl
  | cons w0 l ih =>
    unfold firstWindow
    rw [List.foldr_cons, ite_eq_right (hn w0 List.mem_cons_self)]
    exact ih (fun w hw ↦ hn w (List.mem_cons_of_mem _ hw))

theorem quarter_unique {k k' : ℕ} {τ : ℝ} (h : τ ∈ Ico ((k : ℝ) / 4) ((k + 1 : ℝ) / 4))
    (h' : τ ∈ Ico ((k' : ℝ) / 4) ((k' + 1 : ℝ) / 4)) : k = k' := by
  have h1 : (k : ℝ) < k' + 1 := by linarith [h.1, h'.2]
  have h2 : (k' : ℝ) < k + 1 := by linarith [h'.1, h.2]
  have h1' : k < k' + 1 := by exact_mod_cast h1
  have h2' : k' < k + 1 := by exact_mod_cast h2
  omega

/-- A time in `[k/4, (k+1)/4)` is in gate `k`. -/
theorem gateOf_eq (k : Fin 197) {t : ℝ} (ht : t ∈ Ico ((k.val : ℝ) / 4) ((k.val + 1 : ℝ) / 4)) :
    gateOf t = k.castSucc := by
  unfold gateOf
  apply firstWindow_eq _ _ (w := (k.castSucc, Ico ((k.val : ℝ) / 4) ((k.val + 1 : ℝ) / 4)))
    (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩) ht
  intro w' hw' hτ
  obtain ⟨k', -, rfl⟩ := List.mem_map.mp hw'
  have := quarter_unique hτ ht
  exact congrArg Fin.castSucc (Fin.ext this)

/-- An act time in `[k/4 + .04, (k+1)/4)` is in aperture `k`. -/
theorem apertureOf_eq (k : Fin 197) {τ : ℝ}
    (hτ : τ ∈ Ico ((k.val : ℝ) / 4 + 1 / 25) ((k.val + 1 : ℝ) / 4)) : apertureOf τ = k.castSucc := by
  unfold apertureOf
  apply firstWindow_eq _ _ (w := (k.castSucc, Ico ((k.val : ℝ) / 4 + 1 / 25) ((k.val + 1 : ℝ) / 4)))
    (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩) hτ
  intro w' hw' hτ'
  obtain ⟨k', -, rfl⟩ := List.mem_map.mp hw'
  have := quarter_unique (k := k'.val) (k' := k.val) (τ := τ)
    ⟨by linarith [hτ'.1], hτ'.2⟩ ⟨by linarith [hτ.1], hτ.2⟩
  exact congrArg Fin.castSucc (Fin.ext this)

/-- An act time in aperture `k` lies in `[k/4 + .04, (k+1)/4)`. -/
theorem apertureOf_mem {τ : ℝ} {k : Fin 197} (h : apertureOf τ = k.castSucc) :
    τ ∈ Ico ((k.val : ℝ) / 4 + 1 / 25) ((k.val + 1 : ℝ) / 4) := by
  by_contra hn
  by_cases hex : ∃ k' : Fin 197, τ ∈ Ico ((k'.val : ℝ) / 4 + 1 / 25) ((k'.val + 1 : ℝ) / 4)
  · obtain ⟨k', hk'⟩ := hex
    rw [apertureOf_eq k' hk'] at h
    have : k' = k := Fin.castSucc_injective _ h
    subst this
    exact hn hk'
  · push Not at hex
    have h197 : apertureOf τ = 197 := by
      unfold apertureOf
      apply firstWindow_none
      intro w hw
      obtain ⟨k', -, rfl⟩ := List.mem_map.mp hw
      exact hex k'
    rw [h197] at h
    have := congrArg Fin.val h
    simp at this
    omega

/-! The program's reference semantics. -/

theorem gateStep_snd (rk : ℕ × ℕ) (g : ℕ × ℕ) : (gateStep rk g).2 = rk.2 + 1 := rfl

theorem gateStep_bits {r k : ℕ} (hr : r < 2 ^ k) (g : ℕ × ℕ) (i : ℕ) :
    (gateStep (r, k) g).1.testBit i =
      if i < k then r.testBit i else if i = k then !(r.testBit g.1 || r.testBit g.2) else false := by
  simp only [gateStep, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h1 : i < k
  · have hd : decide (i ≥ k) = false := decide_eq_false (by omega)
    rw [hd, Bool.false_and, Bool.or_false, ite_eq_left h1]
  · by_cases h2 : i = k
    · subst h2
      rw [ite_eq_right h1, ite_eq_left rfl, Nat.testBit_eq_false_of_lt hr, Bool.false_or,
        decide_eq_true (le_refl _), Bool.true_and, Nat.sub_self]
      cases (!(r.testBit g.1 || r.testBit g.2)) <;> rfl
    · have hik : k < i := by omega
      have hrf : r.testBit i = false := Nat.testBit_eq_false_of_lt
        (hr.trans (Nat.pow_lt_pow_right (by norm_num) hik))
      rw [ite_eq_right h1, ite_eq_right h2, hrf, Bool.false_or, decide_eq_true (by omega), Bool.true_and]
      exact Nat.testBit_eq_false_of_lt (lt_of_le_of_lt (Bool.toNat_le _)
        (Nat.one_lt_two_pow (by omega)))

theorem gateStep_lt {r k : ℕ} (hr : r < 2 ^ k) (g : ℕ × ℕ) : (gateStep (r, k) g).1 < 2 ^ (k + 1) := by
  simp only [gateStep]
  apply Nat.or_lt_two_pow (hr.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  rw [Nat.shiftLeft_eq, pow_succ]
  have : (!(r.testBit g.1 || r.testBit g.2)).toNat ≤ 1 := Bool.toNat_le _
  have hp : 0 < 2 ^ k := pow_pos (by norm_num) k
  nlinarith

/-- The register file after the first `m` gates. -/
def regsAfter (x : ℕ) (m : ℕ) : ℕ × ℕ := (runtimeGates.take m).foldl gateStep (2 ||| (x <<< 2), 11)

theorem regsAfter_succ (x m : ℕ) (hm : m < 197) :
    regsAfter x (m + 1) = gateStep (regsAfter x m) (runtimeGates.getD m (0, 0)) := by
  have hlen := runtimeGates_length
  unfold regsAfter
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by omega),
    List.getD_eq_getElem _ _ (show m < runtimeGates.length by omega)]
  rfl

theorem regsAfter_snd (x m : ℕ) (hm : m ≤ 197) : (regsAfter x m).2 = 11 + m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [regsAfter_succ x m (by omega), gateStep_snd, ih (by omega)]; ring

theorem init_lt {x : ℕ} (hx : x < 512) : 2 ||| (x <<< 2) < 2 ^ 11 := by
  apply Nat.or_lt_two_pow (by norm_num)
  rw [Nat.shiftLeft_eq]; omega

theorem regsAfter_lt {x : ℕ} (hx : x < 512) (m : ℕ) (hm : m ≤ 197) :
    (regsAfter x m).1 < 2 ^ (11 + m) := by
  induction m with
  | zero => exact init_lt hx
  | succ m ih =>
    rw [regsAfter_succ x m (by omega)]
    have h := ih (by omega)
    have hs := regsAfter_snd x m (by omega)
    have heq : regsAfter x m = ((regsAfter x m).1, 11 + m) := Prod.ext rfl hs
    rw [heq]
    exact gateStep_lt h _

/-- Bits below the write position are kept by every later gate. -/
theorem regsAfter_keep {x : ℕ} (hx : x < 512) {m m' : ℕ} (hmm : m ≤ m') (hm' : m' ≤ 197) {i : ℕ}
    (hi : i < 11 + m) : (regsAfter x m').1.testBit i = (regsAfter x m).1.testBit i := by
  induction m', hmm using Nat.le_induction with
  | base => rfl
  | succ m' hmm ih =>
    rw [regsAfter_succ x m' (by omega)]
    have h := regsAfter_lt hx m' (by omega)
    have hs := regsAfter_snd x m' (by omega)
    have heq : regsAfter x m' = ((regsAfter x m').1, 11 + m') := Prod.ext rfl hs
    rw [heq, gateStep_bits h, ite_eq_left (by omega)]
    exact ih (by omega)

/-- The reference bit of gate `j` and the reference register file. -/
def refBit (x : ℕ) (j : ℕ) : Bool := (runtimeRegisters x).testBit (11 + j)

def refReg (x : ℕ) (r : ℕ) : Bool := storeReg x (fun j ↦ refBit x j.val) r

theorem runtimeRegisters_eq (x : ℕ) : runtimeRegisters x = (regsAfter x 197).1 := by
  unfold runtimeRegisters regsAfter
  rw [List.take_of_length_le (by rw [runtimeGates_length])]

/-- On the store's register file the reference registers are the program's registers. -/
theorem refReg_eq {x : ℕ} (hx : x < 512) {r : ℕ} (hr : r < 208) :
    refReg x r = (runtimeRegisters x).testBit r := by
  unfold refReg storeReg refBit
  split_ifs with h0 h1 h2 h3
  · subst h0
    rw [runtimeRegisters_eq, regsAfter_keep hx (Nat.zero_le 197) le_rfl (by omega)]
    simp [regsAfter]
  · subst h1
    rw [runtimeRegisters_eq, regsAfter_keep hx (Nat.zero_le 197) le_rfl (by omega)]
    simp only [regsAfter, List.take_zero, List.foldl_nil, Nat.testBit_or, Nat.testBit_shiftLeft]
    have h21 : (2 : ℕ).testBit 1 = true := by decide
    rw [h21]; rfl
  · rw [runtimeRegisters_eq, regsAfter_keep hx (Nat.zero_le 197) le_rfl (by omega)]
    simp only [regsAfter, List.take_zero, List.foldl_nil, Nat.testBit_or, Nat.testBit_shiftLeft]
    have h2r : (2 : ℕ).testBit r = false := by
      rw [Nat.testBit_eq_false_of_lt]; exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ r))
    rw [h2r]; simp [show r ≥ 2 by omega]
  · change (runtimeRegisters x).testBit (11 + (r - 11)) = _
    rw [show 11 + (r - 11) = r by omega]
  · omega

/-- Each reference bit is the NOR of the registers its gate names. -/
theorem refBit_nor {x : ℕ} (hx : x < 512) {k : ℕ} (hk : k < 197) :
    refBit x k = !(refReg x (runtimeGates.getD k (0, 0)).1 || refReg x (runtimeGates.getD k (0, 0)).2) := by
  have hc := runtimeGates_causal k hk
  rw [refReg_eq hx (by omega), refReg_eq hx (by omega)]
  unfold refBit
  rw [runtimeRegisters_eq, regsAfter_keep hx (show k + 1 ≤ 197 by omega) le_rfl (by omega),
    regsAfter_succ x k hk]
  have h := regsAfter_lt hx k (by omega)
  have hs := regsAfter_snd x k (by omega)
  have heq : regsAfter x k = ((regsAfter x k).1, 11 + k) := Prod.ext rfl hs
  rw [heq, gateStep_bits h, ite_eq_right (by omega), ite_eq_left rfl,
    ← regsAfter_keep hx (show k ≤ 197 by omega) le_rfl hc.1,
    ← regsAfter_keep hx (show k ≤ 197 by omega) le_rfl hc.2]

/-- The answer register is the last gate's reference bit. -/
theorem runtimeAnswer_eq (x : ℕ) : runtimeAnswer x = refBit x 196 := rfl

end
end MindFormal.A705SupportPrograms.Shared
