import MindFormal.Example.A617PaperConsumers.FormationDeliveries

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

theorem received_letter (ε td : ℝ) (stage : Fin 3) (w : Word)
    (p : ℝ × FiniteActionHistory (Fin 6)) (i : Fin 6) (hi : i.val < 2) :
    received ε td stage w p i =
      if p.1 < ready then preparation stage p.1 i else wordInput w p.1 i := by
  have hp0 : i ≠ port 0 := by intro h; subst i; norm_num [port] at hi
  have hp1 : i ≠ port 1 := by intro h; subst i; norm_num [port] at hi
  have hC : i ≠ 2 := by intro h; subst i; norm_num at hi
  simp [received, hp0, hp1, hC]

theorem received_outside {ε : ℝ} (hε : 0 ≤ ε) (td : ℝ) (stage : Fin 3) (w : Word)
    (p : ℝ × FiniteActionHistory (Fin 6)) (i : Fin 6) (hi : 2 ≤ i.val) :
    received ε td stage w p i ≤ 2 * ε := by
  have hn : ¬ presented w p.1 i := by
    intro h
    have hh := presented_only_letters w p.1 i h
    omega
  have hprep : preparation stage p.1 i = 0 := ite_eq_right (by omega)
  have hc : i = 2 → ¬ (i = port 0 ∨ i = port 1) := by
    intro h
    subst i
    norm_num [port, Fin.ext_iff]
  simp only [received, hprep, wordInput, ite_eq_right hn, ite_self, zero_add]
  split_ifs <;> simp_all <;> linarith

theorem received_strong (ε td : ℝ) (stage : Fin 3) (hstage : stage ≠ 0) (w : Word)
    (p : ℝ × FiniteActionHistory (Fin 6)) (ht : p.1 ∈ Icc (0 : ℝ) 4000)
    (i : Fin 6) (hi : i.val < 2) : received ε td stage w p i = 100 := by
  rw [received_letter ε td stage w p i hi]
  have hr : p.1 < ready := by dsimp only [ready]; linarith only [ht.2]
  simp only [hr, ite_true, preparation, hi, hstage, ne_eq, not_false_eq_true, true_and,
    ht, ite_true]

theorem received_weak (ε td : ℝ) (w : Word)
    (p : ℝ × FiniteActionHistory (Fin 6)) (ht : p.1 ∈ Icc (5000 : ℝ) 14000)
    (i : Fin 6) (hi : i.val < 2) : received ε td 2 w p i = 1 / 2 := by
  rw [received_letter ε td 2 w p i hi]
  have hr : p.1 < ready := by dsimp only [ready]; linarith only [ht.2]
  have hs : ¬ p.1 ∈ Icc (0 : ℝ) 4000 := by intro h; linarith only [ht.1, h.2]
  simp [hr, preparation, hi, hs, ht]

theorem received_quiet (ε td : ℝ) (stage : Fin 3) (w : Word)
    (p : ℝ × FiniteActionHistory (Fin 6)) (ht : p.1 < ready)
    (hstrong : stage = 0 ∨ p.1 ∉ Icc (0 : ℝ) 4000)
    (hweak : stage ≠ 2 ∨ p.1 ∉ Icc (5000 : ℝ) 14000)
    (i : Fin 6) (hi : i.val < 2) : received ε td stage w p i = 0 := by
  rw [received_letter ε td stage w p i hi]
  simp only [ht, ite_true, preparation, hi]
  have hs : ¬ (stage ≠ 0 ∧ p.1 ∈ Icc (0 : ℝ) 4000) := by tauto
  have hw : ¬ (stage = 2 ∧ p.1 ∈ Icc (5000 : ℝ) 14000) := by tauto
  simp only [hs, ite_false, hw]

theorem presented_at_aperture (w : Word) (j : Fin w.1.val) (t : ℝ)
    (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10)) (i : Fin 6) :
    presented w t i ↔ i = letter (w.2 j) := by
  constructor
  · rintro ⟨k, hk, hkt⟩
    have hkj : k = j := by
      apply Fin.ext
      have hle1 : (k.val : ℝ) ≤ j.val + 3 / 40 := by
        dsimp only [aperture] at ht hkt
        linarith only [hkt.1, ht.2]
      have hle2 : (j.val : ℝ) ≤ k.val + 3 / 40 := by
        dsimp only [aperture] at ht hkt
        linarith only [ht.1, hkt.2]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hcast : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
        linarith only [hcast, hle2]
      · have hcast : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hlt
        linarith only [hcast, hle1]
    subst k
    exact hk
  · intro hi
    exact ⟨j, hi, ht⟩

theorem received_aperture (ε td : ℝ) (stage : Fin 3) (w : Word) (j : Fin w.1.val)
    (p : ℝ × FiniteActionHistory (Fin 6))
    (ht : p.1 ∈ Icc (aperture j.val) (aperture j.val + 3 / 10))
    (i : Fin 6) (hi : i.val < 2) :
    received ε td stage w p i = if i = letter (w.2 j) then 1 / 2 else 0 := by
  rw [received_letter ε td stage w p i hi]
  have hr : ¬ p.1 < ready := by
    have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    dsimp only [aperture] at ht
    linarith only [ht.1, hj]
  simp only [hr, ite_false, wordInput, presented_at_aperture w j p.1 ht i]

end
end MindFormal.A617PaperConsumers.Formation
