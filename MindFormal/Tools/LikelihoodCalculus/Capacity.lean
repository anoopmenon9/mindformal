import Mathlib
set_option linter.style.header false

namespace MindFormal.LikelihoodCalculus
noncomputable section
open scoped BigOperators
variable {A : Type*} [DecidableEq A]

def names (s : Finset A) : Finset (Finset A) := s.powerset.erase ∅
def namePool (L : ℝ) (s : Finset A) (Z : Finset A → ℝ) : ℝ :=
  L + ∑ t ∈ names s, Z t
def nameRead (χ g L : ℝ) (s : Finset A) (Z : Finset A → ℝ) (t : Finset A) : ℝ :=
  max (Z t / namePool L s Z - g) 0 / χ

theorem names_card (s : Finset A) : (names s).card = 2 ^ s.card - 1 := by
  simp [names, Finset.card_erase_of_mem]

omit [DecidableEq A] in
/-- Double counting, before normalizing probabilities or removing empty names. -/
theorem powerset_atom_count (s : Finset A) (π : A → ℝ) :
    2 * (∑ t ∈ s.powerset, ∑ i ∈ t, π i) = (2 : ℝ) ^ s.card * ∑ i ∈ s, π i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have hs : (∑ t ∈ s.powerset, ∑ i ∈ insert a t, π i) =
        (2 : ℝ) ^ s.card * π a + ∑ t ∈ s.powerset, ∑ i ∈ t, π i := by
      have hnot : ∀ t ∈ s.powerset, a ∉ t := fun t ht ↦
        fun hat ↦ ha ((Finset.mem_powerset.mp ht) hat)
      calc
        _ = ∑ t ∈ s.powerset, (π a + ∑ i ∈ t, π i) :=
          Finset.sum_congr rfl fun t ht ↦ Finset.sum_insert (hnot t ht)
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [hs, Finset.card_insert_of_notMem ha, pow_succ, Finset.sum_insert ha]
    nlinarith

theorem names_mass (s : Finset A) (hs : s.Nonempty) (π : A → ℝ)
    (hπ : ∑ i ∈ s, π i = 1) :
    (∑ t ∈ names s, ∑ i ∈ t, π i) = (2 : ℝ) ^ (s.card - 1) := by
  have h := powerset_atom_count s π
  have hn : (∑ t ∈ names s, ∑ i ∈ t, π i) =
      ∑ t ∈ s.powerset, ∑ i ∈ t, π i := by
    apply Finset.sum_erase
    simp
  have hc : s.card = s.card - 1 + 1 := by have := hs.card_pos; omega
  rw [hπ, mul_one, ← hn, hc, pow_succ] at h
  linarith

theorem name_calibration_iff {χ g L : ℝ} (hχ : 0 < χ)
    (s : Finset A) (Z : Finset A → ℝ) {p : ℝ} (hp : 0 ≤ p) (t : Finset A) :
    nameRead χ g L s Z t = p ↔
      if p = 0 then Z t / namePool L s Z ≤ g
      else Z t / namePool L s Z = g + χ * p := by
  unfold nameRead
  rw [div_eq_iff hχ.ne']
  by_cases hz : p = 0
  · simp [hz]
  · rw [ite_eq_right hz]
    have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hz)
    constructor
    · intro h
      have hmax : 0 < max (Z t / namePool L s Z - g) 0 := by
        rw [h]; positivity
      have hpos := (lt_max_iff.mp hmax).resolve_right (lt_irrefl 0)
      rw [max_eq_left hpos.le] at h
      nlinarith
    · intro h
      have hpos : 0 ≤ Z t / namePool L s Z - g := by nlinarith
      rw [max_eq_left hpos, h]
      ring

/-- The pool is the actual complete pool: L includes floor and all other names. -/
theorem simultaneous_capacity {χ g L : ℝ} (hχ : 0 < χ) (hL : 0 < L)
    (s : Finset A) (hs : s.Nonempty) (π : A → ℝ) (hπ : ∑ i ∈ s, π i = 1)
    (hpos : ∀ i ∈ s, 0 < π i) (Z : Finset A → ℝ)
    (hZ : ∀ t ∈ names s, 0 ≤ Z t)
    (hcal : ∀ t ∈ names s, nameRead χ g L s Z t = ∑ i ∈ t, π i) :
    χ * (2 : ℝ) ^ (s.card - 1) + g * (2 ^ s.card - 1 : ℕ) < 1 ∧
      namePool L s Z = L /
        (1 - χ * (2 : ℝ) ^ (s.card - 1) - g * (2 ^ s.card - 1 : ℕ)) := by
  have hP : 0 < namePool L s Z :=
    add_pos_of_pos_of_nonneg hL (Finset.sum_nonneg hZ)
  have hz (t : Finset A) (ht : t ∈ names s) :
      Z t = namePool L s Z * (g + χ * ∑ i ∈ t, π i) := by
    have ht' := Finset.mem_erase.mp ht
    have hsub := Finset.mem_powerset.mp ht'.2
    have htp : 0 < ∑ i ∈ t, π i := Finset.sum_pos
      (fun i hi ↦ hpos i (hsub hi)) (Finset.nonempty_iff_ne_empty.mpr ht'.1)
    have hc := (name_calibration_iff hχ s Z htp.le t).mp (hcal t ht)
    rw [ite_eq_right htp.ne', div_eq_iff hP.ne'] at hc
    simpa [mul_comm] using hc
  have hsum : (∑ t ∈ names s, Z t) = namePool L s Z *
      ((names s).card * g + χ * (2 : ℝ) ^ (s.card - 1)) := by
    rw [Finset.sum_congr rfl hz, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, names_mass s hs π hπ]
    simp
  have hbal : namePool L s Z *
      (1 - χ * (2 : ℝ) ^ (s.card - 1) - g * (2 ^ s.card - 1 : ℕ)) = L := by
    have hpool : namePool L s Z = L + ∑ t ∈ names s, Z t := rfl
    rw [hsum, names_card] at hpool
    nlinarith
  have hcap : χ * (2 : ℝ) ^ (s.card - 1) + g * (2 ^ s.card - 1 : ℕ) < 1 := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hP.le (by linarith :
      1 - χ * (2 : ℝ) ^ (s.card - 1) - g * (2 ^ s.card - 1 : ℕ) ≤ 0)
    linarith
  exact ⟨hcap, (eq_div_iff (by linarith)).mpr hbal⟩

theorem simultaneous_support_iff {χ g L : ℝ} (hχ : 0 < χ) (hL : 0 < L)
    (s : Finset A) (hs : s.Nonempty) (π : A → ℝ) (hπ : ∑ i ∈ s, π i = 1)
    (hpos : ∀ i ∈ s, 0 < π i) (Z : Finset A → ℝ)
    (hZ : ∀ t ∈ names s, 0 ≤ Z t) :
    (∀ t ∈ names s, nameRead χ g L s Z t = ∑ i ∈ t, π i) ↔
      χ * (2 : ℝ) ^ (s.card - 1) + g * (2 ^ s.card - 1 : ℕ) < 1 ∧
      ∀ t ∈ names s, Z t = L /
        (1 - χ * (2 : ℝ) ^ (s.card - 1) - g * (2 ^ s.card - 1 : ℕ)) *
          (g + χ * ∑ i ∈ t, π i) := by
  have hmass (t : Finset A) (ht : t ∈ names s) : 0 < ∑ i ∈ t, π i := by
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ht
    exact Finset.sum_pos (fun i hi ↦ hpos i (Finset.mem_powerset.mp hsub hi))
      (Finset.nonempty_iff_ne_empty.mpr hne)
  constructor
  · intro hc
    obtain ⟨hcap, hp⟩ := simultaneous_capacity hχ hL s hs π hπ hpos Z hZ hc
    refine ⟨hcap, fun t ht ↦ ?_⟩
    have hP : 0 < namePool L s Z :=
      add_pos_of_pos_of_nonneg hL (Finset.sum_nonneg hZ)
    have he := (name_calibration_iff hχ s Z (hmass t ht).le t).mp (hc t ht)
    rw [ite_eq_right (hmass t ht).ne', div_eq_iff hP.ne', hp] at he
    simpa [mul_comm] using he
  · rintro ⟨hcap, hz⟩
    let P := L / (1 - χ * (2 : ℝ) ^ (s.card - 1) - g * (2 ^ s.card - 1 : ℕ))
    have hd : 0 < 1 - χ * (2 : ℝ) ^ (s.card - 1) - g * (2 ^ s.card - 1 : ℕ) := by
      linarith
    have hp : 0 < P := div_pos hL hd
    have hsum : (∑ t ∈ names s, Z t) =
        P * ((names s).card * g + χ * (2 : ℝ) ^ (s.card - 1)) := by
      rw [Finset.sum_congr rfl hz, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, names_mass s hs π hπ]
      simp [P]
    have hpool : namePool L s Z = P := by
      unfold namePool
      rw [hsum, names_card]
      dsimp [P]
      field_simp
      ring
    intro t ht
    apply (name_calibration_iff hχ s Z (hmass t ht).le t).mpr
    rw [ite_eq_right (hmass t ht).ne', hz t ht, hpool]
    exact mul_div_cancel_left₀ _ hp.ne'

/-- Merely solving a support requirement does not acquire those supports. -/
theorem feasible_name_supports {χ g L : ℝ} (hχ : 0 < χ) (hg : 0 ≤ g) (hL : 0 < L)
    (s : Finset A) (hs : s.Nonempty) (π : A → ℝ) (hπ : ∑ i ∈ s, π i = 1)
    (hpos : ∀ i ∈ s, 0 < π i) :
    (∃ Z : Finset A → ℝ, (∀ t ∈ names s, 0 ≤ Z t) ∧
      ∀ t ∈ names s, nameRead χ g L s Z t = ∑ i ∈ t, π i) ↔
      χ * (2 : ℝ) ^ (s.card - 1) + g * (2 ^ s.card - 1 : ℕ) < 1 := by
  constructor
  · rintro ⟨Z, hZ, hc⟩
    exact (simultaneous_capacity hχ hL s hs π hπ hpos Z hZ hc).1
  · intro hcap
    let Z : Finset A → ℝ := fun t ↦ L /
      (1 - χ * (2 : ℝ) ^ (s.card - 1) - g * (2 ^ s.card - 1 : ℕ)) *
        (g + χ * ∑ i ∈ t, π i)
    have hZ : ∀ t ∈ names s, 0 ≤ Z t := by
      intro t ht
      have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2
      exact mul_nonneg (div_nonneg hL.le (by linarith))
        (add_nonneg hg (mul_nonneg hχ.le (Finset.sum_nonneg fun i hi ↦ (hpos i (hsub hi)).le)))
    exact ⟨Z, hZ, (simultaneous_support_iff hχ hL s hs π hπ hpos Z hZ).mpr
      ⟨hcap, fun _ _ ↦ rfl⟩⟩

theorem unreported_name_load_pos {C : Type*} [Fintype C] [DecidableEq C]
    {σ : ℝ} (hσ : 0 < σ) (Z : C → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (s : Finset A) (label : Finset A → C) :
    0 < σ + ∑ j ∈ Finset.univ \ (names s).image label, Z j :=
  add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun j _ ↦ hZ j)

end
end MindFormal.LikelihoodCalculus
