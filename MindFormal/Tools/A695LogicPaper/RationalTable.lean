import MindFormal.Tools.A695LogicPaper.SecurityEnumeration
import Mathlib.Data.Rat.Lemmas

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
open scoped BigOperators

/-- Clearing denominators and shifting the whole table is an input
representation, computed from its entries without choosing a strategy. -/
def denominator {ι : Type*} [Fintype ι] (a : ι → ℚ) : ℕ := ∏ i,(a i).den

def scaledEntry {ι : Type*} [Fintype ι] (a : ι → ℚ) (i : ι) : ℤ :=
  (a i).num*(denominator a/(a i).den : ℕ)

def tableOffset {ι : Type*} [Fintype ι] (a : ι → ℚ) : ℕ :=
  ∑ i,(scaledEntry a i).natAbs

def naturalEntry {ι : Type*} [Fintype ι] (a : ι → ℚ) (i : ι) : ℕ :=
  (scaledEntry a i+tableOffset a).toNat

theorem denominator_pos {ι : Type*} [Fintype ι] (a : ι → ℚ) :
    0<denominator a := Finset.prod_pos (fun _ _ ↦ Rat.den_pos _)

theorem denominator_dvd {ι : Type*} [Fintype ι] (a : ι → ℚ) (i : ι) :
    (a i).den ∣ denominator a := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

theorem scaledEntry_cast {ι : Type*} [Fintype ι] (a : ι → ℚ) (i : ι) :
    (scaledEntry a i : ℚ)=(denominator a : ℚ)*a i := by
  have he : (denominator a : ℚ)=
      ((denominator a/(a i).den : ℕ) : ℚ)*((a i).den : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel (denominator_dvd a i)).symm
  have hd : ((a i).den : ℚ)≠0 := by exact_mod_cast (a i).den_ne_zero
  have hnum : ((a i).num : ℚ)=a i*((a i).den : ℚ) :=
    (div_eq_iff hd).mp (Rat.num_div_den (a i))
  calc
    _ = ((a i).num : ℚ)*((denominator a/(a i).den : ℕ) : ℚ) := by
      simp only [scaledEntry,Int.cast_mul,Int.cast_natCast]
    _ = a i*((a i).den : ℚ)*((denominator a/(a i).den : ℕ) : ℚ) := by rw [hnum]
    _ = (denominator a : ℚ)*a i := by rw [he]; ring

theorem shiftedEntry_nonneg {ι : Type*} [Fintype ι] (a : ι → ℚ) (i : ι) :
    0 ≤ scaledEntry a i+tableOffset a := by
  have h : (scaledEntry a i).natAbs≤tableOffset a :=
    Finset.single_le_sum (f := fun j ↦ (scaledEntry a j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hz : -((scaledEntry a i).natAbs : ℤ)≤ scaledEntry a i := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le _
  omega

theorem naturalEntry_cast {ι : Type*} [Fintype ι] (a : ι → ℚ) (i : ι) :
    (naturalEntry a i : ℚ)=(denominator a : ℚ)*a i+tableOffset a := by
  have h : (naturalEntry a i : ℤ)=scaledEntry a i+tableOffset a :=
    Int.toNat_of_nonneg (shiftedEntry_nonneg a i)
  have hc := congrArg (fun z : ℤ ↦ (z : ℚ)) h
  push_cast at hc
  rw [scaledEntry_cast] at hc
  exact hc

end MindFormal.A695LogicPaper.SecurityProgram
