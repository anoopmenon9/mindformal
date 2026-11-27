import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
open scoped BigOperators

/-- The first accepted candidate is retained. Later words cannot replace it. -/
def firstAccepted (Q : ℕ) {D : ℕ} : {r : ℕ} → (Fin r → Fin D) → Option ℕ
  | 0,_ => none
  | r+1,w => if (w 0).val<Q then some (w 0).val
      else firstAccepted Q (fun i : Fin r ↦ w i.succ)

theorem firstAccepted_bound {Q D r : ℕ} (w : Fin r → Fin D) {x : ℕ}
    (h : firstAccepted Q w=some x) : x<Q := by
  induction r with
  | zero => simp [firstAccepted] at h
  | succ r ih =>
    simp only [firstAccepted] at h
    split_ifs at h with ha
    · have he := Option.some.inj h
      exact he ▸ ha
    · exact ih _ h

theorem sum_words_succ {D r : ℕ} (f : (Fin (r+1) → Fin D) → ℝ) :
    (∑ w,f w)=∑ a : Fin D,∑ v : Fin r → Fin D,f (Fin.cons a v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (r+1) ↦ Fin D)).sum_comp]
  exact Fintype.sum_prod_type _

theorem sum_fin_cut (D Q : ℕ) (h : Q≤D) (a b : ℝ) :
    (∑ i : Fin D,if i.val<Q then a else b)=(Q : ℝ)*a+((D-Q : ℕ) : ℝ)*b := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i<Q then a else b)]
  have he : D=Q+(D-Q) := by omega
  conv_lhs => rw [he,Finset.sum_range_add]
  have hl : (∑ i ∈ Finset.range Q,if i<Q then a else b)=(Q : ℝ)*a := by
    simp only [Finset.sum_ite_of_true (fun i hi ↦ Finset.mem_range.mp hi),
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hr : (∑ i ∈ Finset.range (D-Q),if Q+i<Q then a else b)=((D-Q : ℕ) : ℝ)*b := by
    simp
  rw [hl,hr]

def rejectionCount (Q D r : ℕ) : ℝ :=
  ∑ w : Fin r → Fin D,if firstAccepted Q w=none then 1 else 0

def acceptedCount (Q D r x : ℕ) : ℝ :=
  ∑ w : Fin r → Fin D,if firstAccepted Q w=some x then 1 else 0

theorem rejectionCount_zero (Q D : ℕ) : rejectionCount Q D 0=1 := by
  simp [rejectionCount,firstAccepted]

theorem rejectionCount_succ (Q D r : ℕ) (h : Q≤D) :
    rejectionCount Q D (r+1)=((D-Q : ℕ) : ℝ)*rejectionCount Q D r := by
  unfold rejectionCount
  rw [sum_words_succ]
  have hs : ∀ a : Fin D,
      (∑ w : Fin r → Fin D,if firstAccepted Q (Fin.cons a w)=none then 1 else 0)=
        if a.val<Q then 0 else rejectionCount Q D r := by
    intro a
    by_cases ha : a.val<Q
    · simp [firstAccepted,ha]
    · simp [firstAccepted,ha,rejectionCount]
  simp_rw [hs]
  rw [sum_fin_cut D Q h]
  simp only [mul_zero,zero_add,rejectionCount]

theorem rejectionCount_eq (Q D r : ℕ) (h : Q≤D) :
    rejectionCount Q D r=((D-Q : ℕ) : ℝ)^r := by
  induction r with
  | zero => exact rejectionCount_zero Q D
  | succ r ih => rw [rejectionCount_succ Q D r h,ih,pow_succ]; ring

theorem acceptedCount_succ (Q D r x : ℕ) (hx : x<Q) (h : Q≤D) :
    acceptedCount Q D (r+1) x=(D : ℝ)^r+
      ((D-Q : ℕ) : ℝ)*acceptedCount Q D r x := by
  unfold acceptedCount
  rw [sum_words_succ]
  have hs : ∀ a : Fin D,
      (∑ w : Fin r → Fin D,if firstAccepted Q (Fin.cons a w)=some x then 1 else 0)=
        (if a.val=x then (D : ℝ)^r else 0)+
          (if a.val<Q then 0 else acceptedCount Q D r x) := by
    intro a
    by_cases ha : a.val<Q
    · simp only [firstAccepted,Fin.cons_zero,ha,↓reduceIte,Option.some.injEq]
      by_cases he : a.val=x
      · simp [he]
      · simp [he]
    · have he : a.val≠x := by omega
      simp [firstAccepted,ha,he,acceptedCount]
  simp_rw [hs]
  rw [Finset.sum_add_distrib,sum_fin_cut D Q h]
  have hsum : (∑ a : Fin D,if a.val=x then (D : ℝ)^r else 0)=(D : ℝ)^r := by
    have hxd : x<D := hx.trans_le h
    rw [Finset.sum_eq_single (⟨x,hxd⟩ : Fin D)]
    · simp
    · intro b _ hb
      have hbx : b.val≠x := by exact fun e ↦ hb (Fin.ext e)
      simp [hbx]
    · simp
  rw [hsum]
  simp only [mul_zero,zero_add,acceptedCount]

/-- Exact counting on the complete finite word space. Uniformity is a
conclusion about the retained first candidate, including exhausted attempts. -/
theorem firstAccepted_count (Q D r : ℕ) (hQD : Q≤D) (x : ℕ) (hx : x<Q) :
    (Q : ℝ)*acceptedCount Q D r x=(D : ℝ)^r-((D-Q : ℕ) : ℝ)^r := by
  induction r with
  | zero => simp [acceptedCount,firstAccepted]
  | succ r ih =>
    rw [acceptedCount_succ Q D r x hx hQD,pow_succ,pow_succ]
    have hc : (D : ℝ)=(Q : ℝ)+((D-Q : ℕ) : ℝ) := by
      exact_mod_cast (show D=Q+(D-Q) by omega)
    calc
      (Q : ℝ)*((D : ℝ)^r+((D-Q : ℕ) : ℝ)*acceptedCount Q D r x)=
          (Q : ℝ)*(D : ℝ)^r+((D-Q : ℕ) : ℝ)*
            ((Q : ℝ)*acceptedCount Q D r x) := by ring
      _ = (Q : ℝ)*(D : ℝ)^r+((D-Q : ℕ) : ℝ)*
            ((D : ℝ)^r-((D-Q : ℕ) : ℝ)^r) := by rw [ih]
      _ = (D : ℝ)^r*(D : ℝ)-((D-Q : ℕ) : ℝ)^r*((D-Q : ℕ) : ℝ) := by
        linear_combination -((D : ℝ)^r)*hc

theorem rejection_probability (Q D r : ℕ) (hQD : Q≤D) (hD : 0<D) :
    rejectionCount Q D r/(D : ℝ)^r=(1-(Q : ℝ)/D)^r := by
  rw [rejectionCount_eq Q D r hQD,← div_pow]
  congr 1
  have hD' : (D : ℝ)≠0 := by positivity
  have hc : ((D-Q : ℕ) : ℝ)=(D : ℝ)-Q := Nat.cast_sub hQD
  rw [hc]
  field_simp

theorem accepted_probability (Q D r : ℕ) (hQ : 0<Q) (hQD : Q≤D) (hD : 0<D)
    (x : ℕ) (hx : x<Q) :
    acceptedCount Q D r x/(D : ℝ)^r=(1-(1-(Q : ℝ)/D)^r)/(Q : ℝ) := by
  have h := firstAccepted_count Q D r hQD x hx
  have hq : (Q : ℝ)≠0 := by positivity
  have hd : (D : ℝ)≠0 := by positivity
  rw [← rejection_probability Q D r hQD hD,rejectionCount_eq Q D r hQD]
  field_simp
  nlinarith

end MindFormal.A695LogicPaper.SecurityProgram
