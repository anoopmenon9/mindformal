import MindFormal.Example.A640Arithmetic.HistoryPrepare

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A complete finite pool perturbation. This applies to both the balanced
trained pool and the separate unbalanced control pool. -/
theorem normalized_error (a b : Fin 8 → ℝ) {error : ℝ} (he : 0 ≤ error) (hsmall : 8*error ≤ 1)
    (hb : ∀ i,b i∈Icc (0:ℝ) 100) (hpool : 80 ≤ pool 10 b)
    (herr : ∀ i,|a i-b i| ≤ error) (i : Fin 8) :
    |normalizedTarget 10 (1/100) (fun j ↦ max (a j) 0) i-
      normalizedTarget 10 (1/100) b i| ≤ error := by
  let A := fun j ↦ max (a j) 0
  let P := pool 10 A
  let Q := pool 10 b
  have hd (j : Fin 8) : |A j-b j| ≤ error := by
    have hh := abs_max_sub_max_le_abs (a j) (b j) 0
    rw [max_eq_left (hb j).1] at hh
    exact hh.trans (herr j)
  have hp : |P-Q| ≤ 8*error := by
    have hh := sum_bound (fun j ↦ A j-b j) hd
    have heq : P-Q=∑ j,(A j-b j) := by unfold P Q pool;rw [Finset.sum_sub_distrib];ring
    rw [heq]
    simpa only [Nat.cast_ofNat] using hh
  have hP : 79 ≤ P := by linarith [(abs_le.mp hp).1]
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hf : |A i/P-b i/Q| ≤ error := by
    have heq : A i/P-b i/Q=((A i-b i)*Q+b i*(Q-P))/(P*Q) := by field_simp;ring
    have ha : |(A i-b i)*Q| ≤ error*Q := by
      rw [abs_mul,abs_of_pos hQ0]
      exact mul_le_mul_of_nonneg_right (hd i) hQ0.le
    have hb' : |b i*(Q-P)| ≤ 800*error := by
      rw [abs_mul,abs_of_nonneg (hb i).1,abs_sub_comm]
      have hh := mul_le_mul (hb i).2 hp (abs_nonneg _) (by norm_num : (0:ℝ)≤100)
      nlinarith
    have hn := (abs_add_le _ _).trans (add_le_add ha hb')
    rw [heq,abs_div,abs_of_pos (mul_pos hP0 hQ0)]
    apply (div_le_iff₀ (mul_pos hP0 hQ0)).mpr
    have hPQ : Q+800 ≤ P*Q := by nlinarith
    have hh := mul_le_mul_of_nonneg_left hPQ he
    nlinarith
  exact (abs_max_sub_max_le_abs _ _ _).trans (by
    simpa only [sub_sub_sub_cancel_right] using hf)

def queryRaw (taught : Bool) (x : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  checkingCoreInput (1/10) i+∑ j,postLinks taught i j*x j

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} {taught : Bool} (C : Corridor G taught)
include C

theorem query_input {t : ℝ} (ht : t∈Ioc (101:ℝ) 111) (i : Fin 8) :
    G.input t i∈Icc (0:ℝ) 100 ∧ |G.input t i-checkingCoreInput (1/10) i| ≤ 2*tiny := by
  obtain ⟨mark,hm⟩ := C.input t ⟨by linarith [ht.1],ht.2⟩
  have hb := bonus_bounds 6 checkingCode checking_code mark i
  have hbase : baseline taught t i=checkingReceived (1/10) i := by
    simp [baseline,show ¬t≤1 by linarith [ht.1],not_le.mpr ht.1]
  have hraw := C.input_bounds ⟨by linarith [ht.1],ht.2⟩ i
  rw [hm]
  change (baseline taught t i+bonus 6 checkingCode mark i∈Icc (0:ℝ) 100) ∧
    |baseline taught t i+bonus 6 checkingCode mark i-checkingCoreInput (1/10) i| ≤ 2*tiny
  rw [hbase]
  fin_cases i <;> norm_num [checkingReceived,checkingCoreInput,tiny] at hb ⊢ <;>
    exact ⟨⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- Actual query writes, both values, all native focus pulses, residues,
primary inputs and returns are charged against the retained bank. -/
theorem query_raw_error {t : ℝ} (ht : t∈Ioc (101:ℝ) 111) (i : Fin 8) :
    |raw (G.state t) (G.input t) (G.pulse t) i-queryRaw taught (mindActivity (G.state t)) i| ≤
      10000*rootTiny := by
  have ht' : t∈Icc (0:ℝ) 111 := ⟨by linarith [ht.1],ht.2⟩
  have hu := C.query_input ht i
  have hd := drive_bounds hu.1.1 (G.pulse_mem t i) (mindValue (G.state t) i)
  have he : |drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)-G.input t i| ≤ 201*tiny := by
    rw [abs_of_nonneg (by linarith [hd.1])]
    nlinarith [hu.1.2,tiny_pos]
  have hr : |tiny*mindTrace (G.state t) i ()| ≤ 2*tiny := by
    rw [abs_mul,abs_of_pos tiny_pos,abs_of_nonneg (C.trace t ht' i).1]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (C.trace t ht' i).2 tiny_pos.le
  have hs := sum_bound (fun j ↦ (mindRelation (G.state t) i j-postLinks taught i j)*mindActivity (G.state t) j)
    (A:=1001*rootTiny) (fun j ↦ by
      rw [abs_mul,abs_of_nonneg (C.activity t ht' j).1]
      have hh := mul_le_mul (C.retained_links ⟨by linarith [ht.1],ht.2⟩ i j)
        (C.activity t ht' j).2 (C.activity t ht' j).1 (show 0 ≤ 1000*rootTiny by norm_num [rootTiny])
      nlinarith)
  have heq : raw (G.state t) (G.input t) (G.pulse t) i-queryRaw taught (mindActivity (G.state t)) i=
      (drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)-G.input t i)+
        (G.input t i-checkingCoreInput (1/10) i)+tiny*mindTrace (G.state t) i ()+
          ∑ j,(mindRelation (G.state t) i j-postLinks taught i j)*mindActivity (G.state t) j := by
    unfold raw queryRaw
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    ring
  rw [heq]
  have hh := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add he hu.2)) hr)) hs)
  norm_num [rootTiny,tiny] at hh ⊢
  linarith

end Corridor
end
end MindFormal.A640Arithmetic.History
