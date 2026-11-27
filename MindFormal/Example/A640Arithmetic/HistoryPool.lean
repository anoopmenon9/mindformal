import MindFormal.Example.A640Arithmetic.HistoryRetained

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def raw (s : State) (u q : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  drive (u i) (q i) (mindValue s i)+tiny*mindTrace s i ()+
    ∑ j,mindRelation s i j*mindActivity s j
def preparationFraction : Fin 8 → ℝ := ![11/100,0,0,0,0,89/100,0,0]
def preparationActivity : Fin 8 → ℝ := ![1/10,0,0,0,0,22/25,0,0]

theorem preparation_fraction_sum : ∑ i,preparationFraction i=1 := by
  norm_num [preparationFraction,Fin.sum_univ_succ]
theorem preparation_fraction_bounds (i : Fin 8) : preparationFraction i∈Icc (0:ℝ) 1 := by
  fin_cases i <;> norm_num [preparationFraction]
theorem preparation_activity_eq (i : Fin 8) :
    preparationActivity i=max (preparationFraction i-1/100) 0 := by
  fin_cases i <;> norm_num [preparationFraction,preparationActivity]

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} {taught : Bool} (C : Corridor G taught)
include C

theorem target (t : ℝ) (i : Fin 8) :
    G.target i t=normalizedTarget 10 (1/100)
      (fun j ↦ max (raw (G.state t) (G.input t) (G.pulse t) j) 0) i := by
  unfold PhysicalGlobalData.target
  rw [C.data]
  exact table_target links 0 activities checkingTrace tinyQ (2*tinyQ) (4/25) 20
    (fun i ↦ i==3 || i==4) source_admissible _ _ _ _

theorem later_raw {t : ℝ} (ht : t∈Ioc (1:ℝ) 111) (i : Fin 8) :
    |raw (G.state t) (G.input t) (G.pulse t) i-G.input t i| ≤ 352 := by
  have ht' : t∈Icc (0:ℝ) 111 := ⟨by linarith [ht.1],ht.2⟩
  have hu := C.later_input ht i
  have hd := drive_bounds hu.1 (G.pulse_mem t i) (mindValue (G.state t) i)
  have he : |drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)-G.input t i| ≤ 1/10 := by
    rw [abs_of_nonneg (by linarith [hd.1])]
    have hh := mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ 2*tiny by norm_num [tiny])
    norm_num [rootTiny,tiny] at hd hh
    linarith
  have hr : |tiny*mindTrace (G.state t) i ()| ≤ 2*tiny := by
    rw [abs_mul,abs_of_pos tiny_pos,abs_of_nonneg (C.trace t ht' i).1]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (C.trace t ht' i).2 tiny_pos.le
  have hh := ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add he hr)) (C.later_prediction ⟨ht.1.le,ht.2⟩ i)))
  rw [show raw (G.state t) (G.input t) (G.pulse t) i-G.input t i=
    (drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)-G.input t i)+
      tiny*mindTrace (G.state t) i ()+∑ j,mindRelation (G.state t) i j*mindActivity (G.state t) j by
        unfold raw;ring]
  have hs : 2*tiny < 1/10 := by norm_num [tiny]
  linarith

theorem preparation_input {t : ℝ} (ht : t∈Ioc (1:ℝ) 101) (i : Fin 8) :
    |G.input t i-preparationFraction i/rootTiny| ≤ 11 := by
  obtain ⟨mark,hm⟩ := C.input t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hb := bonus_bounds 6 checkingCode checking_code mark i
  rw [hm]
  change |baseline taught t i+bonus 6 checkingCode mark i-preparationFraction i/rootTiny| ≤ _
  fin_cases i <;> norm_num [baseline,not_le.mpr ht.1,ht.2,preparationFraction,rootTiny,tiny] at hb ⊢ <;>
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The entire normalization pool is paid for. The large preparation
stream drives p to .1 and z to .88 while all other coordinates decay. -/
theorem preparation_target {t : ℝ} (ht : t∈Ioc (1:ℝ) 101) (i : Fin 8) :
    |G.target i t-preparationActivity i| ≤ 10000*rootTiny := by
  let A := fun j ↦ max (raw (G.state t) (G.input t) (G.pulse t) j) 0
  let P := pool 10 A
  have hraw (j : Fin 8) : |A j-preparationFraction j/rootTiny| ≤ 363 := by
    have hh := (abs_sub_le (raw (G.state t) (G.input t) (G.pulse t) j) (G.input t j)
      (preparationFraction j/rootTiny)).trans
        (add_le_add (C.later_raw ⟨ht.1,by linarith [ht.2]⟩ j) (C.preparation_input ht j))
    have hm := abs_max_sub_max_le_abs
      (raw (G.state t) (G.input t) (G.pulse t) j) (preparationFraction j/rootTiny) 0
    rw [max_eq_left (div_nonneg (preparation_fraction_bounds j).1 rootTiny_pos.le)] at hm
    exact hm.trans (by linarith)
  have hp : |P-1/rootTiny| ≤ 2914 := by
    have hs := sum_bound (fun j ↦ A j-preparationFraction j/rootTiny) hraw
    have he : P-1/rootTiny=10+∑ j,(A j-preparationFraction j/rootTiny) := by
      dsimp only [P,pool]
      rw [Finset.sum_sub_distrib,← Finset.sum_div,preparation_fraction_sum]
      ring
    rw [he]
    exact (abs_add_le _ _).trans (by norm_num at hs ⊢;linarith)
  have hP : 1/(2*rootTiny) ≤ P := by
    have hh := (abs_le.mp hp).1
    norm_num [rootTiny] at hh ⊢
    linarith
  have hP0 : 0 < P := (by norm_num [rootTiny] : (0:ℝ)<1/(2*rootTiny)).trans_le hP
  have hf : |A i/P-preparationFraction i| ≤ 10000*rootTiny := by
    have he : A i/P-preparationFraction i=
      ((A i-preparationFraction i/rootTiny)+preparationFraction i*(1/rootTiny-P))/P := by
      field_simp
      ring
    have hm : |preparationFraction i*(1/rootTiny-P)| ≤ 2914 := by
      rw [abs_mul,abs_of_nonneg (preparation_fraction_bounds i).1,abs_sub_comm]
      exact (mul_le_mul (preparation_fraction_bounds i).2 hp (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hn := (abs_add_le _ _).trans (add_le_add (hraw i) hm)
    rw [he,abs_div,abs_of_pos hP0]
    apply (div_le_iff₀ hP0).mpr
    have hh := mul_le_mul_of_nonneg_left hP (show 0 ≤ 10000*rootTiny by norm_num [rootTiny])
    norm_num [rootTiny] at hh hn ⊢
    linarith
  rw [C.target,preparation_activity_eq]
  change |max (A i/P-1/100) 0-max (preparationFraction i-1/100) 0| ≤ _
  exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa only [sub_sub_sub_cancel_right] using hf)

end Corridor
end
end MindFormal.A640Arithmetic.History
