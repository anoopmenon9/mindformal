import MindFormal.Example.A695GamesRoles.LearnerValue
import MindFormal.Run.A695GamesRoles.ActivityFilter
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped BigOperators

variable (G : SharpPath 7 2 Unit Unit) {a : Fin 2} {K : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon) (hd : G.data=nativeData a K epsilon he)

include hd in
theorem frozen_input_error (z : State) (t : ℝ) {relationError inputError : ℝ}
    (hx : ∀ i, mindActivity (G.state t) i ∈ Icc (0 : ℝ) 2)
    (hr : ∀ i, mindTrace (G.state t) i () ∈ Icc (0 : ℝ) 2)
    (hW : ∀ i j, |mindRelation (G.state t) i j-mindRelation z i j| ≤ relationError)
    (u : Fin 7 → ℝ) (hu : ∀ i, |G.input t i-u i| ≤ inputError) (i : Fin 7) :
    |assembledInputs G.data (G.input t) (G.pulse t) (G.state t) i-
      max (u i+∑ j,mindRelation z i j*mindActivity (G.state t) j) 0| ≤
        inputError+14*relationError+5*epsilon^6 := by
  rw [hd,native_inputs]
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  have hdri := A630GameLearning.Source.drive_bounds (pow_nonneg he.le 6)
    (G.input_nonneg t i) (G.pulse_mem t i) (mindValue (G.state t) i)
  have hdr : |A630GameLearning.Source.drive (epsilon^6) (G.input t i) (G.pulse t i)
      (mindValue (G.state t) i)-G.input t i| ≤ 3*epsilon^6 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hdri.1)]
    linarith [hdri.2]
  have htrace : |epsilon^6*mindTrace (G.state t) i ()| ≤ 2*epsilon^6 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg he.le 6),abs_of_nonneg (hr i).1]
    nlinarith [(hr i).2]
  have hsum : |(∑ j,mindRelation (G.state t) i j*mindActivity (G.state t) j)-
      ∑ j,mindRelation z i j*mindActivity (G.state t) j| ≤ 14*relationError := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin 7,2*relationError := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sub_mul,abs_mul,abs_of_nonneg (hx j).1]
        exact (mul_le_mul_of_nonneg_right (hW i j) (hx j).1).trans (by
          nlinarith [(hx j).2,(abs_nonneg _).trans (hW i j)])
      _ = _ := by norm_num; ring
  have hh := ((abs_add_le
    (A630GameLearning.Source.drive (epsilon^6) (G.input t i) (G.pulse t i)
      (mindValue (G.state t) i)-G.input t i) (G.input t i-u i)).trans
      (add_le_add hdr (hu i)))
  have hh' := (abs_sub _ (epsilon^6*mindTrace (G.state t) i ())).trans
    (add_le_add hh htrace)
  have hh'' := (abs_add_le _ _).trans (add_le_add hh' hsum)
  convert hh'' using 1
  · congr 1
    ring
  · ring

include hd in
theorem native_pool_bound {arm : Bool} {t : ℝ}
    (he1 : epsilon ≤ 1) (hu : ∀ i,G.input t i ≤ 128)
    (hx : ∀ i,mindActivity (G.state t) i ∈ Icc (0 : ℝ) 2)
    (hW : ∀ i j,|mindRelation (G.state t) i j-mindRelation (start arm a) i j| ≤ 1) :
    pool G.data.activity.σ (assembledInputs G.data (G.input t) (G.pulse t) (G.state t))
      ∈ Icc (3/10 : ℝ) 10000 := by
  have hJ (i : Fin 7) : assembledInputs G.data (G.input t) (G.pulse t) (G.state t) i
      ∈ Icc (0 : ℝ) 1300 := by
    rw [hd,native_inputs]
    constructor
    · exact le_max_right _ _
    · apply max_le _ (by norm_num)
      have hsum : (∑ j,mindRelation (G.state t) i j*mindActivity (G.state t) j) ≤ 1134 := by
        calc
          _ ≤ ∑ _j : Fin 7,(162 : ℝ) := by
            apply Finset.sum_le_sum
            intro j _
            have hb := (abs_add_le
              (mindRelation (G.state t) i j-mindRelation (start arm a) i j)
              (mindRelation (start arm a) i j)).trans
                (add_le_add (hW i j) (start_relation_bound arm a i j))
            rw [sub_add_cancel] at hb
            norm_num only [show (1:ℝ)+80=81 by norm_num] at hb
            have hw : mindRelation (G.state t) i j ≤ 81 := (le_abs_self _).trans hb
            exact (mul_le_mul_of_nonneg_right hw (hx j).1).trans (by nlinarith [(hx j).2])
          _ = _ := by norm_num
      have hdr := A630GameLearning.Source.drive_bounds (pow_nonneg he.le 6)
        (G.input_nonneg t i) (G.pulse_mem t i) (mindValue (G.state t) i)
      have hp : epsilon^6 ≤ 1 := pow_le_one₀ he.le he1
      have htr := (G.physical t).2 i ()
      nlinarith [hdr.2,hu i,mul_nonneg (pow_nonneg he.le 6) htr]
  have hσ : G.data.activity.σ=3/10 := by rw [hd,(native_parameters a K epsilon he).2.1]
  rw [pool,hσ]
  constructor
  · have hh := Finset.sum_nonneg (fun i (_ : i∈(Finset.univ : Finset (Fin 7))) ↦ (hJ i).1)
    linarith
  · have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (hJ i).2)
    norm_num at hh
    linarith

end
end MindFormal.A695GamesRoles.Learner
