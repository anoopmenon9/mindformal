import MindFormal.Example.A695GamesRoles.LearnerInputs

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def tiny : ℝ := 1/(10:ℝ)^40
def queryDrive (i : Fin 7) : ℝ :=
  if i=0 ∨ i=1 then 20+1/250000000 else if i=4 then 100 else 0

def queryLinks (arm : Bool) (x : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  if i=0 then 80*x 2-40*x 3 else if i=1 then 20*x 2+20*x 3
  else if i=2 then 20*forecast arm*x 4
  else if i=3 then 20*(1-forecast arm)*x 4 else 0

def queryRaw (arm : Bool) (x : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  queryDrive i+queryLinks arm x i

theorem incoming_query (arm : Bool) (x : Fin 7 → ℝ) (i : Fin 7) :
    (∑ j,mindRelation (focalStart arm) i j*x j)=queryLinks arm x i := by
  cases arm <;> fin_cases i <;>
    norm_num [mindRelation,focalStart,acquired,forecast,queryLinks,Fin.sum_univ_succ] <;> ring

variable (G : SharpPath 7 2 Unit Unit) {K : ℕ} {epsilon : ℝ}
    {arm : Bool} (he : 0 < epsilon) (hd : G.data=nativeData 0 K epsilon he)

include hd in
theorem focal_inputs_small {t : ℝ}
    (hx : ∀ i,mindActivity (G.state t) i ∈ Icc (0 : ℝ) 2)
    (hr : ∀ i,mindTrace (G.state t) i () ∈ Icc (0 : ℝ) 2)
    (hW : ∀ i j,|mindRelation (G.state t) i j-mindRelation (focalStart arm) i j| ≤ tiny)
    (he6 : epsilon^6 ≤ tiny)
    (hu : ∀ i : Fin 7,i.val < 5 → G.input t i=queryDrive i) :
    ∀ i : Fin 7,i.val < 5 →
      |assembledInputs G.data (G.input t) (G.pulse t) (G.state t) i-
        max (queryRaw arm (mindActivity (G.state t)) i) 0| ≤ 19*tiny := by
  intro i hi
  have hh := frozen_input_error G he hd (focalStart arm) t hx hr hW (G.input t)
    (inputError := 0) (by simp) i
  rw [incoming_query,hu i hi] at hh
  change |_ - max (queryRaw arm (mindActivity (G.state t)) i) 0| ≤ _ at hh
  exact hh.trans (by linarith)

def actualInput (G : SharpPath 7 2 Unit Unit) (t : ℝ) : Fin 7 → ℝ :=
  assembledInputs G.data (G.input t) (G.pulse t) (G.state t)
def actualPool (G : SharpPath 7 2 Unit Unit) (t : ℝ) : ℝ :=
  pool G.data.activity.σ (actualInput G t)

theorem actualInput_nonnegative (G : SharpPath 7 2 Unit Unit) (t : ℝ) (i : Fin 7) :
    0 ≤ actualInput G t i := G.data.transform.nonneg _

theorem actualPool_positive (G : SharpPath 7 2 Unit Unit) (t : ℝ) :
    0 < actualPool G t :=
  pool_pos _ _ G.data.activity.σ_pos (actualInput_nonnegative G t)

theorem actualInput_le_pool (G : SharpPath 7 2 Unit Unit) (t : ℝ) (i : Fin 7) :
    actualInput G t i ≤ actualPool G t := by
  have hh := Finset.single_le_sum
    (fun j (_ : j∈(Finset.univ : Finset (Fin 7))) ↦ actualInput_nonnegative G t j)
    (Finset.mem_univ i)
  dsimp [actualPool,pool]
  linarith [G.data.activity.σ_pos]

include hd in
theorem focal_cue_target {t : ℝ}
    (hp : actualPool G t ≤ 10000)
    (hJ : ∀ i : Fin 7,i.val < 5 →
      |actualInput G t i-max (queryRaw arm (mindActivity (G.state t)) i) 0| ≤ 19*tiny) :
    99 ≤ actualPool G t ∧ (9/1000 : ℝ) ≤ G.target 4 t := by
  have hj := abs_le.mp (hJ 4 (by norm_num))
  norm_num [queryRaw,queryDrive,queryLinks] at hj
  have hj99 : 99 ≤ actualInput G t 4 := by norm_num [tiny] at hj ⊢; linarith [hj.1]
  constructor
  · exact hj99.trans (actualInput_le_pool G t 4)
  · have hfrac : (91/10000 : ℝ) ≤ actualInput G t 4/actualPool G t := by
      apply (le_div_iff₀ (actualPool_positive G t)).mpr
      nlinarith [hp]
    change _ ≤ max (actualInput G t 4/actualPool G t-G.data.activity.g) 0
    rw [hd,(native_parameters 0 K epsilon he).2.2.1]
    apply le_trans _ (le_max_left _ _)
    nlinarith

end
end MindFormal.A695GamesRoles.Learner
