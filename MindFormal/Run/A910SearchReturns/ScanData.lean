import MindFormal.Run.A910SearchReturns.CueData
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.NativeHistory
import MindFormal.Run.A595Carried.FirstReturn
set_option linter.style.header false
set_option linter.style.longLine false

/-! The 11.9 scan family: four contents in two blocks, the target feature 0
with the accept act 2, and the distractor feature 1 with the next act 3.
ν=σ=λ=τ=η=1, g = α = 1/500000, β = 1/2, ψ(z)=[z]₊, zero residue, c(r)=r,
D(u,q,v)=u+q, identity k, no primary delivery, constant write gain 1/1000000;
Y=O=x, attention bar 1, action bar 0, the acts 2 and 3 the outputs, action
pause 30. The world trains the first block (0 and 2 at 1) before 200,
leaves a blank until 240, trains the second block (1 and 3 at 1) until 440,
then presents the distractor feature as the ready cue and, after each act
from 450 on, the next item of an n-item list whose K-th item is the target:
the k-th act from 450 is followed by item k+1, an accept act or the n-th
next act ends the list. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal
attribute [local instance] Classical.propDecidable

abbrev ScanState := MindState (Fin 4) 1 Unit Unit

/-- The family's complete coefficients. -/
def scanData : MindDriftData (Fin 4) 1 Unit Unit where
  activity := pilotActivity (1 / 500000) (by norm_num) (by norm_num)
  transform := pilotTransform
  β := 1 / 2
  η _ := 1
  τ _ := 1
  rate _ := 1
  drive u q _ := u + q
  residue _ := 0
  presence r := r ()
  presenceDerivative _ _ := 1
  reward _ _ := 0
  response δ := δ
  gain _ := 1 / 1000000

/-- Y = O = x; awareness 1/500000; attention bar 1; action bar 0; the acts are 2 and 3. -/
def scanReads : PhysicalNativeReads 4 1 Unit where
  attention := ⟨fun z ↦ z.val.1, by fun_prop⟩
  output := ⟨fun z ↦ z.val.1, by fun_prop⟩
  outputs i := decide (2 ≤ i.val)
  awarenessBar := 1 / 500000
  attentionBar := 1
  actionBar := 0

/-- Acts at or after 450 in the first 64 slots of a history. -/
def scanCount (h : FiniteActionHistory (Fin 4)) : ℕ :=
  ∑ k ∈ Finset.range 64, if (h.val k).2 ≠ Sum.inr () ∧ 450 ≤ (h.val k).1 then 1 else 0

/-- An accept act at or after 450 among the first 64 slots. -/
def scanAccepted (h : FiniteActionHistory (Fin 4)) : Prop :=
  ∃ k : Fin 64, (h.val k).2 = Sum.inl 2 ∧ 450 ≤ (h.val k).1

/-- The world's read on a strict past h. -/
def scanRead (n K : ℕ) (t : ℝ) (h : FiniteActionHistory (Fin 4)) (i : Fin 4) : ℝ :=
  if t < 200 then (if i = 0 ∨ i = 2 then 1 else 0)
  else if t < 240 then 0
  else if t < 440 then (if i = 1 ∨ i = 3 then 1 else 0)
  else if scanAccepted h ∨ n < scanCount h then 0
  else if scanCount h = K then (if i = 0 then 1 else 0)
  else (if i = 1 then 1 else 0)

theorem scanRead_bounds (n K : ℕ) (t : ℝ) (h : FiniteActionHistory (Fin 4)) (i : Fin 4) :
    0 ≤ scanRead n K t h i ∧ scanRead n K t h i ≤ 1 := by
  unfold scanRead
  split_ifs <;> norm_num

theorem slot_measurable (k : ℕ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 4) ↦ p.2.val k) :=
  (measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_snd)

theorem scanCount_measurable :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 4) ↦ scanCount p.2) := by
  unfold scanCount
  apply Finset.measurable_sum
  intro k _
  have hk := slot_measurable k
  have hs : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 4) |
      (p.2.val k).2 ≠ Sum.inr () ∧ 450 ≤ (p.2.val k).1} := by
    refine MeasurableSet.inter ?_ (measurableSet_le measurable_const hk.fst)
    have : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 4) | (p.2.val k).2 = Sum.inr ()} :=
      hk.snd (measurableSet_singleton _)
    exact this.compl
  exact Measurable.ite hs measurable_const measurable_const

theorem scanAccepted_measurable :
    MeasurableSet {p : ℝ × FiniteActionHistory (Fin 4) | scanAccepted p.2} := by
  unfold scanAccepted
  simp_rw [ofPred_exists]
  apply MeasurableSet.iUnion; intro k
  have hk := slot_measurable k
  exact (hk.snd (measurableSet_singleton _)).inter (measurableSet_le measurable_const hk.fst)

theorem scanRead_measurable (n K : ℕ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 4) ↦ scanRead n K p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  have hc := scanCount_measurable
  have h1 : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 4) | n < scanCount p.2} :=
    hc (t := {m : ℕ | n < m}) (MeasurableSet.of_discrete)
  have hA : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 4) |
      scanAccepted p.2 ∨ n < scanCount p.2} :=
    scanAccepted_measurable.union h1
  have hK : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 4) | scanCount p.2 = K} :=
    hc (t := {K}) (MeasurableSet.of_discrete)
  simp only [scanRead]
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const ?_
  exact Measurable.ite hA measurable_const (Measurable.ite hK measurable_const measurable_const)

/-- One actual run of the scan family for an n-item list with its target at K. -/
structure ScanSetup (G : PhysicalGlobalData 4 1 Unit Unit) (n K : ℕ) : Prop where
  data : G.data = scanData
  read : ∀ t h, 0 ≤ t → G.read t h = scanRead n K t h
  reads : G.reads = scanReads
  focus_pause : G.pause true = 1
  action_pause : G.pause false = 30
  start : G.state 0 = 0

/-- Every original innovation within b through 780. -/
def ScanNoise (G : PhysicalGlobalData 4 1 Unit Unit) (b : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 780, ∀ c, |G.driver t.toNNReal c| ≤ b

end
end MindFormal.A910SearchReturns
