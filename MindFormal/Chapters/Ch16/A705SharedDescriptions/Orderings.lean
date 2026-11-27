import MindFormal.Example.A617Choice.Family
import MindFormal.Run.PhysicalNativeReads
import MindFormal.Equations.NativePriority
import MindFormal.Tools.A705SharedDescriptions.Carvings

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29 part 1's separate orderings, on one admitted instance (three
contents, outputs `0` and `1`, awareness bar `1/5`, action bar `1/2`, action
read `O = x`) and a declared two-case battery (cases `false, true` of equal
mass, declared target: the act `0` on `false`, `1` on `true`). A mind's
implemented read on a case is its native V choice at its complete state for
that case. More acquired links on the same carving leave the read and the
error unchanged while an extra link crowds the answer's target; more contents
above awareness come with the opposite acts. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open A617Choice

/-- The instance's primitive parameters. -/
def ordParams : PageFamily.Parameters 3 where
  activity := ⟨1, 1 / 2, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  a := 1
  m := 1
  s := 1
  rate := 1
  β := 1 / 2
  awareness := 1 / 5
  attention := 0
  action := 1 / 2
  pause := fun _ ↦ 1
  outputs := fun i ↦ decide (i.val < 2)
  saturated := false
  κ := 0
  a_pos := one_pos
  m_pos := one_pos
  s_pos := one_pos
  rate_pos := one_pos
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := by norm_num
  attention_nonneg := le_rfl
  action_nonneg := by norm_num
  pause_pos := fun _ ↦ one_pos
  κ_nonnegative := fun _ _ ↦ by simp

/-- The admitted instance: the description family with action read `O = x`. -/
abbrev ordMind : EquationInstance 3 2 Unit Unit (PageFamily.Coord 3) :=
  DescriptionFamily.mind ordParams false true

theorem ordMind_admitted : InstanceAdmission ordMind := DescriptionFamily.admission _ _ _

/-- A complete state with given activities and links, values and traces zero. -/
def ordState (x : Fin 3 → ℝ) (W : Fin 3 → Fin 3 → ℝ) : MindState (Fin 3) 2 Unit Unit := fun co ↦
  match co with
  | .inl ij => W ij.1 ij.2
  | .inr (.inl i) => x i
  | _ => 0

theorem ordState_physical {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) (W : Fin 3 → Fin 3 → ℝ) :
    PhysicalMindState (ordState x W) :=
  ⟨fun i ↦ hx i, fun _ _ ↦ le_rfl⟩

/-- The native V choice code at a physical state (action clock free). -/
def vChoice (s : PhysicalState 3 2 Unit Unit) : Fin 4 :=
  nativePriorityCode (ordMind.reads.guards false s) (ordMind.reads.scores false s)

/-- D7's aware set. -/
def awareSet (s : MindState (Fin 3) 2 Unit Unit) : Finset (Fin 3) :=
  Finset.univ.filter fun i ↦ ordMind.reads.awarenessBar ≤ mindActivity s i

theorem guard_eq {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) (W : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    ordMind.reads.guards false ⟨ordState x W, ordState_physical hx W⟩ i =
      if i.val < 2 then x i - 1 / 2 else -1 := by
  simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true, ite_false]
  simp [DescriptionFamily.mind, ordParams, physicalReadState, ordState, mindActivity]

theorem code_unique (guard score : Fin 3 → ℝ) (i : Fin 3) (hi : 0 ≤ guard i)
    (hj : ∀ j, j ≠ i → guard j < 0) : nativePriorityCode guard score = i.castSucc := by
  rcases nativePriorityCode_spec guard score with ⟨_, h⟩ | ⟨k, hk, hw⟩
  · exact absurd (h i) (not_lt.mpr hi)
  · by_cases hki : k = i
    · rw [hk, hki]
    · exact absurd hw.1 (not_le.mpr (hj k hki))

/-- The V choice is the unique output above the action bar. -/
theorem vChoice_eq {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) (W : Fin 3 → Fin 3 → ℝ) (i : Fin 3)
    (hi : i.val < 2) (hxi : 1 / 2 ≤ x i) (hj : ∀ j : Fin 3, j ≠ i → j.val < 2 → x j < 1 / 2) :
    vChoice ⟨ordState x W, ordState_physical hx W⟩ = i.castSucc := by
  apply code_unique
  · rw [guard_eq hx W]; simp only [hi, ↓reduceIte]; linarith
  · intro j hji
    rw [guard_eq hx W]
    split_ifs with h
    · linarith [hj j hji h]
    · norm_num

/-- The declared battery: two cases of mass `1/2`; the target is the act `0`
on `false` and `1` on `true`. -/
def caseMass (_ : Bool) : ℝ := 1 / 2

def caseTarget (z : Bool) : Fin 4 := if z then (1 : Fin 3).castSucc else (0 : Fin 3).castSucc

/-- The declared carving of the battery: the cases are told apart. -/
def caseCarving : Setoid Bool := ⊥

/-- The squared error of a binary hit/miss read of the target. -/
def readError (read : Bool → Fin 4) : ℝ :=
  ∑ z, caseMass z * (if read z = caseTarget z then 0 else 1)

/-- An implemented decoder: the read is the target on every case. -/
def Decoder (read : Bool → Fin 4) : Prop := ∀ z, read z = caseTarget z

/-! The link ordering: equal activities on each case; `B`'s only link is the
answer's self link, `A` adds an acquired link `1 → 2` into a competitor. -/

def linkActs : Fin 3 → ℝ := ![6 / 10, 4 / 10, 0]

def linksB : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

def linksA : Fin 3 → Fin 3 → ℝ := fun i j ↦ linksB i j + if i = 2 ∧ j = 1 then 1 else 0

theorem linkActs_nonneg : ∀ i, 0 ≤ linkActs i := by
  intro i; fin_cases i <;> norm_num [linkActs]

/-- The routes a declared set of links makes usable: its nonzero entries. -/
def routes (W : Fin 3 → Fin 3 → ℝ) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun ij ↦ W ij.1 ij.2 ≠ 0

def linkReadA (_ : Bool) : Fin 4 := vChoice ⟨ordState linkActs linksA, ordState_physical linkActs_nonneg linksA⟩
def linkReadB (_ : Bool) : Fin 4 := vChoice ⟨ordState linkActs linksB, ordState_physical linkActs_nonneg linksB⟩

theorem link_reads : (∀ z, linkReadA z = (0 : Fin 3).castSucc) ∧ ∀ z, linkReadB z = (0 : Fin 3).castSucc := by
  have h : ∀ W, vChoice ⟨ordState linkActs W, ordState_physical linkActs_nonneg W⟩ =
      (0 : Fin 3).castSucc := fun W ↦
    vChoice_eq linkActs_nonneg W 0 (by decide) (by norm_num [linkActs])
      (fun j hj hj2 ↦ by fin_cases j <;> norm_num [linkActs] at *)
  exact ⟨fun _ ↦ h linksA, fun _ ↦ h linksB⟩

theorem routesB : routes linksB = {(0, 0)} := by
  ext ⟨i, j⟩
  simp only [routes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> norm_num [linksB]

theorem routesA : routes linksA = {(0, 0), (2, 1)} := by
  ext ⟨i, j⟩
  simp only [routes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> norm_num [linksA, linksB]

theorem link_premise :
    (∀ i j, linksB i j ≤ linksA i j) ∧ routes linksB ⊂ routes linksA ∧
      ∀ i, mindActivity (ordState linkActs linksA) i = mindActivity (ordState linkActs linksB) i := by
  refine ⟨fun i j ↦ ?_, ?_, fun i ↦ rfl⟩
  · simp only [linksA]; split_ifs <;> norm_num
  · rw [routesA, routesB]; decide

theorem link_errors : readError linkReadA = 1 / 2 ∧ readError linkReadB = 1 / 2 ∧
    ¬ Decoder linkReadA ∧ ¬ Decoder linkReadB := by
  obtain ⟨ha, hb⟩ := link_reads
  have h10 : (1 : Fin 3).castSucc ≠ (0 : Fin 3).castSucc := by decide
  refine ⟨?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [readError, ha, caseTarget, caseMass]
  · simp [readError, hb, caseTarget, caseMass]
  · have := h true; rw [ha] at this; exact h10 (by simpa [caseTarget] using this.symm)
  · have := h true; rw [hb] at this; exact h10 (by simpa [caseTarget] using this.symm)

/-- MT1.9 for the extra acquired link: with no input or attention, the
answer content's normalized target is strictly lower in `A`. -/
theorem link_crowds :
    normalizedTarget ordMind.activity.σ ordMind.activity.g
        (assembledInputs ordMind.drift 0 0 (ordState linkActs linksA)) 0 <
      normalizedTarget ordMind.activity.σ ordMind.activity.g
        (assembledInputs ordMind.drift 0 0 (ordState linkActs linksB)) 0 := by
  have hd : ∀ v, DescriptionFamily.drive 1 0 0 v = 0 := fun v ↦ by
    simp [DescriptionFamily.drive, Saturation.ratio]
  simp only [normalizedTarget, pool, assembledInputs, rawInput, Fin.sum_univ_three]
  simp [EquationInstance.drift, DescriptionFamily.mind, ordParams, hd, ordState,
    mindTrace, mindRelation, mindActivity, linksA, linksB, linkActs, positivePartTransform,
    oneContentDriftData]
  norm_num

/-! The awareness ordering: `A` has a third content above awareness on each
case while its outputs' activities are swapped. -/

def actsB (z : Bool) : Fin 3 → ℝ := if z then ![4 / 10, 6 / 10, 1 / 10] else ![6 / 10, 4 / 10, 1 / 10]
def actsA (z : Bool) : Fin 3 → ℝ := if z then ![6 / 10, 4 / 10, 3 / 10] else ![4 / 10, 6 / 10, 3 / 10]

theorem actsB_nonneg (z : Bool) : ∀ i, 0 ≤ actsB z i := by
  intro i; cases z <;> fin_cases i <;> norm_num [actsB]
theorem actsA_nonneg (z : Bool) : ∀ i, 0 ≤ actsA z i := by
  intro i; cases z <;> fin_cases i <;> norm_num [actsA]

def awareReadA (z : Bool) : Fin 4 := vChoice ⟨ordState (actsA z) 0, ordState_physical (actsA_nonneg z) 0⟩
def awareReadB (z : Bool) : Fin 4 := vChoice ⟨ordState (actsB z) 0, ordState_physical (actsB_nonneg z) 0⟩

theorem aware_sets (z : Bool) :
    awareSet (ordState (actsB z) 0) = {0, 1} ∧ awareSet (ordState (actsA z) 0) = Finset.univ ∧
      awareSet (ordState (actsB z) 0) ⊂ awareSet (ordState (actsA z) 0) := by
  have hb : awareSet (ordState (actsB z) 0) = {0, 1} := by
    ext i; cases z <;> fin_cases i <;>
      simp [awareSet, DescriptionFamily.mind, ordParams, ordState, mindActivity, actsB] <;> norm_num
  have ha : awareSet (ordState (actsA z) 0) = Finset.univ := by
    ext i; cases z <;> fin_cases i <;>
      simp [awareSet, DescriptionFamily.mind, ordParams, ordState, mindActivity, actsA] <;> norm_num
  refine ⟨hb, ha, ?_⟩
  rw [hb, ha, Finset.ssubset_iff_subset_ne]
  exact ⟨Finset.subset_univ _, by decide⟩

theorem aware_reads : (∀ z, awareReadB z = caseTarget z) ∧ ∀ z, awareReadA z ≠ caseTarget z := by
  constructor
  · intro z
    cases z
    · exact vChoice_eq (actsB_nonneg false) 0 0 (by decide) (by norm_num [actsB])
        (fun j hj hj2 ↦ by fin_cases j <;> norm_num [actsB] at *)
    · exact vChoice_eq (actsB_nonneg true) 0 1 (by decide) (by norm_num [actsB])
        (fun j hj hj2 ↦ by fin_cases j <;> norm_num [actsB] at *)
  · intro z
    cases z
    · rw [awareReadA, vChoice_eq (actsA_nonneg false) 0 1 (by decide) (by norm_num [actsA])
        (fun j hj hj2 ↦ by fin_cases j <;> norm_num [actsA] at *)]
      decide
    · rw [awareReadA, vChoice_eq (actsA_nonneg true) 0 0 (by decide) (by norm_num [actsA])
        (fun j hj hj2 ↦ by fin_cases j <;> norm_num [actsA] at *)]
      decide

theorem aware_errors : readError awareReadA = 1 ∧ readError awareReadB = 0 ∧
    ¬ Decoder awareReadA ∧ Decoder awareReadB := by
  obtain ⟨hb, ha⟩ := aware_reads
  refine ⟨?_, ?_, fun h ↦ ha true (h true), hb⟩
  · simp only [readError, Fintype.sum_bool, ha true, ha false, caseMass, ↓reduceIte]; norm_num
  · simp only [readError, Fintype.sum_bool, hb true, hb false, ↓reduceIte]; norm_num

end
end MindFormal.A705SharedDescriptions
