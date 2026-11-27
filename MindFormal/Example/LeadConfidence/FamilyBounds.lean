import MindFormal.Example.LeadConfidence.FullPool
import MindFormal.Example.TaskPreparations.Bounds
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped BigOperators NNReal

abbrev familyMind {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ) :=
  nonlinearMind (table υ ρ) (table_admissible hυ hρ) ρ ρ 1

/-- Exact primitive identities for all modes; the nonlinear gain and drive
do not alter the canonical derivative of the small linear presence. -/
theorem family_presence {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ)
    (r : Unit → ℝ) (hr : 0 ≤ r) :
    (familyMind hυ hρ).drift.presence r=(ρ:ℝ)*r () ∧
      (familyMind hυ hρ).drift.residue r=(ρ:ℝ)*r () ∧
      (familyMind hυ hρ).drift.presenceDerivative r ()=(ρ:ℝ) := by
  refine ⟨?_,?_,?_⟩
  · simp [familyMind,nonlinearMind,table,RationalMind.toInstance,EquationInstance.drift]
  · simp [familyMind,nonlinearMind,table,RationalMind.toInstance,EquationInstance.drift]
  · exact (table υ ρ).presenceDerivative_eq (table_admissible hυ hρ) r hr ()

/-- Identity delivery reads the two varying primary ports, for each of the
two unequal value rates. Seen-answer and rating returns are not primary. -/
theorem family_reward {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ)
    (u : Fin 6 → ℝ) (b : Fin 2) :
    (familyMind hυ hρ).drift.reward u b=u (if b=0 then 4 else 5) := by
  classical
  change (∑ i : {i : Fin 6 // i ∈ (table υ ρ).primary},
    ((if i.val=(if b=0 then 4 else 5) then 1 else 0 : ℚ):ℝ)*u i.val)=_
  have hp : (if b=0 then (4:Fin 6) else 5) ∈ (table υ ρ).primary := by
    simpa [table,TaskPreparations.data,TaskPreparations.plus,TaskPreparations.minus] using em (b=0)
  convert Finset.sum_eq_single (⟨if b=0 then 4 else 5,hp⟩ : {i // i ∈ (table υ ρ).primary}) ?_ ?_ using 1
  · simp
  · intro i _ hi
    have hn : i.val ≠ (if b=0 then 4 else 5) := fun he ↦ hi (Subtype.ext he)
    simp [hn]
  · simp

/-- Complete support error, including all background, focus and returned
input, on the coefficient box. This is uniform over chronological histories. -/
theorem family_support_error {υ ρ : ℚ} (hυ : 0<υ) (hρ : 0<ρ)
    {d W v : ℝ} (hd : |d|<3/5) (hW : 0 ≤ W)
    (s : MindState (Fin 6) 2 Unit Unit) (box : InCorridorBox 0 2 2 W v s)
    (t : ℝ) (history : FiniteActionHistory (Fin 6)) (q : Fin 6 → ℝ)
    (hq : ∀ i, q i ∈ ({0,1}:Set ℝ)) (i : Fin 6) :
    |assembledInputs (familyMind hυ hρ).drift (input d ρ t history) q s i-baseline d i| ≤
      7*(ρ:ℝ)+12*W := by
  have hρr : 0 < (ρ:ℝ) := by exact_mod_cast hρ
  have hu := input_bounds hd hρr.le t history i
  have hb := baseline_bounds hd i
  have hdri := PageFamily.drive_bounds hρr.le hu.1 (hq i) (mindValue s i)
  have hi := input_difference hρr.le d t history i
  have hdrive : |PageFamily.drive ρ (input d ρ t history i) (q i) (mindValue s i)-baseline d i| ≤ 5*(ρ:ℝ) := by
    have hh := abs_le.mp hi
    apply abs_le.mpr
    constructor <;> linarith [hdri.1,hdri.2]
  have pres := family_presence hυ hρ (mindTrace s i) (fun l ↦ (box.2.1 i l).1)
  have hres : |(familyMind hυ hρ).drift.residue (mindTrace s i)| ≤ 2*(ρ:ℝ) := by
    rw [pres.2.1,abs_mul,abs_of_pos hρr,abs_of_nonneg (box.2.1 i ()).1]
    nlinarith [(box.2.1 i ()).2]
  have hsum : |∑ j, mindRelation s i j*mindActivity s j| ≤ 12*W := by
    have hh := TaskPreparations.sum_bound (fun j ↦ mindRelation s i j*mindActivity s j)
      (A := W*2) (fun j ↦ by
        rw [abs_mul,abs_of_nonneg (box.1 j).1]
        have hw : |mindRelation s i j| ≤ W := by simpa [mindRelation] using box.2.2.1 i j
        exact mul_le_mul hw (box.1 j).2 (box.1 j).1 hW)
    convert hh using 1 ; ring
  have hraw : |rawInput (fun j ↦ (familyMind hυ hρ).drift.drive (input d ρ t history j) (q j) (mindValue s j))
      (fun j ↦ (familyMind hυ hρ).drift.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i-baseline d i| ≤
        7*(ρ:ℝ)+12*W := by
    have he : (rawInput (fun j ↦ (familyMind hυ hρ).drift.drive (input d ρ t history j) (q j) (mindValue s j))
        (fun j ↦ (familyMind hυ hρ).drift.residue (mindTrace s j))
        (mindRelation s) (mindActivity s) i-baseline d i)=
        (PageFamily.drive ρ (input d ρ t history i) (q i) (mindValue s i)-baseline d i)+
          (familyMind hυ hρ).drift.residue (mindTrace s i)+∑ j,mindRelation s i j*mindActivity s j := by
      dsimp [rawInput, familyMind,nonlinearMind,EquationInstance.drift]
      ring
    rw [he]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hdrive hres)) hsum)).trans (by ring_nf; rfl)
  change |max _ 0-baseline d i| ≤ _
  have he : max (baseline d i) 0=baseline d i := max_eq_left hb.1
  rw [← he]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa only [he] using hraw)

end
end MindFormal.LeadConfidence
