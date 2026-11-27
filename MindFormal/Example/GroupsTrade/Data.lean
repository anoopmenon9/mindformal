import MindFormal.Run.GroupsWorld.FiniteAdmission
import MindFormal.Example.ContractPresentation.Mind
import MindFormal.Run.PhysicalNativeReads
set_option linter.style.header false

/-! Two heterogeneous full native traders. The prepared banks represent
a quarter-unit price strictly between the two tested reservation values.
Every nontrace coordinate keeps its positive original noise. -/

namespace MindFormal.GroupsTrade
noncomputable section
open GroupsWorld ContractPresentation Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def epsilon (a : Bool) : ℝ := if a then 1/50 else 1/100

theorem epsilon_pos (a : Bool) : 0 < epsilon a := by cases a <;> norm_num [epsilon]

def trader (a : Bool) := ContractPresentation.mind (epsilon a)

def originalNoise (a : Bool) : ConstantInstanceNoise (trader a) where
  matrix := (trader a).amplitude (0, 0, 0)
  constant z := by
    funext c j
    change (mind (epsilon a)).amplitude z c j = (mind (epsilon a)).amplitude (0, 0, 0) c j
    rw [amplitude_eq, amplitude_eq]

def admission (a : Bool) : HSInstanceAdmission (trader a) :=
  hsAdmissionOfConstant (ContractPresentation.admission (epsilon_pos a)) (originalNoise a)

def prepared (a : Bool) : PhysicalState 12 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => epsilon a
    | .inr (.inl i) => if i = 0 then 1/2 else 0
    | .inr (.inr (.inl (i,b,_))) =>
        if i = 0 then if b = 0 then (if a then 2/5 else 1/4)
          else (if a then 1/4 else 1/5) else 0
    | .inr (.inr (.inr (i,_))) => if i = 0 then 1/2 else 0,
    by constructor
       · intro i; simp only [mindActivity]; split_ifs <;> norm_num
       · intro i l; simp only [mindTrace]; split_ifs <;> norm_num⟩

def representedBundle (a : Bool) (owns : Bool) (cash : ℝ) : ℝ :=
  (if owns then if a then 2/5 else 1/5 else 0) + cash

theorem represented_agreement :
    representedBundle false false (1/4) - representedBundle false true 0 = 1/20 ∧
    representedBundle true true (3/4) - representedBundle true false 1 = 3/20 ∧
    (0 : ℝ) < 1/20 ∧ (0 : ℝ) < 3/20 ∧ (1/4 : ℝ) ≤ 1 := by
  norm_num [representedBundle]

theorem prepared_scores (a : Bool) (c : Bool) (i : Fin 12) :
    (trader a).reads.scores c (prepared a) i =
      if i = 0 then (1/2 : ℝ) + (if c then epsilon a else 1) *
        (if a then 3/20 else 1/20) else 0 := by
  cases c
  · change (mind (epsilon a)).reads.output _ = _
    rw [output_eq]
    cases a <;> by_cases hi : i = 0 <;>
      norm_num [physicalReadState, prepared, mindActivity, mindValue, hi]
  · change (mind (epsilon a)).reads.attention _ = _
    rw [attention_eq]
    cases a <;> by_cases hi : i = 0 <;>
      norm_num [physicalReadState, prepared, mindActivity, mindValue, hi, epsilon]

theorem heterogeneous : (trader false).η 0 ≠ (trader true).η 0 := by
  norm_num [trader, mind, epsilon]

end
end MindFormal.GroupsTrade
