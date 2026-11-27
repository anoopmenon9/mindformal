import MindFormal.Example.A617Judgment.SequentialParameters
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set

def levels (different boost : Bool) (k : Fin 4) (i : Fin 5) : ℚ :=
  if i=0 then 493 / 500 else if i=1 then 507 / 500 else
  if i=2 then (if k=0 then (if different then 3 else 1 / 10) else 0) else
  if i=3 then (if k=2 then 1 / 10 else 0) else
  if boost then (if k=0 then 2000 else 0) else 20

def stage (t : ℝ) : Fin 4 :=
  if t < 1 then 0 else if t ≤ 11 / 10 then 1 else if t < 21 / 10 then 2 else 3

theorem input_levels (different boost : Bool) (t : ℝ) (i : Fin 5) :
    input different boost t i = (levels different boost (stage t) i : ℝ) := by
  by_cases h0 : t < 1
  · have hk : stage t=0 := by simp [stage,h0]
    have h3 : ¬(11 / 10 < t ∧ t < 21 / 10) := by rintro ⟨h,_⟩; linarith
    cases different <;> cases boost <;> fin_cases i <;> norm_num [input,levels,hk,h0,h3]
  · by_cases h1 : t ≤ 11 / 10
    · have hk : stage t=1 := by simp [stage,h0,h1]
      have h3 : ¬(11 / 10 < t ∧ t < 21 / 10) := by rintro ⟨h,_⟩; linarith
      cases different <;> cases boost <;> fin_cases i <;> norm_num [input,levels,hk,h0,h3]
    · by_cases h2 : t < 21 / 10
      · have hk : stage t=2 := by simp [stage,h0,h1,h2]
        have h3 : 11 / 10 < t ∧ t < 21 / 10 := ⟨lt_of_not_ge h1,h2⟩
        cases different <;> cases boost <;> fin_cases i <;> norm_num [input,levels,hk,h0,h3]
      · have hk : stage t=3 := by simp [stage,h0,h1,h2]
        have h3 : ¬(11 / 10 < t ∧ t < 21 / 10) := by rintro ⟨_,h⟩; exact h2 h
        cases different <;> cases boost <;> fin_cases i <;> norm_num [input,levels,hk,h0,h3]

def pointBox (different boost : Bool) (k : Fin 4) (lo hi : Fin 5 → ℚ) :
    RationalMind.Var 5 2 Unit Unit → ℚ × ℚ
  | .inl (.inl (i,j)) => (links i j - 1 / 10000000,links i j + 1 / 10000000)
  | .inl (.inr (.inl i)) => (lo i,hi i)
  | .inl (.inr (.inr (.inl _))) => (-1 / 10000000,1 / 10000000)
  | .inl _ => (0,101 / 100)
  | .inr (.inl i) => (levels different boost k i,levels different boost k i + ReadWitness.slow)
  | .inr (.inr _) => (0,1)

def targetCheck (box : RationalMind.Var 5 2 Unit Unit → ℚ × ℚ)
    (i : Fin 5) (a b : ℚ) : Prop :=
  let e := RExpr.bound box (data.targetE i)
  e.ok = true ∧ a ≤ e.lo ∧ e.hi ≤ b

instance (box) (i) (a b) : Decidable (targetCheck box i a b) := by
  unfold targetCheck; infer_instance

def contrastE : RExpr (RationalMind.Var 5 2 Unit Unit) :=
  .mul (RExpr.sub (data.transformedE 0) (data.transformedE 1)) (.inv data.poolE)

def contrastCheck (box : RationalMind.Var 5 2 Unit Unit → ℚ × ℚ) (a b : ℚ) : Prop :=
  let e := RExpr.bound box contrastE
  e.ok = true ∧ a ≤ e.lo ∧ e.hi ≤ b

instance (box) (a b) : Decidable (contrastCheck box a b) := by
  unfold contrastCheck; infer_instance

def broadBox (different boost : Bool) (k : Fin 4) := pointBox different boost k
  (fun _ ↦ 0) (fun _ ↦ 101 / 100)

def slot2Cap (different boost : Bool) (k : Fin 4) : ℚ :=
  if k=0 then (if boost then 3 / 2000 else if different then 3 / 20 else 47 / 10000) else 0

def slot3Cap (boost : Bool) (k : Fin 4) : ℚ :=
  if k=2 then (if boost then 1 / 10 else 1 / 200) else 0

def BroadChecks : Prop := ∀ different boost k,
  targetCheck (broadBox different boost k) 2 0 (slot2Cap different boost k) ∧
  targetCheck (broadBox different boost k) 3 0 (slot3Cap boost k) ∧
  (boost=false → (∀ i : Fin 2,
    targetCheck (broadBox different boost k) i.castSucc.castSucc.castSucc 0 (1 / 4)) ∧
    targetCheck (broadBox different boost k) 4 (11 / 20) 1) ∧
  (boost=true → targetCheck (broadBox different boost k) 4
    (if k=0 then 99 / 100 else 0) (if k=0 then 1 else 0))

instance : Decidable BroadChecks := by unfold BroadChecks; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A finite rational check covers every original mode and every presentation cell.
theorem broad_checked : BroadChecks := by decide +kernel

def fineHi (boost : Bool) (i : Fin 5) : ℚ :=
  if i=2 then (if boost then 151 / 100000 else 15001 / 100000) else
  if i=3 then (if boost then 10001 / 100000 else 501 / 100000) else 101 / 100

def fineBox (different boost : Bool) (k : Fin 4) :=
  pointBox different boost k (fun _ ↦ 0) (fineHi boost)

def FineChecks : Prop :=
  targetCheck (fineBox true false 0) 2 (1 / 10) 1 ∧
  (∀ different k, targetCheck (fineBox different false k) 4 (7 / 10) (19 / 20)) ∧
  (∀ different boost k i, (i=0 ∨ i=1) → targetCheck (fineBox different boost k) i (1 / 10000) 1)

instance : Decidable FineChecks := by unfold FineChecks; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A finite rational check covers every original mode and every presentation cell.
theorem fine_checked : FineChecks := by decide +kernel

def priorBox (k : Fin 4) := pointBox true false k (fun _ ↦ 0)
  (fun i ↦ if i=3 then 1 / 100000000 else fineHi false i)

def lateBox (k : Fin 4) := pointBox true false k
  (fun i ↦ if i=2 then 31 / 2500 else 0) (fineHi false)

def sameBox (different boost : Bool) (k : Fin 4) := pointBox different boost k (fun _ ↦ 0)
  (fun i ↦ if i=2 ∧ boost=false then 157 / 50000 else fineHi boost i)

def ContrastChecks : Prop :=
  (∀ k, k=0 ∨ k=1 → contrastCheck (priorBox k) (-7 / 5000) 1) ∧
  (∀ k, k≠0 → contrastCheck (lateBox k) (1 / 1000) 1) ∧
  (∀ k, contrastCheck (sameBox false false k) (-1) (-1 / 10000)) ∧
  (∀ k, contrastCheck (sameBox true true k) (-1) (-1 / 200000))

instance : Decidable ContrastChecks := by unfold ContrastChecks; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A finite rational check covers every original mode and every presentation cell.
theorem contrast_checked : ContrastChecks := by decide +kernel

end
end MindFormal.A617Judgment.Sequential
