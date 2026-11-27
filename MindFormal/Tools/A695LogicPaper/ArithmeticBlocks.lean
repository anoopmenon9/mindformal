import MindFormal.Tools.A695LogicPaper.Assembly

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

def minimum (x y : ℕ) : Builder ℕ :=
  bind (put (.ge x y)) (fun c ↦ put (.select c x y))

def equal (x y : ℕ) : Builder ℕ :=
  bind (put (.ge x y)) (fun a ↦
    bind (put (.ge y x)) (fun b ↦ put (.mul a b)))

def greater (one x y : ℕ) : Builder ℕ :=
  bind (put (.add y one)) (fun next ↦ put (.ge x next))

theorem minimum_safe (x y : ℕ) : Safe (minimum x y) :=
  safe_bind _ _ (safe_put _) (fun _ ↦ safe_put _)

theorem equal_safe (x y : ℕ) : Safe (equal x y) :=
  safe_bind _ _ (safe_put _) (fun _ ↦ safe_bind _ _ (safe_put _) (fun _ ↦ safe_put _))

theorem greater_safe (one x y : ℕ) : Safe (greater one x y) :=
  safe_bind _ _ (safe_put _) (fun _ ↦ safe_put _)

theorem minimum_spec (x y n : ℕ) (hx : x<n) (hy : y<n) (v : Values) :
    (minimum x y n).commands.length=2 ∧ (minimum x y n).result<(minimum x y n).next ∧
      evaluate (minimum x y n).commands v (minimum x y n).result=min (v x) (v y) := by
  have hxn : x≠n := by omega
  have hyn : y≠n := by omega
  dsimp [minimum,bind,put]
  refine ⟨rfl,by omega,?_⟩
  by_cases h : v y≤v x
  · simp [evaluate,Command.eval,Operation.eval,hyn,h]
  · simp [evaluate,Command.eval,Operation.eval,hxn,h, min_eq_left (le_of_not_ge h)]

theorem equal_spec (x y n : ℕ) (hx : x<n) (hy : y<n) (v : Values) :
    (equal x y n).commands.length=3 ∧ (equal x y n).result<(equal x y n).next ∧
      evaluate (equal x y n).commands v (equal x y n).result=(decide (v x=v y)).toNat := by
  have hxn : x≠n := by omega
  have hyn : y≠n := by omega
  dsimp [equal,bind,put]
  refine ⟨rfl,by omega,?_⟩
  by_cases h1 : v y≤v x <;> by_cases h2 : v x≤v y <;>
    simp [evaluate,Command.eval,Operation.eval,hxn,hyn,
      h1,h2,show (v x=v y) ↔ (v y≤v x ∧ v x≤v y) by omega]

theorem greater_spec (one x y n : ℕ) (ho : one<n) (hx : x<n) (hy : y<n)
    (v : Values) (hone : v one=1) :
    (greater one x y n).commands.length=2 ∧
      (greater one x y n).result<(greater one x y n).next ∧
      evaluate (greater one x y n).commands v (greater one x y n).result=
        (decide (v y<v x)).toNat := by
  have hxn : x≠n := by omega
  have hyn : y≠n := by omega
  have ho1 : one≠n := by omega
  dsimp [greater,bind,put]
  refine ⟨rfl,by omega,?_⟩
  simp [evaluate,Command.eval,Operation.eval,hxn,hone,
    show (v y+1≤v x) ↔ v y<v x by omega]

end MindFormal.A695LogicPaper.IntegerProgram
