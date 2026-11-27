import MindFormal.Tools.A695LogicPaper.ArithmeticBlocks

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

/-- Normalization and strict improvement are both computed, including on
rejected counter tuples. The fixed tie rule therefore retains the old row. -/
def acceptFlag (one total denominator oldScore newScore : ℕ) : Builder ℕ :=
  bind (equal total denominator) (fun normalized ↦
    bind (greater one newScore oldScore) (fun improved ↦ put (.mul normalized improved)))

theorem acceptFlag_safe (one total denominator oldScore newScore : ℕ) :
    Safe (acceptFlag one total denominator oldScore newScore) :=
  safe_bind _ _ (equal_safe _ _) (fun _ ↦
    safe_bind _ _ (greater_safe _ _ _) (fun _ ↦ safe_put _))

theorem acceptFlag_spec (one total denominator oldScore newScore n : ℕ) (v : Values)
    (ho : one<n) (ht : total<n) (hd : denominator<n)
    (hb : oldScore<n) (hs : newScore<n) (hone : v one=1) :
    (acceptFlag one total denominator oldScore newScore n).commands.length=6 ∧
      (acceptFlag one total denominator oldScore newScore n).result<
        (acceptFlag one total denominator oldScore newScore n).next ∧
      evaluate (acceptFlag one total denominator oldScore newScore n).commands v
        (acceptFlag one total denominator oldScore newScore n).result=
          (decide (v total=v denominator ∧ v oldScore<v newScore)).toNat := by
  have hno : one≠n := by omega
  have hnt : total≠n := by omega
  have hnd : denominator≠n := by omega
  have hnb : oldScore≠n := by omega
  have hns : newScore≠n := by omega
  have hno1 : one≠n+1 := by omega
  have hnt1 : total≠n+1 := by omega
  have hnd1 : denominator≠n+1 := by omega
  have hnb1 : oldScore≠n+1 := by omega
  have hns1 : newScore≠n+1 := by omega
  have hno2 : one≠n+2 := by omega
  have hnb2 : oldScore≠n+2 := by omega
  have hns2 : newScore≠n+2 := by omega
  have hns3 : newScore≠n+3 := by omega
  dsimp [acceptFlag,equal,greater,bind,put]
  refine ⟨rfl,by omega,?_⟩
  by_cases he : v total=v denominator
  · have hle1 : v total≤v denominator := he.le
    have hle2 : v denominator≤v total := he.ge
    by_cases hi : v oldScore<v newScore <;>
      simp [evaluate,Command.eval,Operation.eval,hno,hnt,hnd,hnb,hns,
        hno1,hnb1,hns1,hno2,hnb2,hns2,hns3,hone,he,hi,
        show (v oldScore+1≤v newScore) ↔ v oldScore<v newScore by omega]
  · by_cases hle1 : v total≤v denominator <;> by_cases hle2 : v denominator≤v total
    · omega
    all_goals simp [evaluate,Command.eval,Operation.eval,hno,hnt,hnd,hnb,hns,
      hno1,hnb1,hns1,hno2,hnb2,hns2,hns3,hone,he,hle1,hle2]

end MindFormal.A695LogicPaper.IntegerProgram
