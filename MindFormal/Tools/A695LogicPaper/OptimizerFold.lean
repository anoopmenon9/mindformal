import MindFormal.Tools.A695LogicPaper.TrialStep

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

def optimizeRows {m n : ℕ} (pay : Fin m → Fin (n+1) → ℕ)
    (zeroReg one denominator : ℕ) :
    List (Fin m → ℕ) → (Fin (m+1) → ℕ) → Builder (Fin (m+1) → ℕ)
  | [],old => ret old
  | x::xs,old => bind (trialStep x pay zeroReg one denominator old)
      (fun next ↦ optimizeRows pay zeroReg one denominator xs next)

theorem optimizeRows_safe {m n : ℕ} (pay : Fin m → Fin (n+1) → ℕ)
    (zeroReg one denominator : ℕ) (xs : List (Fin m → ℕ)) (old : Fin (m+1) → ℕ) :
    Safe (optimizeRows pay zeroReg one denominator xs old) := by
  induction xs generalizing old with
  | nil => exact safe_ret _
  | cons x xs ih => exact safe_bind _ _ (trialStep_safe _ _ _ _ _ _) (fun _ ↦ ih _)

theorem optimizeRows_spec {m n : ℕ} (pay : Fin m → Fin (n+1) → ℕ)
    (zeroReg one denominator : ℕ) (xs : List (Fin m → ℕ)) (old : Fin (m+1) → ℕ)
    (fresh : ℕ) (v : Values)
    (hp : ∀ i j,pay i j<fresh) (hz : zeroReg<fresh) (ho : one<fresh)
    (hd : denominator<fresh) (hx : ∀ x∈xs,∀ i,x i<fresh) (hb : ∀ i,old i<fresh)
    (hzero : v zeroReg=0) (hone : v one=1) :
    (optimizeRows pay zeroReg one denominator xs old fresh).commands.length=
      xs.length*(n*(2*m+2)+5*m+7) ∧
    (∀ i,(optimizeRows pay zeroReg one denominator xs old fresh).result i<
      (optimizeRows pay zeroReg one denominator xs old fresh).next) ∧
    ∀ i,evaluate (optimizeRows pay zeroReg one denominator xs old fresh).commands v
      ((optimizeRows pay zeroReg one denominator xs old fresh).result i)=
        ((xs.map (fun x ↦ fun j ↦ v (x j))).foldl
          (trialChoice (fun i j ↦ v (pay i j)) (v denominator)) (fun i ↦ v (old i))) i := by
  induction xs generalizing old fresh v with
  | nil => simp [optimizeRows,ret,evaluate,hb]
  | cons x xs ih =>
    let a := trialStep x pay zeroReg one denominator old fresh
    let w := evaluate a.commands v
    have ha := trialStep_spec x pay zeroReg one denominator old fresh v
      (hx x (by simp)) hp hz ho hd hb hzero hone
    have hn := safe_next_le _ (trialStep_safe x pay zeroReg one denominator old) fresh
    have hpres : ∀ r,r<fresh → w r=v r := fun r hr ↦
      safe_preserves _ (trialStep_safe _ _ _ _ _ _) fresh v r hr
    have hr := ih a.result a.next w (fun i j ↦ (hp i j).trans_le hn)
      (hz.trans_le hn) (ho.trans_le hn) (hd.trans_le hn)
      (fun y hy i ↦ (hx y (by simp [hy]) i).trans_le hn) ha.2.1
      ((hpres zeroReg hz).trans hzero) ((hpres one ho).trans hone)
    change (a.commands++
      (optimizeRows pay zeroReg one denominator xs a.result a.next).commands).length=_ ∧ _ ∧ _
    refine ⟨?_,hr.2.1,?_⟩
    · have hla : a.commands.length=n*(2*m+2)+5*m+7 := ha.1
      simp only [List.length_append,List.length_cons,hla,hr.1,Nat.add_mul,Nat.one_mul]
      omega
    · intro i
      change evaluate (a.commands++
        (optimizeRows pay zeroReg one denominator xs a.result a.next).commands) v
        ((optimizeRows pay zeroReg one denominator xs a.result a.next).result i)=_
      rw [evaluate_append]
      change evaluate (optimizeRows pay zeroReg one denominator xs a.result a.next).commands w
        ((optimizeRows pay zeroReg one denominator xs a.result a.next).result i)=_
      rw [hr.2.2 i]
      have hpay : (fun i j ↦ w (pay i j))=(fun i j ↦ v (pay i j)) := by
        funext i j
        exact hpres _ (hp i j)
      have hrows : (xs.map (fun y ↦ fun j ↦ w (y j)))=(xs.map (fun y ↦ fun j ↦ v (y j))) := by
        apply List.map_congr_left
        intro y hy
        funext j
        exact hpres _ (hx y (by simp [hy]) j)
      have hbest : (fun i ↦ w (a.result i))=
          trialChoice (fun i j ↦ v (pay i j)) (v denominator) (fun i ↦ v (old i))
            (fun i ↦ v (x i)) := by
        funext j
        exact ha.2.2 j
      rw [hpay,hrows,hpres denominator hd,hbest]
      rfl

end MindFormal.A695LogicPaper.IntegerProgram
