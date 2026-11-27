import MindFormal.Tools.A695LogicPaper.RejectionLoop
import MindFormal.Tools.A695LogicPaper.SecuritySelection

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

def cumulativeChoice : {m : ℕ} → (Fin (m+1) → ℕ) → (Fin (m+1) → ℕ) → ℕ → ℕ → ℕ
  | 0,_,labels,_,_ => labels 0
  | m+1,counts,labels,acc,threshold =>
    if threshold≤acc+counts 0 then labels 0 else
      cumulativeChoice (fun i : Fin (m+1) ↦ counts i.succ)
        (fun i : Fin (m+1) ↦ labels i.succ) (acc+counts 0) threshold

theorem cumulativeChoice_select {m : ℕ} (counts labels : Fin (m+1) → ℕ) (acc k : ℕ) :
    cumulativeChoice counts labels acc (acc+k+1)=
      labels (SecurityProgram.selectCount counts k) := by
  induction m generalizing acc k with
  | zero => rfl
  | succ m ih =>
    have he : acc+k+1≤acc+counts 0 ↔ k<counts 0 := by omega
    simp only [cumulativeChoice,SecurityProgram.selectCount,he]
    by_cases h : k<counts 0
    · simp [h]
    · simp only [h,ite_false]
      have ht : acc+k+1=acc+counts 0+(k-counts 0)+1 := by omega
      rw [ht,ih]

def cumulative : {m : ℕ} → (Fin (m+1) → ℕ) → (Fin (m+1) → ℕ) → ℕ → ℕ → Builder ℕ
  | 0,_,labels,_,_ => ret (labels 0)
  | m+1,counts,labels,acc,threshold =>
    bind (put (.add acc (counts 0))) (fun endpoint ↦
      bind (cumulative (fun i : Fin (m+1) ↦ counts i.succ)
        (fun i : Fin (m+1) ↦ labels i.succ) endpoint threshold) (fun other ↦
          bind (put (.ge endpoint threshold)) (fun test ↦
            put (.select test other (labels 0)))))

theorem cumulative_safe {m : ℕ} (counts labels : Fin (m+1) → ℕ) (acc threshold : ℕ) :
    Safe (cumulative counts labels acc threshold) := by
  induction m generalizing acc with
  | zero => exact safe_ret _
  | succ m ih =>
    exact safe_bind _ _ (safe_put _) (fun endpoint ↦
      safe_bind _ _ (ih _ _ endpoint) (fun other ↦
        safe_bind _ _ (safe_put _) (fun test ↦ safe_put _)))

/-- Prefix sums, comparisons and the selected label are actual arithmetic
commands. Every row is visited even when its cumulative test succeeds. -/
theorem cumulative_spec {m : ℕ} (counts labels : Fin (m+1) → ℕ) (acc threshold fresh : ℕ)
    (v : Values) (hc : ∀ i,counts i<fresh) (hl : ∀ i,labels i<fresh)
    (hp : acc<fresh) (ht : threshold<fresh) :
    (cumulative counts labels acc threshold fresh).commands.length=3*m ∧
    (cumulative counts labels acc threshold fresh).result<
      (cumulative counts labels acc threshold fresh).next ∧
    evaluate (cumulative counts labels acc threshold fresh).commands v
      (cumulative counts labels acc threshold fresh).result=
        cumulativeChoice (fun i ↦ v (counts i)) (fun i ↦ v (labels i)) (v acc) (v threshold) := by
  induction m generalizing acc fresh v with
  | zero => simp [cumulative,ret,evaluate,cumulativeChoice,hl]
  | succ m ih =>
    let a := put (.add acc (counts 0)) fresh
    let w := evaluate a.commands v
    have ha := put_value (.add acc (counts 0)) fresh v
    have hwa : w fresh=v acc+v (counts 0) := ha
    have hpres : ∀ r,r<fresh → w r=v r := fun r hr ↦ safe_preserves _ (safe_put _) fresh v r hr
    let b := cumulative (fun i : Fin (m+1) ↦ counts i.succ)
      (fun i : Fin (m+1) ↦ labels i.succ) fresh threshold (fresh+1)
    let u := evaluate b.commands w
    have hb := ih (fun i : Fin (m+1) ↦ counts i.succ)
      (fun i : Fin (m+1) ↦ labels i.succ) fresh (fresh+1) w
      (fun i ↦ by have h:=hc i.succ; omega) (fun i ↦ by have h:=hl i.succ; omega)
      (by omega) (by omega)
    have hn : b.next=fresh+1+3*m := by
      have h := cumulative_safe (fun i : Fin (m+1) ↦ counts i.succ)
        (fun i : Fin (m+1) ↦ labels i.succ) fresh threshold
      rw [(h (fresh+1)).1,hb.1]
    have hup : ∀ r,r<fresh+1 → u r=w r := fun r hr ↦
      safe_preserves _ (cumulative_safe _ _ _ _) (fresh+1) w r hr
    have hlabel : u (labels 0)=v (labels 0) :=
      (hup _ (by have h:=hl 0; omega)).trans (hpres _ (hl 0))
    have hthreshold : u threshold=v threshold := (hup _ (by omega)).trans (hpres _ ht)
    have hend : u fresh=v acc+v (counts 0) := (hup _ (by omega)).trans hwa
    have hbc : (fun i : Fin (m+1) ↦ w (counts i.succ))=
        (fun i : Fin (m+1) ↦ v (counts i.succ)) := by
      funext i
      exact hpres _ (hc i.succ)
    have hbl : (fun i : Fin (m+1) ↦ w (labels i.succ))=
        (fun i : Fin (m+1) ↦ v (labels i.succ)) := by
      funext i
      exact hpres _ (hl i.succ)
    have hvalue : u b.result=cumulativeChoice
        (fun i : Fin (m+1) ↦ v (counts i.succ)) (fun i : Fin (m+1) ↦ v (labels i.succ))
          (v acc+v (counts 0)) (v threshold) := by
      have h := hb.2.2
      rw [hbc,hbl,hwa,hpres threshold ht] at h
      exact h
    change (a.commands++(b.commands++_)).length=_ ∧ _ ∧ _
    refine ⟨?_,?_,?_⟩
    · simp [a,put,bind,b,hb.1]
      omega
    · change b.next+1<b.next+2
      omega
    · change evaluate (a.commands++(b.commands++_)) v (b.next+1)=_
      rw [evaluate_append,evaluate_append]
      change evaluate [Command.mk b.next (.ge fresh threshold),
        Command.mk (b.next+1) (.select b.next b.result (labels 0))] u (b.next+1)=_
      have hr : b.result<b.next := hb.2.1
      have hlb : labels 0<b.next := by have h:=hl 0; omega
      have he : fresh<b.next := by omega
      have ht' : threshold<b.next := by omega
      simp only [evaluate,Command.eval,Operation.eval]
      simp (disch := omega) only [Function.update_self,Function.update_of_ne]
      rw [hlabel,hthreshold,hend,hvalue]
      by_cases h : v threshold≤v acc+v (counts 0)
      · simp [cumulativeChoice,h]
      · simp [cumulativeChoice,h]

end MindFormal.A695LogicPaper.IntegerProgram
