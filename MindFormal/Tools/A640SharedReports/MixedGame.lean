import MindFormal.Tools.A640SharedReports.CommunicationGame
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports.MixedGame
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def mass (p:ℝ) (n:ℕ) (s:Fin n→Bool) : ℝ := ∏ i,if s i then p else 1-p
def any {n:ℕ} (s:Fin n→Bool) : Prop := s≠fun _ ↦ false
def expectation (p q:ℝ) (k l:ℕ) (f:(Fin k→Bool)→(Fin l→Bool)→ℝ) : ℝ :=
  ∑ s,∑ t,mass p k s*mass q l t*f s t
def successChance (p q:ℝ) (k l:ℕ) : ℝ :=
  expectation p q k l (fun s t ↦ if any s ∧ any t then 1 else 0)
def sendValue (p q b c:ℝ) (k l:ℕ) : ℝ :=
  expectation p q k l (fun _ t ↦ (if any t then b else 0)-c)
def holdValue (p q b:ℝ) (k l:ℕ) : ℝ :=
  expectation p q k l (fun s t ↦ if any s ∧ any t then b else 0)

theorem mass_nonnegative {p:ℝ} (hp:p∈Icc (0:ℝ) 1) (n:ℕ) (s:Fin n→Bool) :
    0 ≤ mass p n s := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith [hp.1,hp.2]

theorem mass_total (p:ℝ) (n:ℕ) : (∑ s,mass p n s)=1 := by
  have h:=Fintype.prod_sum (fun (_:Fin n) (b:Bool) ↦ if b then p else 1-p)
  simpa [mass,Fintype.sum_bool] using h.symm

theorem any_chance (p:ℝ) (n:ℕ) :
    (∑ s,mass p n s*(if any s then 1 else 0))=1-(1-p)^n := by
  have he:(fun s:Fin n→Bool ↦ mass p n s*(if any s then (1:ℝ) else 0))=
      fun s ↦ mass p n s-(if s=(fun _ ↦ false) then mass p n s else 0) := by
    funext s
    by_cases hs:any s <;> simp [any] at hs ⊢ <;> simp [hs]
  rw [he,Finset.sum_sub_distrib,mass_total]
  simp [mass]

theorem success_eq (p q:ℝ) (k l:ℕ) :
    successChance p q k l=(1-(1-p)^k)*(1-(1-q)^l) := by
  have he (s:Fin k→Bool) (t:Fin l→Bool) :
      mass p k s*mass q l t*(if any s ∧ any t then (1:ℝ) else 0)=
        (mass p k s*(if any s then 1 else 0))*(mass q l t*(if any t then 1 else 0)) := by
    by_cases hs:any s <;> by_cases ht:any t <;> simp [hs,ht]
  unfold successChance expectation
  simp_rw [he,← Finset.mul_sum,← Finset.sum_mul,any_chance]

theorem hold_eq (p q b:ℝ) (k l:ℕ) :
    holdValue p q b k l=b*(1-(1-p)^k)*(1-(1-q)^l) := by
  have he (s:Fin k→Bool) (t:Fin l→Bool) :
      mass p k s*mass q l t*(if any s ∧ any t then b else 0)=
        b*(mass p k s*mass q l t*(if any s ∧ any t then 1 else 0)) := by
    split_ifs <;> ring
  unfold holdValue expectation
  simp_rw [he,← Finset.mul_sum]
  change b*successChance p q k l=_
  rw [success_eq]
  ring

theorem send_eq (p q b c:ℝ) (k l:ℕ) : sendValue p q b c k l=b*(1-(1-q)^l)-c := by
  have he (s:Fin k→Bool) (t:Fin l→Bool) :
      mass p k s*mass q l t*((if any t then b else 0)-c)=
        mass p k s*(b*(mass q l t*(if any t then 1 else 0))-c*mass q l t) := by
    split_ifs <;> ring
  unfold sendValue expectation
  simp_rw [he,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,any_chance,mass_total,mul_one]
  rw [← Finset.sum_mul,mass_total,one_mul]

theorem advantage (p q b c:ℝ) (k l:ℕ) :
    sendValue p q b c (k-1) l-holdValue p q b (k-1) l=
      b*(1-p)^(k-1)*(1-(1-q)^l)-c := by
  rw [send_eq,hold_eq]
  ring

def ownMean (p q b c:ℝ) (k l:ℕ) : ℝ :=
  p*sendValue p q b c (k-1) l+(1-p)*holdValue p q b (k-1) l

theorem ownMean_eq (p q b c:ℝ) {k:ℕ} (hk:1 ≤ k) (l:ℕ) :
    ownMean p q b c k l=b*successChance p q k l-c*p := by
  unfold ownMean
  rw [send_eq,hold_eq,success_eq]
  have he:k=(k-1)+1:=by omega
  nth_rw 2 [he]
  rw [pow_succ]
  ring

def meanPayoff (p q b cA cB:ℝ) (k l:ℕ) : ℝ :=
  ((k:ℝ)*ownMean p q b cA k l+(l:ℝ)*ownMean q p b cB l k)/(k+l:ℕ)

theorem meanPayoff_eq (p q b cA cB:ℝ) {k l:ℕ} (hk:1 ≤ k) (hl:1 ≤ l) :
    meanPayoff p q b cA cB k l=b*successChance p q k l-
      ((k:ℝ)*cA*p+(l:ℝ)*cB*q)/(k+l:ℕ) := by
  unfold meanPayoff
  rw [ownMean_eq p q b cA hk,ownMean_eq q p b cB hl,success_eq,success_eq]
  have hN:((k+l:ℕ):ℝ)≠0:=by exact_mod_cast (show k+l≠0 by omega)
  push_cast
  field_simp
  ring

def BestResponse (p send hold:ℝ) : Prop :=
  ∀ q∈Icc (0:ℝ) 1,q*send+(1-q)*hold ≤ p*send+(1-p)*hold

theorem best_response_iff {p send hold:ℝ} (hp:p∈Icc (0:ℝ) 1) :
    BestResponse p send hold ↔
      (send-hold<0 → p=0) ∧ (0<send-hold → p=1) := by
  constructor
  · intro h
    have h0:=h 0 ⟨le_rfl,by norm_num⟩
    have h1:=h 1 ⟨by norm_num,le_rfl⟩
    constructor <;> intro hd
    · nlinarith [hp.1]
    · nlinarith [hp.2]
  · rintro ⟨hn,hp'⟩ q hq
    by_cases hd:send-hold<0
    · rw [hn hd]
      nlinarith [hq.1]
    · by_cases hd':0<send-hold
      · rw [hp' hd']
        nlinarith [hq.2]
      · have he:send=hold:=by linarith
        rw [he]
        nlinarith

end
end MindFormal.A640SharedReports.MixedGame
