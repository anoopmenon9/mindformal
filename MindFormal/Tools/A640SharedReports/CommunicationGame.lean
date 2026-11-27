import MindFormal.Tools.A640SharedReports.MenuPure
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports.CommunicationGame
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A B:Type*}

def success (s:Finset A) (t:Finset B) : Prop := s.Nonempty ∧ t.Nonempty

def payoffA (b c:ℝ) (i:A) (s:Finset A) (t:Finset B) : ℝ :=
  (if success s t then b else 0)-(if i∈s then c else 0)
def payoffB (b c:ℝ) (i:B) (s:Finset A) (t:Finset B) : ℝ :=
  (if success s t then b else 0)-(if i∈t then c else 0)

def Nash (b cA cB:ℝ) (s:Finset A) (t:Finset B) : Prop :=
  (∀ i,payoffA b cA i (insert i s) t≤payoffA b cA i s t ∧
    payoffA b cA i (s.erase i) t≤payoffA b cA i s t) ∧
  (∀ i,payoffB b cB i s (insert i t)≤payoffB b cB i s t ∧
    payoffB b cB i s (t.erase i)≤payoffB b cB i s t)

theorem silent {b cA cB:ℝ} (hcA:0<cA) (hcB:0<cB) :
    Nash b cA cB (∅:Finset A) (∅:Finset B) := by
  constructor <;> intro i <;> simp [payoffA,payoffB,success,hcA.le,hcB.le]

theorem productive {b cA cB:ℝ} (hcA:0<cA) (hcB:0<cB)
    (hbA:cA<b) (hbB:cB<b) (a:A) (d:B) :
    Nash b cA cB {a} {d} := by
  constructor
  · intro i
    by_cases h:i=a
    · subst i
      simp [payoffA,success,hbA.le]
    · simp [payoffA,success,h,hcA.le]
  · intro i
    by_cases h:i=d
    · subst i
      simp [payoffB,success,hbB.le]
    · simp [payoffB,success,h,hcB.le]

theorem unsuccessful_silent {b cA cB:ℝ} (hcA:0<cA) (hcB:0<cB)
    {s:Finset A} {t:Finset B} (hn:Nash b cA cB s t) (hf:¬success s t) :
    s=∅ ∧ t=∅ := by
  constructor
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hfe:¬success (s.erase i) t := by
      rintro ⟨ha,hb⟩
      exact hf ⟨ha.mono (Finset.erase_subset _ _),hb⟩
    have hh:=(hn.1 i).2
    simp only [payoffA,ite_eq_right hf,ite_eq_left hi,Finset.notMem_erase,ite_false,hfe,sub_zero] at hh
    linarith
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hfe:¬success s (t.erase i) := by
      rintro ⟨ha,hb⟩
      exact hf ⟨ha,hb.mono (Finset.erase_subset _ _)⟩
    have hh:=(hn.2 i).2
    simp only [payoffB,ite_eq_right hf,ite_eq_left hi,Finset.notMem_erase,ite_false,hfe,sub_zero] at hh
    linarith

theorem successful_singletons {b cA cB:ℝ} (hcA:0<cA) (hcB:0<cB)
    {s:Finset A} {t:Finset B} (hn:Nash b cA cB s t) (hs:success s t) :
    (∃ a,s={a}) ∧ ∃ d,t={d} := by
  obtain ⟨a,ha⟩:=hs.1
  obtain ⟨d,hd⟩:=hs.2
  constructor
  · refine ⟨a,Finset.eq_singleton_iff_unique_mem.mpr ⟨ha,?_⟩⟩
    intro i hi
    by_contra hia
    have he:(s.erase i).Nonempty:=⟨a,Finset.mem_erase.mpr ⟨Ne.symm hia,ha⟩⟩
    have hf:success (s.erase i) t:=⟨he,hs.2⟩
    have hh:=(hn.1 i).2
    simp only [payoffA,ite_eq_left hs,ite_eq_left hf,ite_eq_left hi,Finset.notMem_erase,ite_false,sub_zero] at hh
    linarith
  · refine ⟨d,Finset.eq_singleton_iff_unique_mem.mpr ⟨hd,?_⟩⟩
    intro i hi
    by_contra hid
    have he:(t.erase i).Nonempty:=⟨d,Finset.mem_erase.mpr ⟨Ne.symm hid,hd⟩⟩
    have hf:success s (t.erase i):=⟨hs.1,he⟩
    have hh:=(hn.2 i).2
    simp only [payoffB,ite_eq_left hs,ite_eq_left hf,ite_eq_left hi,Finset.notMem_erase,ite_false,sub_zero] at hh
    linarith

/-- Exhaustive pure own-menu Nash test, including absent kinds. -/
theorem pure_iff {b cA cB:ℝ} (hcA:0<cA) (hcB:0<cB) (hbA:cA<b) (hbB:cB<b)
    (s:Finset A) (t:Finset B) :
    Nash b cA cB s t ↔ (s=∅ ∧ t=∅) ∨ (∃ a,s={a}) ∧ ∃ d,t={d} := by
  constructor
  · intro hn
    by_cases hs:success s t
    · exact Or.inr (successful_singletons hcA hcB hn hs)
    · exact Or.inl (unsuccessful_silent hcA hcB hn hs)
  · rintro (⟨rfl,rfl⟩ | ⟨⟨a,rfl⟩,⟨d,rfl⟩⟩)
    · exact silent hcA hcB
    · exact productive hcA hcB hbA hbB a d

def ownA (send:Bool) (i:A) (s:Finset A) : Finset A :=
  if send then insert i s else s.erase i
def ownB (send:Bool) (i:B) (t:Finset B) : Finset B :=
  if send then insert i t else t.erase i

theorem bool_menu_iff (b cA cB:ℝ) (s:Finset A) (t:Finset B) :
    Nash b cA cB s t ↔
      (∀ i (d:Bool),payoffA b cA i (ownA d i s) t ≤ payoffA b cA i s t) ∧
      (∀ i (d:Bool),payoffB b cB i s (ownB d i t) ≤ payoffB b cB i s t) := by
  simp only [Nash,Bool.forall_bool,ownA,ownB,Bool.false_eq_true,ite_false,ite_true]
  constructor <;> rintro ⟨hA,hB⟩ <;>
    exact ⟨fun i ↦ ⟨(hA i).2,(hA i).1⟩,fun i ↦ ⟨(hB i).2,(hB i).1⟩⟩

theorem homogeneous_A {b cA cB:ℝ} [IsEmpty B]
    (hcA:0<cA) (hcB:0<cB) (hbA:cA<b) (hbB:cB<b)
    (s:Finset A) (t:Finset B) : Nash b cA cB s t ↔ s=∅ ∧ t=∅ := by
  rw [pure_iff hcA hcB hbA hbB]
  constructor
  · rintro (h | ⟨_,⟨d,_⟩⟩)
    · exact h
    · exact isEmptyElim d
  · exact Or.inl

theorem homogeneous_B {b cA cB:ℝ} [IsEmpty A]
    (hcA:0<cA) (hcB:0<cB) (hbA:cA<b) (hbB:cB<b)
    (s:Finset A) (t:Finset B) : Nash b cA cB s t ↔ s=∅ ∧ t=∅ := by
  rw [pure_iff hcA hcB hbA hbB]
  constructor
  · rintro (h | ⟨⟨a,_⟩,_⟩)
    · exact h
    · exact isEmptyElim a
  · exact Or.inl

variable [Fintype A] [Fintype B]

def meanPayoff (b cA cB:ℝ) (s:Finset A) (t:Finset B) : ℝ :=
  ((∑ i,payoffA b cA i s t)+(∑ j,payoffB b cB j s t))/
    (Fintype.card A+Fintype.card B:ℕ)

theorem sum_cost (c:ℝ) (s:Finset A) :
    (∑ i,if i∈s then c else 0)=(s.card:ℝ)*c := by
  rw [← Finset.sum_filter]
  have he:Finset.univ.filter (fun i ↦ i∈s)=s:=by ext i;simp
  rw [he]
  simp

theorem mean_eq (b cA cB:ℝ) (s:Finset A) (t:Finset B)
    (hN:0<Fintype.card A+Fintype.card B) :
    meanPayoff b cA cB s t=(if success s t then b else 0)-
      ((s.card:ℝ)*cA+(t.card:ℝ)*cB)/(Fintype.card A+Fintype.card B:ℕ) := by
  have hn:(Fintype.card A+Fintype.card B:ℕ)≠0:=Nat.ne_of_gt hN
  have hnr:(Fintype.card A:ℝ)+(Fintype.card B:ℝ)≠0:=by exact_mod_cast hn
  unfold meanPayoff payoffA payoffB
  simp only [Finset.sum_sub_distrib,sum_cost,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  push_cast
  field_simp [hnr]
  ring

theorem productive_mean {b cA cB:ℝ} (hcA:0<cA) (_hcB:0<cB)
    (hbA:cA<b) (hbB:cB<b) (a:A) (d:B) :
    meanPayoff b cA cB {a} {d}=b-(cA+cB)/(Fintype.card A+Fintype.card B:ℕ) ∧
      0 < meanPayoff b cA cB {a} {d} := by
  have ha:1 ≤ Fintype.card A:=Fintype.card_pos_iff.mpr ⟨a⟩
  have hd:1 ≤ Fintype.card B:=Fintype.card_pos_iff.mpr ⟨d⟩
  have hn:0<Fintype.card A+Fintype.card B:=by omega
  rw [mean_eq b cA cB _ _ hn]
  simp only [success,Finset.singleton_nonempty,and_self,ite_true,Finset.card_singleton,Nat.cast_one,one_mul]
  refine ⟨trivial,?_⟩
  have hN:(2:ℝ) ≤ (Fintype.card A+Fintype.card B:ℕ):=by exact_mod_cast (show 2 ≤ Fintype.card A+Fintype.card B by omega)
  have hNp:(0:ℝ)<(Fintype.card A+Fintype.card B:ℕ):=by linarith
  have hb:0<b:=hcA.trans hbA
  have hh:(cA+cB)/(Fintype.card A+Fintype.card B:ℕ)<b:=
    (div_lt_iff₀ hNp).mpr (by nlinarith [mul_le_mul_of_nonneg_left hN hb.le])
  linarith

theorem silent_mean (b cA cB:ℝ) : meanPayoff b cA cB (∅:Finset A) (∅:Finset B)=0 := by
  simp [meanPayoff,payoffA,payoffB,success]

end
end MindFormal.A640SharedReports.CommunicationGame
