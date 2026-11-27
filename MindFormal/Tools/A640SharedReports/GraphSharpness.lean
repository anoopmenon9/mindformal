import MindFormal.Tools.A640SharedReports.RecordGraph

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.RecordGraph
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The two alternating pair partitions on the finite label path. -/
def pairPartition (n shift:ℕ):Setoid (Fin n):=Setoid.ker (fun x ↦ (x.val+shift)/2)
def parityLabel {n:ℕ} (x:Fin n):Fin 2:=⟨x.val%2,by omega⟩
def parityCut (n:ℕ):Setoid (Fin n):=Setoid.ker (parityLabel (n:=n))

theorem parity_surjective {n:ℕ} (hn:2 ≤ n):Function.Surjective (parityLabel (n:=n)):=by
  intro b
  fin_cases b
  · exact ⟨⟨0,by omega⟩,rfl⟩
  · exact ⟨⟨1,by omega⟩,rfl⟩

theorem pair_cut_discrete {n shift:ℕ}:
    pairPartition n shift⊓parityCut n=⊥:=by
  apply Setoid.ext
  intro x y
  constructor
  · rintro ⟨hp,hD⟩
    have hm:x.val%2=y.val%2:=congrArg Fin.val hD
    change (x.val+shift)/2=(y.val+shift)/2 at hp
    change x=y
    apply Fin.ext
    omega
  · intro h
    change x=y at h
    subst y
    exact ⟨rfl,rfl⟩

def alternatingFamily {I:Type*} (n:ℕ) (role:I→Bool):I→Setoid (Fin n):=
  fun i ↦ pairPartition n (if role i then 1 else 0)

theorem alternating_connected {I:Type*} {n:ℕ} (hn:2 ≤ n)
    (role:I→Bool) (both:Function.Surjective role):common (alternatingFamily n role)=⊤:=by
  obtain ⟨i0,hi0⟩:=both false
  obtain ⟨i1,hi1⟩:=both true
  have step (k:ℕ) (hk:k+1<n):common (alternatingFamily n role)
      ⟨k,by omega⟩ ⟨k+1,hk⟩:=by
    by_cases he:k%2=0
    · apply le_iSup (alternatingFamily n role) i0
      simp only [hi0,Bool.false_eq_true,↓reduceIte,
        Setoid.ker_def,add_zero]
      omega
    · apply le_iSup (alternatingFamily n role) i1
      simp only [hi1,↓reduceIte,Setoid.ker_def]
      omega
  have chain:∀ k,∀ hk:k<n,common (alternatingFamily n role) ⟨0,by omega⟩ ⟨k,hk⟩:=by
    intro k
    induction k with
    | zero => intro hk;exact (common _).refl' _
    | succ k ih =>
      intro hk
      exact (common _).trans' (ih (by omega)) (step k hk)
  apply Setoid.ext
  intro x y
  constructor
  · intro _;trivial
  · intro _
    exact (common _).trans' ((common _).symm' (chain x x.isLt)) (chain y y.isLt)

theorem alternating_refined {I:Type*} (n:ℕ) (role:I→Bool):
    refined (alternatingFamily n role) (parityCut n)=⊥:=by
  unfold refined common
  apply le_antisymm
  · apply iSup_le
    intro i
    change pairPartition n (if role i then 1 else 0)⊓parityCut n ≤ ⊥
    rw [pair_cut_discrete]
  · exact bot_le

/-- Sharpness for any finite number of minds, with both alternating
private partitions represented. Every cut edge is removed; duplicate
partitions add no edge and do not change either common partition. -/
theorem alternating_sharp {I:Type*} {n:ℕ} (hn:2 ≤ n)
    (role:I→Bool) (both:Function.Surjective role) :
    common (alternatingFamily n role)=⊤ ∧
    refined (alternatingFamily n role) (parityCut n)=⊥ ∧
    Fintype.card (Quotient (parityCut n))=2 ∧
    (Fintype.card (Quotient (refined (alternatingFamily n role) (parityCut n))):ℤ)-
      Fintype.card (Quotient (coarse (alternatingFamily n role) (parityCut n)))=(n:ℤ)-2 := by
  have hc:=alternating_connected hn role both
  have hr:=alternating_refined n role
  have hd:Fintype.card (Quotient (parityCut n))=2:=by
    exact (Fintype.card_congr (Setoid.quotientKerEquivOfSurjective parityLabel
      (parity_surjective hn))).trans (Fintype.card_fin 2)
  refine ⟨hc,hr,hd,?_⟩
  rw [hr,show coarse (alternatingFamily n role) (parityCut n)=parityCut n by
    simp [coarse,hc],hd]
  have hb:Fintype.card (Quotient (⊥:Setoid (Fin n)))=n:=
    (Fintype.card_congr Setoid.quotientBotEquiv).trans (Fintype.card_fin n)
  rw [hb]
  norm_num

def firstRole {N:ℕ} (i:Fin N):Bool:=decide (i.val≠0)

theorem firstRole_surjective {N:ℕ} (hN:2 ≤ N):Function.Surjective (firstRole (N:=N)):=by
  intro b
  cases b
  · exact ⟨⟨0,by omega⟩,by simp [firstRole]⟩
  · exact ⟨⟨1,by omega⟩,by simp [firstRole]⟩

end
end MindFormal.A640SharedReports.RecordGraph
