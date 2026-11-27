import MindFormal.Tools.A695LogicPaper.WordDisplays

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Natural.Semantics
noncomputable section
open Set
attribute [local instance] Classical.propDecidable Classical.decEq

def atom (i : Port) : ℕ := i.val%2

def denotes (v : ℕ → Bool) (i : Port) : Prop := v (atom i)=true

def entails (S : Set Port) (i : Port) : Prop :=
  ∀ v : ℕ → Bool,(∀ j ∈ S,denotes v j) → denotes v i

def atomSet (w : Word) : Set ℕ := {a | ∃ j ∈ w.list,atom j=a}

def equivalent (w v : Word) (i j : Port) : Prop := atomSet w=atomSet v ∧ atom i=atom j

def CM (R : Word → Port → Prop) : Prop :=
  ∀ w v j i,v.list=w.list++[j] → R w j → R w i → R v i

def Ref (R : Word → Port → Prop) : Prop := ∀ w i,i ∈ w.list → R w i

def Closed (R : Word → Port → Prop) : Prop :=
  ∀ w S i,(∀ j ∈ S,R w j) → entails S i → R w i

def Invariant (R : Word → Port → Prop) : Prop :=
  ∀ w v i j,equivalent w v i j → (R w i ↔ R v j)

theorem entails_iff (S : Set Port) (i : Port) :
    entails S i ↔ ∃ j ∈ S,atom j=atom i := by
  constructor
  · intro h
    by_contra hn
    let v := fun a ↦ decide (a ≠ atom i)
    have hv (j : Port) (hj : j ∈ S) : denotes v j := by
      have hne : atom j ≠ atom i := fun he ↦ hn ⟨j,hj,he⟩
      simpa only [denotes,v,decide_eq_true_eq] using hne
    have hh := h v hv
    simp [denotes,v] at hh
  · rintro ⟨j,hj,he⟩ v hv
    simpa only [denotes,← he] using hv j hj

theorem classical_iff (w : Word) (i : Port) :
    classical w.list i=true ↔ ∃ j ∈ w.list,atom j=atom i := by
  simp only [classical,List.any_eq_true,beq_iff_eq,atom]
  constructor <;> rintro ⟨j,hj,he⟩ <;> exact ⟨j,hj,he.symm⟩

theorem classical_control (R : Word → Port → Prop)
    (h : ∀ w i,R w i ↔ classical w.list i=true) :
    Ref R ∧ CM R ∧ Closed R ∧ Invariant R := by
  have hc (w : Word) (i : Port) : R w i ↔ ∃ j ∈ w.list,atom j=atom i :=
    (h w i).trans (classical_iff w i)
  refine ⟨?_,?_,?_,?_⟩
  · intro w i hi
    exact (hc w i).mpr ⟨i,hi,rfl⟩
  · intro w v j i hv hj hi
    obtain ⟨k,hk,hki⟩ := (hc w i).mp hi
    apply (hc v i).mpr
    exact ⟨k,hv ▸ List.mem_append_left _ hk,hki⟩
  · intro w S i hS hi
    obtain ⟨j,hj,hji⟩ := (entails_iff S i).mp hi
    obtain ⟨k,hk,hkj⟩ := (hc w j).mp (hS j hj)
    exact (hc w i).mpr ⟨k,hk,hkj.trans hji⟩
  · intro w v i j ⟨he,ha⟩
    rw [hc w i,hc v j]
    change (atom i ∈ atomSet w ↔ atom j ∈ atomSet v)
    rw [he,ha]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
-- The full finite CM test includes every pair of word representations.
theorem crowded_cm_table : ∀ (w v : Word) (j i : Port),
    v.list=w.list++[j] → crowded w.list j → crowded w.list i → crowded v.list i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
-- The full finite count table checks every tested append.
theorem count_cm_table : ∀ (w v : Word) (j i : Port),
    v.list=w.list++[j] → countTwo w.list j → countTwo w.list i → countTwo v.list i := by
  decide +kernel

theorem star_ref_table : ∀ (w : Word) (i : Port),i ∈ w.list → star w.list i := by
  decide +kernel

theorem crowded_control (R : Word → Port → Prop)
    (h : ∀ w i,R w i ↔ crowded w.list i=true) : CM R := by
  intro w v j i hv hj hi
  exact (h v i).mpr (crowded_cm_table w v j i hv ((h w j).mp hj) ((h w i).mp hi))

theorem count_control (R : Word → Port → Prop)
    (h : ∀ w i,R w i ↔ countTwo w.list i=true) : CM R := by
  intro w v j i hv hj hi
  exact (h v i).mpr (count_cm_table w v j i hv ((h w j).mp hj) ((h w i).mp hi))

def one : Word := ⟨1,fun _ ↦ 0⟩
def zeroTwo : Word := ⟨2,![0,2]⟩
def twiceZero : Word := ⟨2,fun _ ↦ 0⟩
def twiceTwo : Word := ⟨2,fun _ ↦ 2⟩

theorem star_failure (R : Word → Port → Prop)
    (h : ∀ w i,R w i ↔ star w.list i=true) : ¬CM R := by
  intro hcm
  have hj : R one 2 := (h one 2).mpr (by decide +kernel)
  have hi : R one 3 := (h one 3).mpr (by decide +kernel)
  have hn : ¬R zeroTwo 3 := by rw [h]; decide +kernel
  exact hn (hcm one zeroTwo 2 3 (by decide +kernel) hj hi)

theorem count_failures (R : Word → Port → Prop)
    (h : ∀ w i,R w i ↔ countTwo w.list i=true) :
    ¬Ref R ∧ ¬Closed R ∧ ¬Invariant R := by
  have hp : R twiceZero 0 := (h twiceZero 0).mpr (by decide +kernel)
  have hu : ¬R twiceZero 2 := by rw [h]; decide +kernel
  refine ⟨?_,?_,?_⟩
  · intro hr
    have hn : ¬R one 0 := by rw [h]; decide +kernel
    exact hn (hr one 0 (by decide +kernel))
  · intro hc
    exact hu (hc twiceZero {0} 2 (by intro j hj; simpa only [mem_singleton_iff.mp hj] using hp)
      ((entails_iff {0} 2).mpr ⟨0,by simp,by decide +kernel⟩))
  · intro hd
    have he : equivalent twiceZero twiceTwo 0 0 := by
      constructor
      · ext a
        simp [atomSet,twiceZero,twiceTwo,Word.list,atom,List.ofFn_succ]
      · rfl
    have hn : ¬R twiceTwo 0 := by rw [h]; decide +kernel
    exact hn ((hd twiceZero twiceTwo 0 0 he).mp hp)

end
end MindFormal.A695LogicPaper.Natural.Semantics
