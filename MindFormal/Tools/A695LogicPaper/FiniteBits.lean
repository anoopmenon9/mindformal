import MindFormal.Tools.A695LogicPaper.SelectedBits
import Mathlib.Logic.Equiv.Prod

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {Ω : Type*}

def finiteWord (bits : ℕ → Ω → Bool) (count : ℕ) (ω : Ω) : Fin count → Bool :=
  fun i ↦ bits i.val ω

def extendWord {count : ℕ} (word : Fin count → Bool) (k : ℕ) : Bool :=
  if h : k<count then word ⟨k,h⟩ else false

theorem bitWordEvent_iff (bits : ℕ → Ω → Bool) (word : ℕ → Bool) (count : ℕ) (ω : Ω) :
    ω∈bitWordEvent bits word count ↔ ∀ k,k<count → bits k ω=word k := by
  induction count with
  | zero => simp [bitWordEvent]
  | succ n ih =>
    simp only [bitWordEvent,mem_inter_iff,ih,mem_ofPred_eq]
    constructor
    · rintro ⟨h,hlast⟩ k hk
      by_cases he : k=n
      · simpa [he] using hlast
      · exact h k (by omega)
    · intro h
      exact ⟨fun k hk ↦ h k (by omega),h n (by omega)⟩

theorem finiteWord_atom (bits : ℕ → Ω → Bool) (count : ℕ) (word : Fin count → Bool) :
    {ω | finiteWord bits count ω=word}=bitWordEvent bits (extendWord word) count := by
  ext ω
  rw [bitWordEvent_iff]
  constructor
  · intro h k hk
    simpa [finiteWord,extendWord,hk] using congrFun h ⟨k,hk⟩
  · intro h
    funext i
    simpa [finiteWord,extendWord,i.isLt] using h i.val i.isLt

variable [MeasurableSpace Ω]

theorem finiteWord_measurable (bits : ℕ → Ω → Bool) (count : ℕ)
    (hm : ∀ k,Measurable (bits k)) : Measurable (finiteWord bits count) :=
  Measurable.of_eval (fun i ↦ hm i.val)

/-- Exact finite disjoint-atom calculation. The probabilities of complete
input words, rather than separate bit marginals, are consumed here. -/
theorem uniform_fiber_probability {W : Type*} [Fintype W] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : Ω → W) (hX : ∀ w,MeasurableSet {ω | X ω=w})
    (B : Set Ω) (hB : MeasurableSet B) (c : ℝ)
    (hatom : ∀ w,μ.real (B ∩ {ω | X ω=w})=c*μ.real B) (p : W → Prop) :
    μ.real (B ∩ {ω | p (X ω)})=(∑ w : W,if p w then 1 else 0)*c*μ.real B := by
  classical
  let f : W → Set Ω := fun w ↦ if p w then B ∩ {ω | X ω=w} else ∅
  have hu : B ∩ {ω | p (X ω)}=⋃ w,f w := by
    ext ω
    simp only [mem_inter_iff,mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨hω,hp⟩
      exact ⟨X ω,by simp [f,hp,hω]⟩
    · rintro ⟨w,hw⟩
      by_cases hp : p w
      · simp only [f,hp,ite_true,mem_inter_iff,mem_ofPred_eq] at hw
        exact ⟨hw.1,hw.2 ▸ hp⟩
      · simp [f,hp] at hw
  have hd : Pairwise (fun a b ↦ Disjoint (f a) (f b)) := by
    intro a b hab
    by_cases ha : p a <;> by_cases hb : p b
    · apply Set.disjoint_left.mpr
      intro ω hωa hωb
      simp only [f,ha,hb,ite_true,mem_inter_iff,mem_ofPred_eq] at hωa hωb
      exact hab (hωa.2.symm.trans hωb.2)
    all_goals simp [f,ha,hb]
  have hm : ∀ w,MeasurableSet (f w) := fun w ↦ by
    by_cases hp : p w
    · simpa [f,hp] using hB.inter (hX w)
    · simp [f,hp]
  rw [hu,measureReal_iUnion_fintype hd hm]
  have hf : ∀ w,μ.real (f w)=(if p w then 1 else 0)*c*μ.real B := by
    intro w
    by_cases hp : p w
    · simp [f,hp,hatom w]
    · simp [f,hp]
  simp only [hf,← Finset.sum_mul]

end
end MindFormal.A695LogicPaper.PrivatePaper

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section

/-- Consecutive groups of the actual little-endian input digits. This
bijection is used for counting only, not to supply the program an integer. -/
def blocksEquiv (digits attempts : ℕ) :
    (Fin (attempts*digits) → Bool) ≃ (Fin attempts → Fin (2^digits)) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry (Fin attempts) (Fin digits) Bool)).trans
      (Equiv.piCongrRight (fun _ : Fin attempts ↦ binaryEquiv digits))

theorem blocksEquiv_value (digits attempts : ℕ) (word : Fin (attempts*digits) → Bool)
    (i : Fin attempts) :
    (blocksEquiv digits attempts word i).val=
      BooleanArithmetic.wordValue (fun j : Fin digits ↦ word (finProdFinEquiv (i,j))) := by
  exact binaryEquiv_value digits _

end
end MindFormal.A695LogicPaper.SecurityProgram
