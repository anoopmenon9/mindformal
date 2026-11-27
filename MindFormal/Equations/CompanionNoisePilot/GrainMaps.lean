import MindFormal.Equations.CompanionNoisePilot.Completion
import Mathlib.Analysis.Normed.Group.Constructions
set_option linter.style.header false

/-! The two-to-one active grain map. The domain is the actual synchronized
family, including the opposite value limbs; learned coordinates remain signed. -/

namespace MindFormal.CompanionNoisePilot
noncomputable section
open scoped BigOperators

abbrev FineGrain := MindState (Fin 2) 2 Unit Unit
abbrev CoarseGrain := MindState (Fin 1) 2 Unit Unit

def grainSource : CoordinateIndex (Fin 2) 2 Unit Unit →
    CoordinateIndex (Fin 1) 2 Unit Unit
  | .inl _ => .inl (0,0)
  | .inr (.inl _) => .inr (.inl 0)
  | .inr (.inr (.inr _)) => .inr (.inr (.inr (0,())))
  | .inr (.inr (.inl (i,_,_))) => .inr (.inr (.inl (0,i,())))

def grainFactor : CoordinateIndex (Fin 2) 2 Unit Unit → ℝ
  | .inl _ => 1 / 2
  | .inr (.inl _) => 1 / 2
  | .inr (.inr (.inr _)) => 1 / 2
  | .inr (.inr (.inl (i,h,_))) => if i = h then 1 else -1

def grainLift : CoarseGrain →L[ℝ] FineGrain :=
  ContinuousLinearMap.pi fun c ↦ grainFactor c • ContinuousLinearMap.proj (grainSource c)

@[simp] theorem grainLift_apply (s : CoarseGrain) (c) :
    grainLift s c = grainFactor c * s (grainSource c) := rfl

def grainFold (s : FineGrain) : CoarseGrain := fun c ↦ match c with
  | .inl _ => 2 * mindRelation s 0 0
  | .inr (.inl _) => 2 * mindActivity s 0
  | .inr (.inr (.inr _)) => 2 * mindTrace s 0 ()
  | .inr (.inr (.inl (_,h,_))) => mindValue s h h ()

def GrainFamily (s : FineGrain) : Prop :=
  (∀ i, mindActivity s i = mindActivity s 0) ∧
  (∀ i, mindTrace s i () = mindTrace s 0 ()) ∧
  (∀ i j, mindRelation s i j = mindRelation s 0 0) ∧
  ∀ i, mindValue s i 1 () = -mindValue s i 0 ()

@[simp] theorem grainFold_lift (s : CoarseGrain) : grainFold (grainLift s) = s := by
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,h,a⟩ | ⟨i,l⟩))
  all_goals fin_cases i
  · fin_cases j; simp [grainFold, grainFactor, grainSource, mindRelation]
  · simp [grainFold, grainFactor, grainSource, mindActivity]
  · cases a; fin_cases h <;> simp [grainFold, grainFactor, grainSource, mindValue]
  · cases l; simp [grainFold, grainFactor, grainSource, mindTrace]

theorem grainLift_family (s : CoarseGrain) : GrainFamily (grainLift s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; rfl
  · intro i; rfl
  · intro i j; rfl
  · intro i
    fin_cases i <;> simp [mindValue, grainFactor, grainSource]

theorem grainLift_fold {s : FineGrain} (hs : GrainFamily s) :
    grainLift (grainFold s) = s := by
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,h,a⟩ | ⟨i,l⟩))
  · simpa [grainFold, grainFactor, grainSource, mindRelation] using (hs.2.2.1 i j).symm
  · simpa [grainFold, grainFactor, grainSource, mindActivity] using (hs.1 i).symm
  · cases a
    have hv := hs.2.2.2 i
    simp only [mindValue] at hv
    fin_cases i <;> fin_cases h
    · simp [grainFold, grainFactor, grainSource, mindValue]
    · simpa [grainFold, grainFactor, grainSource, mindValue] using hv.symm
    · simpa [grainFold, grainFactor, grainSource, mindValue] using congrArg Neg.neg hv
    · simp [grainFold, grainFactor, grainSource, mindValue]
  · cases l
    simpa [grainFold, grainFactor, grainSource, mindTrace] using (hs.2.1 i).symm

theorem grainLift_physical {s : CoarseGrain} (hs : PhysicalMindState s) :
    PhysicalMindState (grainLift s) := by
  constructor
  · intro i; exact mul_nonneg (by norm_num [grainFactor]) (hs.1 0)
  · intro i l; exact mul_nonneg (by norm_num [grainFactor]) (hs.2 0 ())

/-- Equal-rate, constant-gain data of the printed active construction. -/
def fineGrainData : MindDriftData (Fin 2) 2 Unit Unit where
  activity := pilotActivity (1 / 8) (by norm_num) (by norm_num)
  transform := pilotTransform
  β := 1 / 2
  η _ := 1
  τ _ := 1
  rate _ := 1
  drive u q _ := u + q
  residue r := r () / 4
  presence r := r ()
  presenceDerivative _ _ := 1
  reward u h := if h = 0 then 2 * min (u 0) (u 1) else 0
  response δ h := if h = 0 then (δ 0 - δ 1) / 2 else (δ 1 - δ 0) / 2
  gain _ := 1

def coarseGrainData : MindDriftData (Fin 1) 2 Unit Unit where
  activity := pilotActivity (1 / 4) (by norm_num) (by norm_num)
  transform := pilotTransform
  β := 1 / 2
  η _ := 1
  τ _ := 1
  rate _ := 1
  drive u q _ := u + 2 * q
  residue r := r () / 4
  presence r := r ()
  presenceDerivative _ _ := 1
  reward u h := if h = 0 then u 0 else 0
  response δ h := if h = 0 then (δ 0 - δ 1) / 4 else (δ 1 - δ 0) / 4
  gain _ := 1 / 2

end
end MindFormal.CompanionNoisePilot
