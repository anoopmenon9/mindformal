import MindFormal.Run.CompanionTransactions.EquivariantFlow
import MindFormal.Equations.CompanionTransactions.InputBlindSymmetry
import MindFormal.Equations.CompanionTransactions.ValueNegation
import MindFormal.Run.PhysicalPermutation
import MindFormal.Run.A595Carried.Trace
import MindFormal.Run.OwnNoiseToolkit.PhysicalState

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set ContentPermutation
open scoped NNReal
variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def permutationMap (e : Equiv.Perm (Fin N)) :
    MindState (Fin N) n T Λ →L[ℝ] MindState (Fin N) n T Λ :=
  ContinuousLinearMap.pi fun c ↦ ContinuousLinearMap.proj (coord e c)

omit [Fintype T] [Fintype Λ] in
theorem permutationMap_apply (e : Equiv.Perm (Fin N)) (s : MindState (Fin N) n T Λ) :
    permutationMap e s = state e s := rfl

omit [Fintype T] [Fintype Λ] in
theorem permutationMap_physical (e : Equiv.Perm (Fin N))
    (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) :
    PhysicalMindState (permutationMap e s) :=
  ⟨fun i ↦ hs.1 (e i), fun i ↦ hs.2 (e i)⟩

omit [Fintype T] [Fintype Λ] in
theorem permutationMap_reflection (e : Equiv.Perm (Fin N))
    (p : C(HorizonTime H, MindState (Fin N) n T Λ)) :
    productReflection mindFloor (linearPath (permutationMap e) p) =
      linearPath (permutationMap e) (productReflection mindFloor p) := by
  ext t c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩)) <;> rfl

/-- Full native content symmetry with arbitrary actual primary inputs,
provided the drive is input-blind. Only primitive start/driver symmetry
and the actual pulse symmetry are premises, never solved state equality. -/
theorem input_blind_global_symmetry (R : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (e : Equiv.Perm (Fin N))
    (blind : ∀ u u' q v, R.data.drive u q v = R.data.drive u' q v)
    (hs : state e R.start.val = R.start.val)
    (hw : ∀ t ≤ H, state e (R.driver t) = R.driver t)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.pulse t (e i) = R.pulse t i) :
    ∀ t ∈ Icc (0 : ℝ) H, state e (R.state t) = R.state t := by
  exact linear_global_symmetry R H (permutationMap e) (permutationMap_physical e)
    (permutationMap_reflection e) hs hw (fun t ht s ↦
      input_blind_drift e R.data blind (R.input t) (R.pulse t) (hq t ht) s)

def signedPermutationMap (e : Equiv.Perm (Fin N)) :
    MindState (Fin N) n T Λ →L[ℝ] MindState (Fin N) n T Λ :=
  ContinuousLinearMap.pi fun c ↦ match c with
    | .inr (.inr (.inl _)) => -(ContinuousLinearMap.proj (coord e c))
    | _ => ContinuousLinearMap.proj (coord e c)

omit [Fintype T] [Fintype Λ] in
theorem signedPermutationMap_apply (e : Equiv.Perm (Fin N))
    (s : MindState (Fin N) n T Λ) :
    signedPermutationMap e s = negateValues (state e s) := by
  funext c
  rcases c with c | (c | (c | c)) <;> rfl

omit [Fintype T] [Fintype Λ] in
theorem signedPermutationMap_physical (e : Equiv.Perm (Fin N))
    (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) :
    PhysicalMindState (signedPermutationMap e s) :=
  ⟨fun i ↦ hs.1 (e i), fun i ↦ hs.2 (e i)⟩

omit [Fintype T] [Fintype Λ] in
theorem signedPermutationMap_reflection (e : Equiv.Perm (Fin N))
    (p : C(HorizonTime H, MindState (Fin N) n T Λ)) :
    productReflection mindFloor (linearPath (signedPermutationMap e) p) =
      linearPath (signedPermutationMap e) (productReflection mindFloor p) := by
  ext t c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩)) <;> rfl

/-- With zero primary return, an even value dependence of input-blind
drive and an odd response, content exchange combined with value negation
is a symmetry of the complete reflected native equations. -/
theorem signed_global_symmetry (R : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (e : Equiv.Perm (Fin N))
    (blind : ∀ u u' q v, R.data.drive u q v = R.data.drive u' q v)
    (evenDrive : ∀ u q v, R.data.drive u q (-v) = R.data.drive u q v)
    (oddResponse : ∀ z, R.data.response (-z) = -R.data.response z)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, R.data.reward (R.input t) = 0)
    (hs : signedPermutationMap e R.start.val = R.start.val)
    (hw : ∀ t ≤ H, signedPermutationMap e (R.driver t) = R.driver t)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.pulse t (e i) = R.pulse t i) :
    ∀ t ∈ Icc (0 : ℝ) H, signedPermutationMap e (R.state t) = R.state t := by
  apply linear_global_symmetry R H (signedPermutationMap e) (signedPermutationMap_physical e)
    (signedPermutationMap_reflection e) hs hw
  intro t ht s
  rw [signedPermutationMap_apply, negateValues_drift R.data evenDrive oddResponse _ _
    (hu t ht), input_blind_drift e R.data blind _ _ (hq t ht), signedPermutationMap_apply]

/-- The true D4 trace retains its exponentially decaying initial part,
since reflected activity is nonnegative. No quiet activity is assumed. -/
theorem native_trace_decay_lower (R : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    (hrate : 0 ≤ R.data.rate l) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-R.data.rate l*t) * mindTrace (R.state 0) i l ≤ mindTrace (R.state t) i l := by
  rw [A595Carried.actual_trace_convolution R i l ht]
  apply le_add_of_nonneg_right
  apply mul_nonneg hrate
  apply intervalIntegral.integral_nonneg ht
  intro s _
  exact mul_nonneg (Real.exp_pos _).le (OwnNoiseToolkit.state_activity_nonneg R s i)

end
end MindFormal.CompanionTransactions
