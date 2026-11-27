import MindFormal.Run.LearningReference
import MindFormal.Chapters.Ch12.CalibrationScale.Residual
set_option linter.style.header false

namespace MindFormal.LikelihoodCalculus
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Λ]

def bankLinear (dv : Fin n → T → ℝ) : (Fin n → T → ℝ) →L[ℝ] ℝ :=
  ∑ b, ∑ a, dv b a •
    ((ContinuousLinearMap.proj a : (T → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj b : (Fin n → T → ℝ) →L[ℝ] (T → ℝ)))

def driveLinear (du : ℝ) (dv : Fin n → T → ℝ) :
    (ℝ × (Fin n → T → ℝ)) →L[ℝ] ℝ :=
  du • ContinuousLinearMap.fst ℝ ℝ (Fin n → T → ℝ) +
    (bankLinear dv).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → T → ℝ))

def traceLinear (dr : Λ → ℝ) : (Λ → ℝ) →L[ℝ] ℝ :=
  ∑ l, dr l • ContinuousLinearMap.proj l

def referenceRaw (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) : ℝ :=
  rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
    (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i

/-- Full I--III/D4 velocity, expanded after the multivariable chain rule. -/
def rawVelocity (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (u' du : C → ℝ)
    (dv : C → Fin n → T → ℝ) (dr : C → Λ → ℝ) (i : C) : ℝ :=
  du i * u' i +
    ∑ b, ∑ a, dv i b a * (d.presence (mindTrace s i) * d.η b *
      d.response (assembledResidual d u s a) b) +
    ∑ l, dr i l * (d.rate l * (mindActivity s i - mindTrace s i l)) +
    ∑ j, (assembledDrift d u q s (.inl (i, j)) * mindActivity s j +
      mindRelation s i j * (d.activity.ν *
        (normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) j -
          mindActivity s j)))

theorem reference_raw_derivative (d : MindDriftData C n T Λ)
    (u : ℝ → C → ℝ) (q : C → ℝ) (s : ℝ → MindState C n T Λ)
    (t : ℝ) (u' du : C → ℝ) (dv : C → Fin n → T → ℝ) (dr : C → Λ → ℝ)
    (hu : ∀ i, HasDerivAt (fun y ↦ u y i) (u' i) t)
    (hflow : ∀ k, HasDerivAt (fun y ↦ s y k) (assembledDrift d (u t) q (s t) k) t)
    (hD : ∀ i, HasFDerivAt (fun z : ℝ × (Fin n → T → ℝ) ↦
      d.drive z.1 (q i) z.2) (driveLinear (du i) (dv i)) (u t i, mindValue (s t) i))
    (hR : ∀ i, HasFDerivAt d.residue (traceLinear (dr i)) (mindTrace (s t) i)) (i : C) :
    HasDerivAt (fun y ↦ referenceRaw d (u y) q (s y) i)
      (rawVelocity d (u t) q (s t) u' du dv dr i) t := by
  have hv : HasDerivAt (fun y ↦ mindValue (s y) i)
      (fun b a ↦ assembledDrift d (u t) q (s t) (.inr (.inr (.inl (i, b, a))))) t := by
    exact hasDerivAt_pi.mpr fun b ↦ hasDerivAt_pi.mpr fun a ↦ hflow _
  have hr : HasDerivAt (fun y ↦ mindTrace (s y) i)
      (fun l ↦ assembledDrift d (u t) q (s t) (.inr (.inr (.inr (i, l))))) t :=
    hasDerivAt_pi.mpr fun l ↦ hflow _
  have hd := (hD i).comp_hasDerivAt t ((hu i).prodMk hv)
  have hres := (hR i).comp_hasDerivAt t hr
  have hrec := HasDerivAt.sum (u := Finset.univ) (fun j _ ↦
    (hflow (.inl (i, j))).mul (hflow (.inr (.inl j))))
  convert (hd.add hres).add hrec using 1
  · funext y
    simp [referenceRaw, rawInput, mindRelation, mindActivity]
  · simp [driveLinear, bankLinear, traceLinear, rawVelocity, assembledDrift,
      mindActivity, mindRelation]

omit [Fintype T] [Fintype Λ] in
/-- Continuous physical states at a native event give exactly this finite jump. -/
theorem event_recompute (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
    (uBefore uAfter qBefore qAfter : C → ℝ) :
    (∀ i, referenceRaw d uAfter qAfter s i - referenceRaw d uBefore qBefore s i =
      d.drive (uAfter i) (qAfter i) (mindValue s i) -
        d.drive (uBefore i) (qBefore i) (mindValue s i)) ∧
    (∀ i, assembledInputs d uAfter qAfter s i = d.transform.ψ
      (referenceRaw d uBefore qBefore s i + d.drive (uAfter i) (qAfter i) (mindValue s i) -
        d.drive (uBefore i) (qBefore i) (mindValue s i))) ∧
    pool d.activity.σ (assembledInputs d uAfter qAfter s) -
      pool d.activity.σ (assembledInputs d uBefore qBefore s) =
      ∑ i, (d.transform.ψ (referenceRaw d uAfter qAfter s i) -
        d.transform.ψ (referenceRaw d uBefore qBefore s i)) := by
  have hj (i : C) : referenceRaw d uAfter qAfter s i - referenceRaw d uBefore qBefore s i =
      d.drive (uAfter i) (qAfter i) (mindValue s i) -
        d.drive (uBefore i) (qBefore i) (mindValue s i) := by
    unfold referenceRaw rawInput
    ring
  refine ⟨hj, fun i ↦ ?_, ?_⟩
  · change d.transform.ψ (referenceRaw d uAfter qAfter s i) = _
    congr 1
    linarith [hj i]
  · change d.activity.σ + (∑ i, d.transform.ψ (referenceRaw d uAfter qAfter s i)) -
        (d.activity.σ + ∑ i, d.transform.ψ (referenceRaw d uBefore qBefore s i)) = _
    rw [Finset.sum_sub_distrib]
    ring

end
end MindFormal.LikelihoodCalculus
