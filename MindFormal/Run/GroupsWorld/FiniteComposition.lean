import MindFormal.Run.GroupsWorld.ConditionalJoint
import Mathlib.Probability.Kernel.Composition.MeasureComp
set_option linter.style.header false

/-! Finite compositions of actual cumulative-history kernels have the
actual final-history law. A cumulative history retains its preceding
coordinates, so its law contains all declared edge reads. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory

variable {Ω X Q : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem recordKernel_marginal {enter : Ω → X} {code : Ω → Q} {decode : Q → X}
    (he : Measurable enter) (hc : Measurable code) (hd : Measurable decode) :
    recordKernel μ enter code decode ∘ₘ μ.map enter = μ.map (decode ∘ code) := by
  have : IsMarkovKernel (recordKernel μ enter code decode) :=
    recordKernel_probability μ enter code hd
  rw [← Measure.snd_compProd, recordKernel_jointlaw he hc hd, Measure.snd_map_prodMk]
  exacts [rfl, he, hd.comp hc]

variable {R : Type*} [MeasurableSpace R]

def updatedKernel (K : Kernel X R) (update : X × R → X) : Kernel X X :=
  (Kernel.id ×ₖ K).map update

theorem updatedKernel_probability (K : Kernel X R) [IsMarkovKernel K]
    {update : X × R → X} (hu : Measurable update) :
    IsMarkovKernel (updatedKernel K update) :=
  Kernel.IsMarkovKernel.map _ hu

theorem updatedKernel_actual {enter : Ω → X} {code : Ω → Q} {decode : Q → R}
    (he : Measurable enter) (hc : Measurable code) (hd : Measurable decode)
    {update : X × R → X} (hu : Measurable update) :
    updatedKernel (recordKernel μ enter code decode) update ∘ₘ μ.map enter =
      μ.map (fun ω ↦ update (enter ω, decode (code ω))) := by
  have : IsMarkovKernel (recordKernel μ enter code decode) :=
    recordKernel_probability μ enter code hd
  have hm : Measurable (fun ω ↦ (enter ω, decode (code ω))) :=
    he.prodMk (hd.comp hc)
  rw [updatedKernel, ← Measure.map_comp _ _ hu, ← Measure.compProd_eq_comp_prod,
    recordKernel_jointlaw he hc hd, Measure.map_map hu hm]
  rfl

def iteratedHistoryLaw (initial : Measure X) (transition : ℕ → Kernel X X) : ℕ → Measure X
  | 0 => initial
  | k + 1 => transition k ∘ₘ iteratedHistoryLaw initial transition k

/-- Each transition is constructed by conditioning the actual next
history. Identifying the update with that actual history is pointwise;
no fresh-world or physical-state Markov premise is introduced. -/
theorem iteratedHistoryLaw_actual (history : ℕ → Ω → X) (code : ℕ → Ω → Q)
    (decode : ℕ → Q → X) (hh : ∀ k, Measurable (history k))
    (hc : ∀ k, Measurable (code k)) (hd : ∀ k, Measurable (decode k))
    (hu : ∀ k, decode k ∘ code k = history (k + 1)) (m : ℕ) :
    iteratedHistoryLaw (μ.map (history 0))
      (fun k ↦ recordKernel μ (history k) (code k) (decode k)) m =
      μ.map (history m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedHistoryLaw, ih, recordKernel_marginal (hh m) (hc m) (hd m), hu m]

/-- A measurable update may retain arbitrary entering information as a
coordinate. Only the edge output is decoded from the standard Borel code;
the entering history need not itself have such a code. -/
theorem iteratedUpdatedHistory_actual (history : ℕ → Ω → X) (code : ℕ → Ω → Q)
    (decode : ℕ → Q → R) (update : ℕ → X × R → X)
    (hh : ∀ k, Measurable (history k)) (hc : ∀ k, Measurable (code k))
    (hd : ∀ k, Measurable (decode k)) (hu : ∀ k, Measurable (update k))
    (hnext : ∀ k ω, update k (history k ω, decode k (code k ω)) = history (k + 1) ω)
    (m : ℕ) :
    iteratedHistoryLaw (μ.map (history 0)) (fun k ↦
      updatedKernel (recordKernel μ (history k) (code k) (decode k)) (update k)) m =
      μ.map (history m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedHistoryLaw, ih, updatedKernel_actual (hh m) (hc m) (hd m) (hu m)]
    congr 1
    exact funext (hnext m)

/-- Changes of conditional version on an entering null set do not
change the actual iterated law. Another initial preparation needs its
own entering marginals, rather than a value chosen on a null history. -/
theorem iteratedHistoryLaw_version (initial : Measure X) (K L : ℕ → Kernel X X)
    (he : ∀ k, K k =ᵐ[iteratedHistoryLaw initial K k] L k) (m : ℕ) :
    iteratedHistoryLaw initial K m = iteratedHistoryLaw initial L m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change K m ∘ₘ iteratedHistoryLaw initial K m = L m ∘ₘ iteratedHistoryLaw initial L m
    exact (Measure.comp_congr (he m)).trans (congrArg (fun ν ↦ L m ∘ₘ ν) ih)

end
end MindFormal.GroupsWorld
