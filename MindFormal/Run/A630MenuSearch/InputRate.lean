import MindFormal.Run.A630MenuSearch.Writers
import MindFormal.Tools.A630MenuSearch.Differentials
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set GroupsWorld
open scoped BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype Λ]

def rawRead (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) : ℝ :=
  d.drive (u i) (q i) (mindValue s i) + d.residue (mindTrace s i) +
    ∑ j, mindRelation s i j * mindActivity s j

/-- SB1 at every differentiation point, including the merely absolutely
continuous composition branch. Only the native coordinate ODE and the two
composition derivatives are hypotheses; neither writer is frozen. -/
theorem reference_input_rate (d : MindDriftData (Fin N) n T Λ)
    (u q : ℝ → Fin N → ℝ) (s : ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {t de dR : ℝ}
    (hs : HasDerivAt s (assembledDrift d (u t) (q t) (s t)) t)
    (he : HasDerivAt (fun z ↦ d.drive (u z i) (q z i) (mindValue (s z) i)) de t)
    (hr : HasDerivAt (fun z ↦ d.residue (mindTrace (s z) i)) dR t) :
    HasDerivAt (fun z ↦ rawRead d (u z) (q z) (s z) i)
      (de+dR+∑ j, (mindActivity (s t) j *
        assembledDrift d (u t) (q t) (s t) (.inl (i,j)) +
        d.activity.ν * mindRelation (s t) i j *
          (normalizedTarget d.activity.σ d.activity.g
            (assembledInputs d (u t) (q t) (s t)) j-mindActivity (s t) j))) t := by
  have hW (j : Fin N) := (hasDerivAt_pi.mp hs) (.inl (i,j))
  have hx (j : Fin N) := (hasDerivAt_pi.mp hs) (.inr (.inl j))
  have hp := (he.add hr).add (HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ ↦ (hW j).mul (hx j)))
  convert hp using 1
  · rfl
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    change _ = assembledDrift d (u t) (q t) (s t) (.inl (i,j)) *
      mindActivity (s t) j+mindRelation (s t) i j*
        (d.activity.ν*(normalizedTarget d.activity.σ d.activity.g
          (assembledInputs d (u t) (q t) (s t)) j-mindActivity (s t) j))
    ring

omit [Fintype Λ] in
theorem raw_event_jump (d : MindDriftData (Fin N) n T Λ)
    (u u' q q' : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    rawRead d u' q' s i-rawRead d u q s i =
      d.drive (u' i) (q' i) (mindValue s i)-d.drive (u i) (q i) (mindValue s i) := by
  unfold rawRead
  ring

omit [Fintype Λ] in
theorem pool_event_jump (d : MindDriftData (Fin N) n T Λ)
    (u u' q q' : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    pool d.activity.σ (assembledInputs d u' q' s)-
      pool d.activity.σ (assembledInputs d u q s) =
      ∑ i, (d.transform.ψ (rawRead d u' q' s i)-d.transform.ψ (rawRead d u q s i)) := by
  simp only [pool, assembledInputs, rawRead, rawInput, Finset.sum_sub_distrib]
  ring

end
end MindFormal.A630MenuSearch
