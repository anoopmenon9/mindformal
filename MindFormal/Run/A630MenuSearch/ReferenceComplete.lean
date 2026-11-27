import MindFormal.Run.A630MenuSearch.ReferenceRate
import MindFormal.Run.A630MenuSearch.NativeCoefficients
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory Set GroupsWorld
open scoped BigOperators
attribute [local instance] Classical.decEq
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- All SB1 reference branches, with the full source coefficients. The
pointwise branch permits merely differentiable AC compositions; the smooth
branch expands every value component and D4 trace rate. Events retain their
literal drive jumps and every affected normalization-pool term. -/
structure ReferenceInputRate : Prop where
  pointwise : ∀ (d : MindDriftData (Fin N) n T Λ)
    (u q : ℝ → Fin N → ℝ) (s : ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {t de dR : ℝ}
    (_hs : HasDerivAt s (assembledDrift d (u t) (q t) (s t)) t)
    (_he : HasDerivAt (fun z ↦ d.drive (u z i) (q z i) (mindValue (s z) i)) de t)
    (_hr : HasDerivAt (fun z ↦ d.residue (mindTrace (s z) i)) dR t),
    HasDerivAt (fun z ↦ rawRead d (u z) (q z) (s z) i)
      (de+dR+∑ j, (mindActivity (s t) j *
        assembledDrift d (u t) (q t) (s t) (.inl (i,j)) +
        d.activity.ν * mindRelation (s t) i j *
          (normalizedTarget d.activity.σ d.activity.g
            (assembledInputs d (u t) (q t) (s t)) j-mindActivity (s t) j))) t
  absolute : ∀ (d : MindDriftData (Fin N) n T Λ)
    (u q : ℝ → Fin N → ℝ) (s : ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {a b : ℝ}
    (_he : AbsolutelyContinuousOnInterval
      (fun t ↦ d.drive (u t i) (q t i) (mindValue (s t) i)) a b)
    (_hr : AbsolutelyContinuousOnInterval (fun t ↦ d.residue (mindTrace (s t) i)) a b)
    (_hW : ∀ j, AbsolutelyContinuousOnInterval (fun t ↦ mindRelation (s t) i j) a b)
    (_hx : ∀ j, AbsolutelyContinuousOnInterval (fun t ↦ mindActivity (s t) j) a b),
    AbsolutelyContinuousOnInterval (fun t ↦ rawRead d (u t) (q t) (s t) i) a b
  integrated : ∀ (d : MindDriftData (Fin N) n T Λ)
    (u q : ℝ → Fin N → ℝ) (s : ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {a b : ℝ}
    (_he : AbsolutelyContinuousOnInterval
      (fun t ↦ d.drive (u t i) (q t i) (mindValue (s t) i)) a b)
    (_hr : AbsolutelyContinuousOnInterval (fun t ↦ d.residue (mindTrace (s t) i)) a b)
    (_hW : ∀ j, AbsolutelyContinuousOnInterval (fun t ↦ mindRelation (s t) i j) a b)
    (_hx : ∀ j, AbsolutelyContinuousOnInterval (fun t ↦ mindActivity (s t) j) a b)
    (_hs : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt s (assembledDrift d (u t) (q t) (s t)) t),
    rawRead d (u b) (q b) (s b) i-rawRead d (u a) (q a) (s a) i =
      ∫ t in a..b,
        deriv (fun z ↦ d.drive (u z i) (q z i) (mindValue (s z) i)) t+
        deriv (fun z ↦ d.residue (mindTrace (s z) i)) t+
        ∑ j, (mindActivity (s t) j*assembledDrift d (u t) (q t) (s t) (.inl (i,j))+
          d.activity.ν*mindRelation (s t) i j*
            (normalizedTarget d.activity.σ d.activity.g (assembledInputs d (u t) (q t) (s t)) j-
              mindActivity (s t) j))
  drive : ∀ (d : MindDriftData (Fin N) n T Λ)
    (u : ℝ → Fin N → ℝ) (q : Fin N → ℝ) (s : ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {t du : ℝ}
    (_hs : HasDerivAt s (assembledDrift d (u t) q (s t)) t)
    (_hu : HasDerivAt (fun z ↦ u z i) du t)
    (_hD : DifferentiableAt ℝ (driveBranch d (q i))
      (driveProjection i (liftState (u t i) (s t)))),
    HasDerivAt (fun z ↦ d.drive (u z i) (q i) (mindValue (s z) i))
      (stateFirst (driveBranch d (q i)) (driveProjection i (liftState (u t i) (s t))) none*du+
        ∑ b, ∑ τ, stateFirst (driveBranch d (q i))
          (driveProjection i (liftState (u t i) (s t))) (some (b,τ))*
          (d.presence (mindTrace (s t) i)*d.η b*
            d.response (assembledResidual d (u t) (s t) τ) b)) t
  trace : ∀ (d : MindDriftData (Fin N) n T Λ)
    (u q : ℝ → Fin N → ℝ) (s : ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) (F : (Λ → ℝ) → ℝ) {t : ℝ}
    (_hs : HasDerivAt s (assembledDrift d (u t) (q t) (s t)) t)
    (_hF : DifferentiableAt ℝ F (mindTrace (s t) i)),
    HasDerivAt (fun z ↦ F (mindTrace (s z) i))
      (∑ l, stateFirst F (mindTrace (s t) i) l*d.rate l*
        (mindActivity (s t) i-mindTrace (s t) i l)) t
  coefficient : ∀ (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (du dR : ℝ)
    (_hD : ContDiff ℝ 2 (driveBranch d (q i))),
    fderiv ℝ (smoothInput d (q i) i) (liftState (u i) s)
      (referenceVelocity d u q s du)+dR = completeRate d u q s i du dR
  jump : ∀ (d : MindDriftData (Fin N) n T Λ)
    (u u' q q' : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N),
    rawRead d u' q' s i-rawRead d u q s i =
      d.drive (u' i) (q' i) (mindValue s i)-d.drive (u i) (q i) (mindValue s i)
  pool : ∀ (d : MindDriftData (Fin N) n T Λ)
    (u u' q q' : Fin N → ℝ) (s : MindState (Fin N) n T Λ),
    pool d.activity.σ (assembledInputs d u' q' s)-
      pool d.activity.σ (assembledInputs d u q s) =
      ∑ i, (d.transform.ψ (rawRead d u' q' s i)-d.transform.ψ (rawRead d u q s i))
  events : ∀ (d : MindDriftData (Fin N) n T Λ)
    (s : ℕ → MindState (Fin N) n T Λ) (u q : ℕ → Fin N → ℝ) (m : ℕ) (i : Fin N),
    rawRead d (u m) (q m) (s m) i-rawRead d (u 0) (q 0) (s 0) i =
      ∑ j ∈ Finset.range m,
        ((rawRead d (u j) (q j) (s (j+1)) i-rawRead d (u j) (q j) (s j) i)+
          (d.drive (u (j+1) i) (q (j+1) i) (mindValue (s (j+1)) i)-
            d.drive (u j i) (q j i) (mindValue (s (j+1)) i)))
  relation : ∀ (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N),
    assembledDrift d u q s (.inl (i, j)) =
      acquisition d u q s i j - damping d u s i j * mindRelation s i j

theorem reference_input_complete : ReferenceInputRate (N := N) (n := n) (T := T) (Λ := Λ) where
  pointwise := reference_input_rate
  absolute := reference_absolute
  integrated := reference_integrated_rate
  drive := drive_reference_rate
  trace := trace_reference_rate
  coefficient := smooth_reference_coefficient
  jump := raw_event_jump
  pool := pool_event_jump
  events := input_event_accounting
  relation := acquisition_identity

end
end MindFormal.A630MenuSearch
