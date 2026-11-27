import MindFormal.Run.A630MenuSearch.SourceParts
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A630MenuSearch
noncomputable section
open GroupsWorld
open scoped BigOperators
attribute [local instance] Classical.decEq
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def liftState (u : ℝ) (s : MindState (Fin N) n T Λ) : AugCoord N n T Λ → ℝ
  | none => u
  | some c => s c

def referenceVelocity (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (du : ℝ) : AugCoord N n T Λ → ℝ :=
  liftState du (assembledDrift d u q s)

theorem drive_first_full (F : (DriveCoord n T → ℝ) → ℝ)
    (z v : DriveCoord n T → ℝ) :
    fderiv ℝ F z v = stateFirst F z none*v none+
      ∑ b, ∑ τ, stateFirst F z (some (b,τ))*v (some (b,τ)) := by
  rw [stateFirst_expansion]
  simp only [Fintype.sum_option, Fintype.sum_prod_type]

theorem drive_reference_rate (d : MindDriftData (Fin N) n T Λ)
    (u : ℝ → Fin N → ℝ) (q : Fin N → ℝ) (s : ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {t du : ℝ}
    (hs : HasDerivAt s (assembledDrift d (u t) q (s t)) t)
    (hu : HasDerivAt (fun z ↦ u z i) du t)
    (hD : DifferentiableAt ℝ (driveBranch d (q i))
      (driveProjection i (liftState (u t i) (s t)))) :
    HasDerivAt (fun z ↦ d.drive (u z i) (q i) (mindValue (s z) i))
      (stateFirst (driveBranch d (q i)) (driveProjection i (liftState (u t i) (s t))) none*du+
        ∑ b, ∑ τ, stateFirst (driveBranch d (q i))
          (driveProjection i (liftState (u t i) (s t))) (some (b,τ))*
          (d.presence (mindTrace (s t) i)*d.η b*
            d.response (assembledResidual d (u t) (s t) τ) b)) t := by
  have hz : HasDerivAt (fun z ↦ driveProjection i (liftState (u z i) (s z)))
      (driveProjection i (referenceVelocity d (u t) q (s t) du)) t := by
    apply hasDerivAt_pi.mpr
    intro c
    cases c with
    | none => exact hu
    | some c =>
      rcases c with ⟨b,τ⟩
      exact (hasDerivAt_pi.mp hs) (.inr (.inr (.inl (i,b,τ))))
  have hh := hD.hasFDerivAt.comp_hasDerivAt t hz
  rw [drive_first_full] at hh
  exact hh

omit [Fintype T] in
/-- D4 supplies every trace velocity. Applied to residue or presence,
this is the complete SB2 chain rule at its differentiability points. -/
theorem trace_reference_rate (d : MindDriftData (Fin N) n T Λ)
    (u q : ℝ → Fin N → ℝ) (s : ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) (F : (Λ → ℝ) → ℝ) {t : ℝ}
    (hs : HasDerivAt s (assembledDrift d (u t) (q t) (s t)) t)
    (hF : DifferentiableAt ℝ F (mindTrace (s t) i)) :
    HasDerivAt (fun z ↦ F (mindTrace (s z) i))
      (∑ l, stateFirst F (mindTrace (s t) i) l*d.rate l*
        (mindActivity (s t) i-mindTrace (s t) i l)) t := by
  have ht : HasDerivAt (fun z ↦ mindTrace (s z) i)
      (fun l ↦ d.rate l*(mindActivity (s t) i-mindTrace (s t) i l)) t :=
    hasDerivAt_pi.mpr fun l ↦ (hasDerivAt_pi.mp hs) (.inr (.inr (.inr (i,l))))
  have hh := hF.hasFDerivAt.comp_hasDerivAt t ht
  rw [stateFirst_expansion] at hh
  simpa only [Function.comp_def, mul_assoc] using hh

theorem lifted_raw_read (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    rawRead d u q s i = smoothInput d (q i) i (liftState (u i) s)+
      d.residue (mindTrace s i) := by
  dsimp [rawRead, smoothInput, composedProduct, coordinateProduct, productRead,
    driveBranch, driveProjection, liftState, relationCoord, activityCoord,
    mindRelation, mindActivity, mindValue]
  change d.drive (u i) (q i) (fun b τ ↦ s (.inr (.inr (.inl (i,b,τ)))) )+
    d.residue (mindTrace s i)+(∑ j, s (.inl (i,j))*s (.inr (.inl j))) = _
  ring

end
end MindFormal.A630MenuSearch
