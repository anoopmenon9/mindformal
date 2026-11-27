import MindFormal.Example.ReceptionExtension.Outcome
import MindFormal.Example.ReceptionExtension.Noise

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory BrownianFiltration
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The original own construction has the displayed primitive world
on its probability-one construction event. -/
private theorem new_read (γ ε h : ℝ) (hγ : 0≤γ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (newExperiment γ ε h hγ hε hh G hG).own.data.toPhysicalNoiseData.Good ω) :
    ((newExperiment γ ε h hγ hε hh G hG).supportHistory ω).read=
      fun t hist ↦ returnedInput h t hist := by
  funext t hist
  change (if (newExperiment γ ε h hγ hε hh G hG).own.data.toPhysicalNoiseData.Good ω
    then _ else _)=_
  rw [ite_eq_left hg]
  rfl

/-- Both independent own-run constructions use the very same ten
ground innovations; the conjunction therefore pays one maximal-inequality
bill. Both full state errors, qualification and opposite score margins are
retained, and the native events are conclusions. -/
theorem joint_pathwise (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ε h r e : ℝ) (hε : 0<ε) (hh : 0<h) (hr : 0<r) (hr24 : r<1/24) (he : 0<e)
    (hsmall : h<r/(4*commonB)) (hgap : h < margin/(24*commonL*commonB))
    (hclose : e*Real.exp (2*commonL*h)<r/4)
    (hnoise : e*Real.exp (2*commonL*h) < margin*h/24) :
    ∀ᵐ ω ∂G.μ, ω∈noiseEvent G ε e ⟨2*h,by positivity⟩ → ∀ m : Bool,
      let E := newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG
      let D := E.supportHistory ω
      let R := reference (strength m) ε h (strength_nonnegative m) hε hh
      (∀ t : HorizonTime (2*h), ‖D.state t-R.path t‖≤e*Real.exp (2*commonL*h)) ∧
      (∀ i, 1/2 < score (D.state (2*h)) i) ∧
      (if m then margin*h/4<contrast (D.state (2*h))
        else contrast (D.state (2*h))< -margin*h/4) ∧
      (∀ c, E.supportRecord ⟨2*h,by positivity⟩ c 1 ω=(2*h,Sum.inl (winner m))) := by
  let E := fun m ↦ newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG
  let H : ℝ≥0 := ⟨2*h,by positivity⟩
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian,G.adapted,G.joint_independent,G.future_independent⟩
  have hi (m) : ∀ᵐ ω ∂G.μ, ∀ t≤H, ∀ c, (E m).ownPath t ω c=
      match c with | .inr (.inr (.inr _)) => 0 | _ => ε*G.brownian c t ω :=
    own_innovations (strength m) ε h (strength_nonnegative m) hε hh G hG _ _ _ H
  filter_upwards [ae_all_iff.mpr hi,
    ae_all_iff.mpr (fun m ↦ physicalBrownian_good_ae (E m).own.data.toPhysicalNoiseData),
    hB.continuousSources_eq] with ω hin hg hsrc hn m
  have hdrv (t : ℝ≥0) (ht : (t:ℝ)≤2*h) : ‖((E m).supportHistory ω).driver t‖≤e := by
    apply (pi_norm_le_iff_of_nonneg he.le).mpr
    intro c
    rw [Real.norm_eq_abs,(E m).own_driver_eq (hg m),hin m t ht c]
    rcases c with ij | (i | (iba | il))
    · rw [←hsrc (.inl ij) t]
      exact noiseEvent_bound G he.le hn _ rfl t ht
    · rw [←hsrc (.inr (.inl i)) t]
      exact noiseEvent_bound G he.le hn _ rfl t ht
    · rw [←hsrc (.inr (.inr (.inl iba))) t]
      exact noiseEvent_bound G he.le hn _ rfl t ht
    · simpa only [abs_zero] using he.le
  have hout := actual_outcome ((E m).supportHistory ω) m ε h r e hε hh hr hr24 he.le
    hsmall hgap hclose hnoise rfl rfl rfl
    (new_read (strength m) ε h (strength_nonnegative m) hε hh G hG ω (hg m)) rfl hdrv
  exact ⟨hout.1,hout.2.1,hout.2.2.1,
    fun c ↦ ((E m).support_record_event_iff H c 1 ω (2*h) (winner m)).mpr (hout.2.2.2 c)⟩

/-- RV1.9's joint reversal probability at the exact second release.
The original fixed positive loading is preserved in every nontrace row. -/
theorem joint_probability (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ε h r e : ℝ) (hε : 0<ε) (hh : 0<h) (hr : 0<r) (hr24 : r<1/24) (he : 0<e)
    (hsmall : h<r/(4*commonB)) (hgap : h < margin/(24*commonL*commonB))
    (hclose : e*Real.exp (2*commonL*h)<r/4)
    (hnoise : e*Real.exp (2*commonL*h) < margin*h/24) :
    1-min 1 (20*ε^2*h/e^2)≤G.μ.real {ω | ∀ m : Bool,
      (newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportRecord
        ⟨2*h,by positivity⟩ false 1 ω=(2*h,Sum.inl (winner m))} := by
  let := G.probability
  apply (noiseEvent_probability G hG ε e h he hh).trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [joint_pathwise G hG ε h r e hε hh hr hr24 he hsmall hgap hclose hnoise]
    with ω hω hn m
  exact (hω hn m).2.2.2 false

end
end MindFormal.ReceptionExtension
