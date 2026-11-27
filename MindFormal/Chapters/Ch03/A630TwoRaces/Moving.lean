import MindFormal.Run.A630TwoRaces.Unfocused
import MindTag
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}

/-- 03.20.14. P: TR1.7 on an actual original-noise complete history.
H: any sharp realization of that history, any finite horizon and time in it.
C: the activity and every pairwise activity gap split exactly into the
unfocused target evaluated on the SAME attended moving state, the signed
direct pulse integral, and the exponentially weighted original innovation
plus the physical Stieltjes lower push. Admission and progressive input
derive integrability; no enclosure, zero mean, second run or omitted
regulator is assumed. In particular the identity holds before first action. -/
@[clause "03.20" 14]
theorem result_03_20_14_L633 {a : A} {ω : Ω} (R : SharpRealization E a ω)
    (H : NNReal) (t : HorizonTime (H : ℝ)) :
    (∀ i, mindActivity (E.observed.path a (t : ℝ).toNNReal ω) i =
      expConv R.path.data.activity.ν (mindActivity (E.observed.path a 0 ω) i)
        (unfocusedTarget R.path i) t +
      directPulse R.path (unfocusedTarget R.path) i t + pathRemainder R.path i H t) ∧
    (∀ head rival, mindActivity (E.observed.path a (t : ℝ).toNNReal ω) head -
        mindActivity (E.observed.path a (t : ℝ).toNNReal ω) rival =
      (expConv R.path.data.activity.ν (mindActivity (E.observed.path a 0 ω) head)
          (unfocusedTarget R.path head) t -
        expConv R.path.data.activity.ν (mindActivity (E.observed.path a 0 ω) rival)
          (unfocusedTarget R.path rival) t) -
      (directPulse R.path (unfocusedTarget R.path) rival t -
        directPulse R.path (unfocusedTarget R.path) head t) +
      pathRemainder R.path head H t - pathRemainder R.path rival H t) := by
  have h := moving_decomposition R.path H (unfocusedTarget R.path)
    (fun i ↦ native_unfocused_integrable R i H) t
  simpa only [R.state, Real.toNNReal_zero] using h

end
end MindFormal.A630TwoRaces
