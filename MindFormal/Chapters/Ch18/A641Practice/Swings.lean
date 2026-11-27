import MindFormal.Run.A641Practice.Swings
import MindFormal.Tools.A641Practice.PhaseRoot
import MindFormal.Run.A641Practice.WriterCovariance
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection A617Market
open scoped NNReal

/-- AS4.5 and AS4.7: the full vector conditional III comparison has no
sign fixed by a symmetric outcome swing. In the source's explicitly
isolated constant-presence mean-write comparison, every positive pair of
slopes gives the stated magnitude displacement; slopes (2,1) and (1,2)
give opposite strict displacements on exactly the same two-point delivery.
The roots are conditional mean-write roots, with the named holds, and are
not asserted to be expected magnitudes of a noisy native bank. -/
@[clause "23.8" 10]
theorem result_23_8_10_L646 :
    (∀ (C T Λ : Type) (n : ℕ) [Fintype C] [Fintype Λ]
      (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
      (μ z : Fin n → ℝ) (i : C) (b : Fin n) (a : T),
      (valueAtDelivery d s (μ+z) i b a+valueAtDelivery d s (μ-z) i b a)/2-
        valueAtDelivery d s μ i b a=d.presence (mindTrace s i)*d.η b*
        ((d.response (fun k ↦ μ k+z k-forecastAt d s a k) b+
          d.response (fun k ↦ μ k-z k-forecastAt d s a k) b)/2-
          d.response (fun k ↦ μ k-forecastAt d s a k) b)) ∧
    (∀ up down μ d τ C : ℝ,0<up → 0<down → 0≤d → d≤μ → 0<τ → 0<C →
      |swingValue up down μ d τ C|-|τ/C*μ|=τ/C*slopeAsymmetry up down*d) ∧
    (twoSlope 2 1 (2-swingForecast 2 1 1 1)+twoSlope 2 1 (-swingForecast 2 1 1 1))/2=0 ∧
    (twoSlope 1 2 (2-swingForecast 1 2 1 1)+twoSlope 1 2 (-swingForecast 1 2 1 1))/2=0 ∧
    1 < |swingValue 2 1 1 1 1 1| ∧ |swingValue 1 2 1 1 1 1|<1 := by
  refine ⟨?_,?_,opposite_swing_values⟩
  · intro C T Λ n _ _ d s μ z i b a
    exact conditional_value_swing d s μ z i b a
  · intro up down μ d τ C hu hd hD hμ hτ hC
    exact swing_value_magnitude hu hd hD hμ hτ hC

/-- AS4.8: the swing effect multiplies the entire II bracket and so has
its sign. Both correction and binding are present. The two-phase
conditional mean-write root can move either way under larger phase gain;
the full moving stationary process instead keeps the joint covariance,
with an actual true martingale justifying innovation centering. No native
stationary distribution or convergence to the isolated root is assumed. -/
@[clause "23.8" 11]
theorem result_23_8_11_L646 :
    (∀ (C T Λ : Type) (n : ℕ) [Fintype C]
      (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
      (u q : C → ℝ) (i j : C) (μ z : T → Fin n → ℝ),
      (fullRelationBracket d u q s i j*d.gain (fun a b ↦ |μ a b+z a b|)+
        fullRelationBracket d u q s i j*d.gain (fun a b ↦ |μ a b-z a b|))/2-
        fullRelationBracket d u q s i j*d.gain (fun a b ↦ |μ a b|)=
        ((d.gain (fun a b ↦ |μ a b+z a b|)+d.gain (fun a b ↦ |μ a b-z a b|))/2-
          d.gain (fun a b ↦ |μ a b|))*fullRelationBracket d u q s i j) ∧
    (∀ p M1 M0 W1 W0 : ℝ,0<p → p<1 → 0<M1 → 0<M0 →
      phaseRoot p M1 M0 W1 W0-(p*W1+(1-p)*W0)=
        p*(1-p)*(M1-M0)*(W1-W0)/(p*M1+(1-p)*M0)) ∧
    (1/2:ℝ)<phaseRoot (1/2) 2 1 1 0 ∧
    phaseRoot (1/2) 2 1 0 1<(1/2:ℝ) ∧
    ∀ (Ω A J : Type) [mΩ : MeasurableSpace Ω] [Fintype A]
      (N n : A → ℕ) (V Λ : A → Type) [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℝ≥0 mΩ)
      (B : J → ℝ≥0 → Ω → ℝ) (hB : BrownianFiltration μ ℱ B)
      (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
      (H : ℝ≥0) (a : A) (i j : Fin (N a)),PhysicalRange E →
      StationaryCoordinate E (fun _ ↦ H) a (.inl (i,j)) →
      0<occupation (μ:=μ) (fun _ ↦ H) (completeGain E a) →
      Martingale (coordinateInnovation E a (.inl (i,j))) ℱ μ →
      occupation (μ:=μ) (fun _ ↦ H) (completeBracket E a i j)=
        -occupationCovariance (μ:=μ) (fun _ ↦ H) (completeGain E a) (completeBracket E a i j)/
          occupation (μ:=μ) (fun _ ↦ H) (completeGain E a) := by
  refine ⟨?_,?_,by norm_num [phaseRoot],by norm_num [phaseRoot],?_⟩
  · intro C T Λ n _ d s u q i j μ z
    exact conditional_relation_swing d s u q i j μ z
  · intro p M1 M0 W1 W0 hp hp1 hM1 hM0
    exact phase_displacement hp hp1 hM1 hM0
  · intro Ω A J _ _ N n V Λ _ _ μ _ ℱ B hB E H a i j hp hs hg hm
    exact relation_covariance_centered E H a i j hp hs hg hm

end
end MindFormal.A641Practice
