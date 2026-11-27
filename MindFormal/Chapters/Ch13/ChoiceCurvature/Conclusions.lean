import MindFormal.Chapters.Ch13.ChoiceCurvature.Interpretation
import MindFormal.Chapters.Ch13.ChoiceCurvature.Allais
import MindFormal.Run.NativeExpectationRepair.History
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ChoiceCurvature
noncomputable section
open MeasureTheory ProbabilityTheory Set DescriptionWeights
open scoped NNReal BigOperators

variable {N n : ℕ} {V Λ J : Type*} [Fintype V]

/-- DW1.3 in the actual complete III bank, with one unchanged unit. -/
def FullResidual (M : EquationInstance N n V Λ J) : Prop :=
  ∀ (projection : V → Fin n → ℝ) (s : MindState (Fin N) n V Λ)
    (selected : Finset (Fin N)) (unit : ℝ) (proposed V₀ : Fin N → ℝ),
    let c := fun j ↦ M.presence (mindTrace s j)
    let v := valueRead projection s
    Prospect.projectedForecast M projection s/unit =
      (∑ j ∈ selected, c j/unit*v j)+(∑ j ∈ selectedᶜ, c j*v j)/unit ∧
    Prospect.projectedForecast M projection s/unit-(∑ j ∈ selected, proposed j*V₀ j)=
      (∑ j ∈ selected, (c j/unit-proposed j)*V₀ j)+
      (∑ j ∈ selected, c j/unit*(v j-V₀ j))+(∑ j ∈ selectedᶜ, c j*v j)/unit ∧
    |Prospect.projectedForecast M projection s/unit-(∑ j ∈ selected, proposed j*V₀ j)| ≤
      (∑ j ∈ selected, |c j/unit-proposed j| *|V₀ j|)+
      (∑ j ∈ selected, |c j/unit| *|v j-V₀ j|)+(∑ j ∈ selectedᶜ, |c j*v j/unit|)

theorem full_residual (M : EquationInstance N n V Λ J) : FullResidual M := actual_forecast M

structure CurveClaims : Prop where
  calibrated : ∀ γ d g P H h : ℝ, 0 < γ → 0 < γ*(d-g*H) → 0 ≤ h →
    0 < P+H*h → γ*max ((g*P+d*h)/(P+H*h)-g) 0=F (γ*(d-g*H)) P H h
  branches : ∀ K P H h : ℝ, 0 < K → 0 < P → 0 < P+H*h → CurvatureLaw K P H h
  signedSides : ∀ γp γm dp dm g P Hp Hm h : ℝ,
    0 < γp → 0 < γm → 0 < γp*(dp-g*Hp) → 0 < γm*(dm-g*Hm) →
    0 ≤ h → 0 < P+Hp*h → 0 < P+Hm*h →
    γp*max ((g*P+dp*h)/(P+Hp*h)-g) 0=F (γp*(dp-g*Hp)) P Hp h ∧
    -(γm*max ((g*P+dm*h)/(P+Hm*h)-g) 0) = -F (γm*(dm-g*Hm)) P Hm h
  decrement : ∀ (f f' : ℝ → ℝ) (z h f'' : ℝ),
    HasDerivAt f (f' (z-h)) (z-h) → HasDerivAt f' f'' (z-h) → f'' < 0 →
    HasDerivAt (fun x ↦ f z-f (z-x)) (f' (z-h)) h ∧
      HasDerivAt (fun x ↦ f' (z-x)) (-f'') h ∧ 0 < -f''

theorem curve_claims : CurveClaims where
  calibrated := fun _ _ _ _ _ _ ↦ calibrated_magnitude
  branches := fun _ _ _ _ ↦ curvature_law
  signedSides := by
    intro _ _ _ _ _ _ _ _ _ hγp hγm hKp hKm hh hdp hdm
    exact ⟨calibrated_magnitude hγp hKp hh hdp,
      congrArg Neg.neg (calibrated_magnitude hγm hKm hh hdm)⟩
  decrement := fun _ _ _ _ _ ↦ decrement_curvature

structure ComparisonClaims : Prop where
  signed : ∀ G L : ℝ → ℝ, ∀ w υ h rG sG rL sL,
    rG-sG=w*G h-G (υ*h)+(rG-w*G h)-(sG-G (υ*h)) ∧
    rL-sL=L (υ*h)-w*L h+(rL-(-w*L h))-(sL-(-L (υ*h)))
  positiveTests : ∀ G L : ℝ → ℝ, ∀ w υ h, 0 < G h → 0 < L h →
    (0 < w*G h-G (υ*h) ↔ G (υ*h)/G h < w) ∧
    (L (υ*h)-w*L h < 0 ↔ L (υ*h)/L h < w) ∧
    (w*G h-G (υ*h) < 0 ↔ w < G (υ*h)/G h) ∧
    (0 < L (υ*h)-w*L h ↔ w < L (υ*h)/L h)
  rationalTests : ∀ K P H w υ h, 0 < K → 0 < h → 0 < P+H*h →
    (0 < gainGap K P H w υ h 0 ↔ ratio P H υ h < w) ∧
    (lossGap K P H w υ h 0 < 0 ↔ ratio P H υ h < w) ∧
    (gainGap K P H w υ h 0 < 0 ↔ w < ratio P H υ h) ∧
    (0 < lossGap K P H w υ h 0 ↔ w < ratio P H υ h)
  insufficient : ∀ P H p h, 0 < P → 0 < H → 0 < p → p < 1 → 0 < h →
    ∃ w, p < w ∧ w < ratio P H p h
  ninety : ratio 1 (1/2) (9/10) 1=27/29 ∧ (47/50:ℝ)<19/20 ∧
    ratio 1 (1/2) (9/10) 1<47/50 ∧ 0 < gainGap 1 1 (1/2) (47/50) (9/10) 1 0
  residualMargin : ∀ actual reference ε : ℝ, |actual-reference| ≤ ε →
    (ε < reference → 0 < actual) ∧ (ε < -reference → actual < 0)

theorem comparison_claims : ComparisonClaims where
  signed := full_signed_gaps
  positiveTests := fun _ _ _ _ _ ↦ positive_curve_tests _ _
  rationalTests := fun _ _ _ _ _ _ ↦ score_tests
  insufficient := fun _ _ _ _ ↦ intermediate_weight
  ninety := ninety_control
  residualMargin := fun actual reference ε ↦ signed_margin (actual := actual) (reference := reference) (ε := ε)

structure StakeClaims : Prop where
  positiveSlope : ∀ P H p w h, 0 < P → 0 < H → 0 < p → p < 1 → 0 < h →
    (p < w → w < 1 → (ratio P H p h < w ↔ h < P*(w-p)/(H*p*(1-w)))) ∧
    (w ≤ p → ¬ratio P H p h < w) ∧ (1 ≤ w → ratio P H p h < w)
  zeroSlope : ∀ P p h w, 0 < P → (ratio P 0 p h < w ↔ p < w)
  longShot : ∀ P H h J₀ J₁, 0 < P → 0 < J₀ →
    ∃ δ > 0, ∀ p : ℝ, 0 < p → p < δ → p < 1 ∧
      0 < P+H*p*h ∧ ratio P H p h < J₀+J₁*p

theorem stake_claims : StakeClaims where
  positiveSlope := fun _ _ _ _ _ ↦ stake_regimes
  zeroSlope := zero_slope
  longShot := fun _ _ _ _ _ ↦ eventual_small_chance

structure SeparableClaims : Prop where
  interval : ∀ Gs Gh a b c dF dR, 0 < Gs → 0 < a →
    (0 < fullSeparable Gs Gh a b dF ∧ 0 < reduced Gs Gh a c dR ↔
      (c-dR/Gs)/a < Gh/Gs ∧ Gh/Gs < (1-b+dF/Gs)/a)
  nonempty : ∀ a b c, 0 < a →
    ((∃ r : ℝ, c/a < r ∧ r < (1-b)/a) ↔ c+b < 1)
  objective : (34/100:ℝ)/(33/100)=(1-66/100)/(33/100) ∧
    ∀ Gs Gh, 0 < Gs → ¬(0 < fullSeparable Gs Gh (33/100) (66/100) 0 ∧
      0 < reduced Gs Gh (33/100) (34/100) 0)
  affine : ∀ J₀ J₁, 0 < J₀+J₁*(33/100) →
    ((∃ r : ℝ, (J₀+J₁*(34/100))/(J₀+J₁*(33/100)) < r ∧
      r < (1-(J₀+J₁*(66/100)))/(J₀+J₁*(33/100))) ↔ 2*J₀+J₁ < 1)

theorem separable_claims : SeparableClaims where
  interval := fun _ _ _ _ _ _ _ ↦ separable_interval
  nonempty := fun _ _ _ ↦ separable_nonempty
  objective := ⟨by norm_num,fun Gs Gh hs ↦ (objective_control Gs Gh hs).2⟩
  affine := fun _ _ h ↦ (affine_allais_conditions h).1

structure CumulativeClaims : Prop where
  interval : ∀ Gs Gh a b c dF dR, 0 < Gs → 0 < a →
    (0 < fullCumulative Gs Gh a b dF ∧ 0 < reduced Gs Gh a c dR ↔
      (c-dR/Gs)/a < Gh/Gs ∧ Gh/Gs < 1+(1-b+dF/Gs)/a)
  nonempty : ∀ a b c, 0 < a →
    ((∃ r : ℝ, c/a < r ∧ r < 1+(1-b)/a) ↔ c-a < 1-b)
  weights : ∀ (m : ℕ) (w : ℝ → ℝ) (tail : ℕ → ℝ),
    MonotoneOn w (Icc 0 1) → w 0=0 → w 1=1 → tail 0=1 → tail m=0 →
    (∀ j ≤ m, tail j ∈ Icc 0 1) → (∀ j < m, tail (j+1) ≤ tail j) →
    (∀ j < m, 0 ≤ cumulativeWeight w tail j) ∧
      ∑ j ∈ Finset.range m, cumulativeWeight w tail j=1
  affine : ∀ J₀ J₁, 0 < J₀+J₁*(33/100) →
    ((∃ r : ℝ, (J₀+J₁*(34/100))/(J₀+J₁*(33/100)) < r ∧
      r < 1+(1-(J₀+J₁*(99/100)))/(J₀+J₁*(33/100))) ↔ J₀+J₁ < 1)

theorem cumulative_claims : CumulativeClaims where
  interval := fun _ _ _ _ _ _ _ ↦ cumulative_interval
  nonempty := fun _ _ _ ↦ cumulative_nonempty
  weights := fun m w tail hw hzero hone hfirst hlast htail horder ↦
    cumulative_weights w hw hzero hone tail m htail horder hfirst hlast
  affine := fun _ _ h ↦ (affine_allais_conditions h).2

end
end MindFormal.ChoiceCurvature
