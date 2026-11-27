import MindFormal.Chapters.Ch12.CalibrationTransfer.Projection
import MindFormal.Chapters.Ch12.CalibrationTransfer.Signed
import MindFormal.Tools.CalibrationTransfer.Binding
import MindTag
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open CalibrationScale MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped BigOperators NNReal

/-- 15.17.2; L582 replacement, leaving L525 immutable.
P: a complete finite catalogue A+B, positive named interpreted probabilities
of total one, one chi>0, nonnegative cutoff/supports and positive actual
unreported load. H: each labelled settled comparison has its actual signed
normal rates, nonnegativity and face complementarity; no calibration or
support discrepancy is supplied. C: U12/U12c follow at both faces and in the
interior, with all supports, thresholds, competition, unreported load and
recurrent cross terms retained. Zero normal rates derive x=T and give the
old unprojected sector; the positive benchmark exists only at chi+mg<1.
For chi+mg>=1 the actual full clipped target still decides the projected
read. Half-line comparisons and their lower-face calibration inequality are
included. These are conditional constant comparisons, not an acquisition
or stationary-existence theorem. The fixed instrument is always x/chi. -/
@[clause "15.17" 2]
theorem result_15_17_2_L582 {A B : Type*} [Fintype A] [Fintype B]
    {χ g σ : ℝ} (hχ : 0 < χ) (hg : 0 ≤ g) (p : A → ℝ) (Z x : A ⊕ B → ℝ)
    (hp : ∑ a, p a = 1) (hpos : ∀ a, 0 < p a) (hZ : ∀ i, 0 ≤ Z i)
    (hload : 0 < σ + ∑ b, Z (.inr b)) :
    (∀ (ν : ℝ) (L U kL kU : A ⊕ B → ℝ),
      SettledFaces ν L U (normalizedTarget σ g Z) x kL kU →
      ProjectedConclusions χ g σ p Z x L U ∧
        ((∀ i, kL i = 0) → (∀ i, kU i = 0) → ∀ i, x i = normalizedTarget σ g Z i)) ∧
    (∀ (ν : ℝ) (L kL : A ⊕ B → ℝ),
      HalflineFaces ν L (normalizedTarget σ g Z) x kL →
      (∀ i (q : ℝ), x i / χ - q = max (L i) (normalizedTarget σ g Z i) / χ - q) ∧
      (∀ i (q : ℝ), x i / χ = q ↔
        (χ * q = L i ∧ normalizedTarget σ g Z i ≤ L i) ∨
          (L i < χ * q ∧ normalizedTarget σ g Z i = χ * q))) ∧
    (χ + (Fintype.card A : ℝ) * g < 1 →
      (∀ i, x i = normalizedTarget σ g Z i) → CompleteSettledConclusions χ g σ p Z x) ∧
    ((∀ i, x i = normalizedTarget σ g Z i) → (∀ a, x (.inl a) / χ = p a) →
      χ + (Fintype.card A : ℝ) * g < 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν L U kL kU F
    exact ⟨projected_conclusions hχ hg p Z x L U kL kU hp hpos hZ hload F,
      zero_push_target F⟩
  · intro ν L kL F
    refine ⟨fun i q ↦ by rw [F.projected i], ?_⟩
    intro i q
    rw [F.projected i]
    exact halfline_calibration hχ
  · intro hc hs
    exact complete_settled_conclusions hχ hg p Z x hp hpos hZ hload hc hs
  · intro hs hc
    have hr : ∀ a, normalizedTarget (σ + ∑ b, Z (.inr b)) g
        (fun a ↦ Z (.inl a)) a / χ = p a := by
      intro a
      rw [← hc a, hs]
      simp only [normalizedTarget, complete_pool_split σ Z]
    exact ((Judgment.positive_support_iff hχ hload p (fun a ↦ Z (.inl a)) hp hpos
      (fun a ↦ hZ (.inl a))).mp hr).1

/-- Holding the rare support and all other coefficients fixed, a competing
support alone can remove the upward error and reverse it. -/
theorem competition_disappearance :
    normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 1 else 0) true / (1 / 2) > 1 / 2 ∧
    normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 1 else 2) true / (1 / 2) = 1 / 2 ∧
    normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 1 else 3) true / (1 / 2) < 1 / 2 := by
  norm_num [normalizedTarget, pool]

/-- The labelled U14 comparison includes the general unequal-rate formula,
its positive sign, the optimum/all-scale error, the balanced limit, and the
complete flight table. It assigns no formula to an arbitrary native mind. -/
structure BindingConclusions (c μ p : ℝ) : Prop where
  ratio : bindingRare c μ p / (bindingRare c μ p + bindingOther c μ p) = tilt μ p
  error : tilt μ p - p = p * (1 - p) * (1 - 2 * μ) / tiltDen μ p
  upward : μ < 1 / 2 → p < tilt μ p
  optimal : binaryError (bindingRare c μ p) (bindingOther c μ p) p
      (1 / (bindingRare c μ p + bindingOther c μ p)) = |tilt μ p - p|
  all_scales : ∀ ρ, |tilt μ p - p| ≤ binaryError (bindingRare c μ p) (bindingOther c μ p) p ρ
  balanced : tilt (1 / 2) p = p
  flight_table : (1 / 10 : ℝ) * (1 / 2) + (1 - 1 / 10) * (1 / 18) = 1 / 10 ∧
    tilt (1 / 10) (1 / 2) = 9 / 10 ∧ tilt (1 / 10) (1 / 2) - 1 / 2 = 2 / 5
  flight_pair : bindingRare c (1 / 10) (1 / 2) = 9 * bindingOther c (1 / 10) (1 / 2) ∧
    binaryError (bindingRare c (1 / 10) (1 / 2)) (bindingOther c (1 / 10) (1 / 2)) (1 / 2)
      (1 / (bindingRare c (1 / 10) (1 / 2) + bindingOther c (1 / 10) (1 / 2))) = 2 / 5 ∧
    ∀ ρ, 2 / 5 ≤ binaryError (bindingRare c (1 / 10) (1 / 2)) (bindingOther c (1 / 10) (1 / 2))
      (1 / 2) ρ

theorem binding_conclusions {c μ p : ℝ} (hc : 0 < c) (hμ : 0 < μ) (hμ1 : μ < 1)
    (hp : 0 < p) (hp1 : p < 1) : BindingConclusions c μ p := by
  have hb := binding_best hc hμ hμ1 hp hp1
  exact ⟨(binding_ratio hc hμ hμ1 hp hp1).2.2,
    tilt_discrepancy (tiltDen_pos hμ hμ1 hp hp1).ne', fun hh ↦ tilt_upward hμ hh hp hp1,
    hb.1, hb.2, tilt_balanced p, flight_table, flight_read hc⟩

variable {Ω A J D : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 15.17.4; L582. P: a supplied complete native history, unrestricted J,
truthful interpreted events, one chi>0 and named outcome contents. H: all
native writers, gain, vector values/traces, races and causal returns remain
actual. C: the signed full instantaneous residual is necessary and sufficient
for upward, zero or reverse read error. It includes the complete competing
pool and clipping, without a universal rarity sign. The explicit complete
support comparison fixes the rare support and removes/reverses its error by
increasing only the competing load. The U14 comparison is included as a
separate labelled corner with binding dominance, negligible across-case
background, weak read feedback and negligible relative threshold encoded
by its common positive-factor reference pair. Its general formula and full
flight example are derived. Catalogue .4 is signed residual and .5 is U14;
the L582 obligation table reverses those descriptions, so both bundles are
retained under both tags. No finite-coefficient acquisition is inferred
from the limiting corner: the noisy transfer is the separate U15 tag. -/
@[clause "15.17" 4]
theorem result_15_17_4_L582 (a : A) {χ : ℝ} (hχ : 0 < χ)
    (label : D → Fin (N a)) (F : InterpretedEvents μ D) :
    SignedConclusions E a χ label F ∧
      (normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 1 else 0) true / (1 / 2) > 1 / 2 ∧
       normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 1 else 2) true / (1 / 2) = 1 / 2 ∧
       normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 1 else 3) true / (1 / 2) < 1 / 2) ∧
      ∀ {c m p : ℝ}, 0 < c → 0 < m → m < 1 → 0 < p → p < 1 → BindingConclusions c m p :=
  ⟨signed_conclusions E a hχ label F, competition_disappearance, binding_conclusions⟩

/-- 15.17.5; L582. P/H/C: the same full signed-native and explicitly labelled
binding-corner bundles as .4, intentionally retaining both because the order
and catalogue interchange their descriptions. U14 uses exactly the printed
reference activities c*(p/mu,(1-p)/(1-mu)), c>0; the general positive unequal-
rate error, mu=.1,p=.5 flight table, other row 1/18, ratio 9:1, read .9 and
error .4, every-scale obstruction and best-scale rare overestimate all follow.
The actual native read always uses fixed chi and its full residual. Neither
rarity nor an arbitrary scale forces an upward sign. General noisy moving
transfer is discharged separately under .6, with boundary discrepancy. -/
@[clause "15.17" 5]
theorem result_15_17_5_L582 (a : A) {χ : ℝ} (hχ : 0 < χ)
    (label : D → Fin (N a)) (F : InterpretedEvents μ D) :
    SignedConclusions E a χ label F ∧
      (normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 1 else 0) true / (1 / 2) > 1 / 2 ∧
       normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 1 else 2) true / (1 / 2) = 1 / 2 ∧
       normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 1 else 3) true / (1 / 2) < 1 / 2) ∧
      ∀ {c m p : ℝ}, 0 < c → 0 < m → m < 1 → 0 < p → p < 1 → BindingConclusions c m p :=
  result_15_17_4_L582 E a hχ label F

end
end MindFormal.CalibrationTransfer
