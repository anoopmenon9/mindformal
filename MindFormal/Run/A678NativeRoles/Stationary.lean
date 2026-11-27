import MindFormal.Run.A678NativeRoles.Performance
import MindFormal.Tools.KernelResponse

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeRoles
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal ENNReal

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))

def recordFree : Set (OfferRecord A N n V Λ ℝ) := {r | p.free (unscore r) = true}

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem recordFree_measurable : MeasurableSet (recordFree p) :=
  (p.free_measurable.comp unscore_measurable) (measurableSet_singleton true)

def scoreRow (S : PrimaryReturn A N n V Λ) (x : X) : ℝ :=
  ∫ r, if p.free (unscore r) then S.read r else 0 ∂scoredKernel E p S x

def freeRow (S : PrimaryReturn A N n V Λ) (x : X) : ℝ :=
  ∫ r, if p.free (unscore r) then (1 : ℝ) else 0 ∂scoredKernel E p S x

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem freeScore_measurable (score : OfferRecord A N n V Λ ℝ → ℝ) (hs : Measurable score) :
    Measurable (fun r ↦ if p.free (unscore r) then score r else 0) :=
  hs.ite (recordFree_measurable p) measurable_const

theorem scoreRow_measurable (S : PrimaryReturn A N n V Λ) : Measurable (scoreRow E p S) :=
  (freeScore_measurable p S.read S.read_measurable).stronglyMeasurable.integral_kernel.measurable

theorem scoreRow_bound (S : PrimaryReturn A N n V Λ) (x : X) : ‖scoreRow E p S x‖ ≤ S.bound := by
  have hb : ∀ r, ‖if p.free (unscore r) then S.read r else 0‖ ≤ S.bound := by
    intro r
    split_ifs
    · exact S.read_bound r
    · simpa using S.nonneg
  simpa only [scoreRow, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := scoredKernel E p S x) (Filter.Eventually.of_forall hb)

theorem freeRow_measurable (S : PrimaryReturn A N n V Λ) : Measurable (freeRow E p S) :=
  (freeScore_measurable p (fun _ ↦ 1) measurable_const).stronglyMeasurable.integral_kernel.measurable

theorem freeRow_bound (S : PrimaryReturn A N n V Λ) (x : X) : ‖freeRow E p S x‖ ≤ 1 := by
  simpa only [freeRow, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := scoredKernel E p S x)
      (Filter.Eventually.of_forall (fun r ↦ by split_ifs <;> norm_num :
        ∀ r, ‖if p.free (unscore r) then (1 : ℝ) else 0‖ ≤ 1))

/-- This mark is the actual linear primary return, proved by scored_joint
and conditional_return, rather than a supplied conditional reward row. -/
def settledReturn (S : PrimaryReturn A N n V Λ) (π : Measure X) : ℝ :=
  ∫ r, S.mark r ∂cond (scoredKernel E p S ∘ₘ π) (recordFree p)

theorem score_ratio (S : PrimaryReturn A N n V Λ) (π : Measure X) [IsProbabilityMeasure π] :
    (∫ r, S.read r ∂cond (scoredKernel E p S ∘ₘ π) (recordFree p)) =
      KernelPoisson.freeRatio π (scoreRow E p S) (freeRow E p S) := by
  let L := scoredKernel E p S ∘ₘ π
  have hm := recordFree_measurable p
  have hb : ∀ r, ‖if p.free (unscore r) then S.read r else 0‖ ≤ S.bound := by
    intro r
    split_ifs
    · exact S.read_bound r
    · simpa using S.nonneg
  have hscore : (∫ r, if p.free (unscore r) then S.read r else 0 ∂L) =
      ∫ x, scoreRow E p S x ∂π := by
    dsimp only [L]
    rw [Measure.comp_eq_comp_const_apply]
    exact Kernel.integral_comp (MinorizedInvariant.bounded_integrable L
      (freeScore_measurable p S.read S.read_measurable) hb)
  have hw : (∫ r, if p.free (unscore r) then (1 : ℝ) else 0 ∂L) =
      ∫ x, freeRow E p S x ∂π := by
    dsimp only [L]
    rw [Measure.comp_eq_comp_const_apply]
    exact Kernel.integral_comp (MinorizedInvariant.bounded_integrable L
      (freeScore_measurable p (fun _ ↦ 1) measurable_const)
      (C := 1) (fun r ↦ by split_ifs <;> norm_num))
  have hsf : (fun r ↦ if p.free (unscore r) then S.read r else 0) =
      (recordFree p).indicator S.read := by funext r; simp [recordFree, Set.indicator]
  have hwf : (fun r ↦ if p.free (unscore r) then (1 : ℝ) else 0) =
      (recordFree p).indicator (fun _ ↦ (1 : ℝ)) := by
    funext r; simp [recordFree, Set.indicator]
  rw [hsf, integral_indicator hm] at hscore
  rw [hwf, integral_indicator hm] at hw
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply_univ] at hw
  change L.real (recordFree p) = ∫ x, freeRow E p S x ∂π at hw
  change (∫ r, S.read r ∂cond L (recordFree p)) = _
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    ← measureReal_def, hscore, smul_eq_mul, hw]
  unfold KernelPoisson.freeRatio
  ring

theorem settledReturn_eq (S : PrimaryReturn A N n V Λ) (π : Measure X) [IsProbabilityMeasure π]
    (bounded : ∀ᵐ r ∂(scoredKernel E p S ∘ₘ π), ‖S.mark r‖ ≤ S.bound) :
    settledReturn E p S π = KernelPoisson.freeRatio π (scoreRow E p S) (freeRow E p S) := by
  have he : S.mark =ᵐ[cond (scoredKernel E p S ∘ₘ π) (recordFree p)] S.read :=
    cond_absolutelyContinuous.ae_eq (bounded.mono fun _ h ↦ (S.read_eq h).symm)
  exact (integral_congr_ae he).trans (score_ratio E p S π)

/-- The bounded centered Poisson solution is derived from the printed
positive block minorization, invariant law and positive free mass. -/
theorem return_poisson (S : PrimaryReturn A N n V Λ)
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positiveε : ε ≠ 0) (m : ℕ) (hm : 0 < m)
    (minor : ∀ x, ε • ν ≤ MinorizedInvariant.power (scoredTransition E p S) m x)
    (π : Measure X) [IsProbabilityMeasure π]
    (invariant : scoredTransition E p S ∘ₘ π = π)
    (positive : 0 < ∫ x, freeRow E p S x ∂π) :
    let G := scoreRow E p S
    let w := freeRow E p S
    let q := KernelPoisson.freeRatio π G w
    let H := KernelPoisson.solution (scoredTransition E p S) (fun x ↦ G x - q * w x)
    Measurable H ∧ (∃ C, ∀ x, ‖H x‖ ≤ C) ∧ (∫ x, H x ∂π) = 0 ∧
      ∀ x, H x - (∫ y, H y ∂scoredTransition E p S x) = G x - q * w x := by
  let G := scoreRow E p S
  let w := freeRow E p S
  let q := KernelPoisson.freeRatio π G w
  have hG := scoreRow_measurable E p S
  have hw := freeRow_measurable E p S
  have bG := scoreRow_bound E p S
  have bw := freeRow_bound E p S
  have hb (x) : ‖G x - q * w x‖ ≤ S.bound + |q| := by
    calc
      _ ≤ ‖G x‖ + ‖q * w x‖ := norm_sub_le _ _
      _ ≤ S.bound + |q| * 1 := by
        rw [norm_mul, Real.norm_eq_abs q]
        exact add_le_add (bG x) (mul_le_mul_of_nonneg_left (bw x) (abs_nonneg q))
      _ = _ := by ring
  exact KernelPoisson.of_minorization (scoredTransition E p S) ν ε hε positiveε m hm minor
    π invariant (hG.sub (hw.const_mul q)) hb
    (KernelPoisson.freeRatio_centered π hG hw bG bw positive)

variable {Ω' J' : Type*} [mΩ' : MeasurableSpace Ω']
  {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {ℱ' : Filtration ℝ≥0 mΩ'}
  {B' : J' → ℝ≥0 → Ω' → ℝ} {hB' : BrownianFiltration μ' ℱ' B'}

/-- MY1.3 retains direct return, free reweighting, future return and both
free denominators. Only the reference continuation needs the mixing hold. -/
theorem stationary_response
    (E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB')
    (p' : Protocol (Ω := Ω') (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))
    (S : PrimaryReturn A N n V Λ)
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positiveε : ε ≠ 0) (m : ℕ) (hm : 0 < m)
    (minor : ∀ x, ε • ν ≤ MinorizedInvariant.power (scoredTransition E p S) m x)
    (π π' : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (invariant : scoredTransition E p S ∘ₘ π = π)
    (invariant' : scoredTransition E' p' S ∘ₘ π' = π')
    (positive : 0 < ∫ x, freeRow E p S x ∂π) (positive' : 0 < ∫ x, freeRow E' p' S x ∂π')
    (bounded : ∀ᵐ r ∂(scoredKernel E p S ∘ₘ π), ‖S.mark r‖ ≤ S.bound)
    (bounded' : ∀ᵐ r ∂(scoredKernel E' p' S ∘ₘ π'), ‖S.mark r‖ ≤ S.bound) :
    let G := scoreRow E p S
    let G' := scoreRow E' p' S
    let w := freeRow E p S
    let w' := freeRow E' p' S
    let q := KernelPoisson.freeRatio π G w
    let H := KernelPoisson.solution (scoredTransition E p S) (fun x ↦ G x - q * w x)
    settledReturn E' p' S π' - settledReturn E p S π =
      (∫ x, G' x - G x - q * (w' x - w x) +
        ((∫ y, H y ∂scoredTransition E' p' S x) - (∫ y, H y ∂scoredTransition E p S x)) ∂π') /
          (∫ x, w' x ∂π') := by
  dsimp only
  rw [settledReturn_eq E p S π bounded, settledReturn_eq E' p' S π' bounded']
  exact KernelPoisson.freeRatio_difference (scoredTransition E p S) (scoredTransition E' p' S)
    ν ε hε positiveε m hm minor π π' invariant invariant'
    (scoreRow_measurable E p S) (scoreRow_measurable E' p' S)
    (freeRow_measurable E p S) (freeRow_measurable E' p' S)
    (scoreRow_bound E p S) (scoreRow_bound E' p' S) (freeRow_bound E p S) (freeRow_bound E' p' S)
    positive positive'

/-- One unchanged mixing native kernel has one stationary score. -/
theorem common_stationary (S : PrimaryReturn A N n V Λ)
    (ν : Measure X) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (positiveε : ε ≠ 0) (m : ℕ)
    (minor : ∀ x, ε • ν ≤ MinorizedInvariant.power (scoredTransition E p S) m x)
    (π π' : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (invariant : scoredTransition E p S ∘ₘ π = π)
    (invariant' : scoredTransition E p S ∘ₘ π' = π') :
    π' = π ∧ settledReturn E p S π' = settledReturn E p S π := by
  have he := MinorizedInvariant.invariant_unique_blocks (scoredTransition E p S) ν ε hε m
    positiveε minor π' π invariant' invariant
  exact ⟨he, congrArg (settledReturn E p S) he⟩

end
end MindFormal.A678NativeRoles
