import MindFormal.Tools.KernelPoisson

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A678NativeRoles.FinitePerformance
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {X : Type*} [MeasurableSpace X]

/-- A bounded measurable read. Its bound is on the scoring functional,
not on any coordinate of the physical state. -/
structure Read (X : Type*) [MeasurableSpace X] where
  fn : X → ℝ
  measurable : Measurable fn
  bound : ℝ
  nonneg : 0 ≤ bound
  norm_le : ∀ x, ‖fn x‖ ≤ bound

instance : CoeFun (Read X) (fun _ ↦ X → ℝ) := ⟨Read.fn⟩

def zero : Read X := ⟨fun _ ↦ 0, measurable_const, 0, le_rfl, fun _ ↦ by simp⟩

def add (f g : Read X) : Read X where
  fn x := f x + g x
  measurable := f.measurable.add g.measurable
  bound := f.bound + g.bound
  nonneg := add_nonneg f.nonneg g.nonneg
  norm_le x := (norm_add_le _ _).trans (add_le_add (f.norm_le x) (g.norm_le x))

def row (P : Kernel X X) [IsMarkovKernel P] (f : Read X) : Read X where
  fn x := ∫ y, f y ∂P x
  measurable := f.measurable.stronglyMeasurable.integral_kernel.measurable
  bound := f.bound
  nonneg := f.nonneg
  norm_le x := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := P x) (Filter.Eventually.of_forall f.norm_le)

theorem Read.integrable (f : Read X) (ζ : Measure X) [IsProbabilityMeasure ζ] :
    Integrable f ζ := MinorizedInvariant.bounded_integrable ζ f.measurable f.norm_le

/-- Backward values are computed, including the zero-horizon value. -/
def backward (P : ℕ → Kernel X X) [∀ j, IsMarkovKernel (P j)]
    (g : ℕ → Read X) : ℕ → ℕ → Read X
  | 0, _ => zero
  | k + 1, j => add (g j) (row (P j) (backward P g k (j + 1)))

def value (P : ℕ → Kernel X X) [∀ j, IsMarkovKernel (P j)]
    (g : ℕ → Read X) (N j : ℕ) : Read X := backward P g (N - j) j

theorem value_terminal (P : ℕ → Kernel X X) [∀ j, IsMarkovKernel (P j)]
    (g : ℕ → Read X) (N : ℕ) (x : X) : value P g N N x = 0 := by
  simp [value, backward, zero]

theorem value_step (P : ℕ → Kernel X X) [∀ j, IsMarkovKernel (P j)]
    (g : ℕ → Read X) {N j : ℕ} (hj : j < N) (x : X) :
    value P g N j x = g j x + ∫ y, value P g N (j + 1) y ∂P j x := by
  have h : N - j = (N - (j + 1)) + 1 := by omega
  change backward P g (N - j) j x = _
  rw [h]
  rfl

def total (ζ : ℕ → Measure X) (g : ℕ → Read X) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, ∫ x, g j x ∂ζ j

/-- Forward propagation uses a single continuing kernel family. Initial
preparation is a measure, never a persistent parameter in the kernel. -/
def propagate (P : ℕ → Kernel X X) (ζ : Measure X) : ℕ → Measure X
  | 0 => ζ
  | j + 1 => P j ∘ₘ propagate P ζ j

instance propagate_probability (P : ℕ → Kernel X X) [∀ j, IsMarkovKernel (P j)]
    (ζ : Measure X) [IsProbabilityMeasure ζ] (j : ℕ) :
    IsProbabilityMeasure (propagate P ζ j) := by
  induction j with
  | zero => exact ‹IsProbabilityMeasure ζ›
  | succ j ih =>
    let := ih
    change IsProbabilityMeasure (P j ∘ₘ propagate P ζ j)
    infer_instance

def correction (P Q : ℕ → Kernel X X)
    [∀ j, IsMarkovKernel (P j)] [∀ j, IsMarkovKernel (Q j)]
    (g h : ℕ → Read X) (N j : ℕ) (x : X) : ℝ :=
  h j x - g j x +
    ((∫ y, value P g N (j + 1) y ∂Q j x) -
      (∫ y, value P g N (j + 1) y ∂P j x))

private theorem sum_increment (a : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (a (j + 1) - a j)) = a N - a 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- Telescoping against the actual forward laws. No stationarity,
homogeneity, positive horizon or positive free mass is used. -/
theorem telescoping (P Q : ℕ → Kernel X X)
    [∀ j, IsMarkovKernel (P j)] [∀ j, IsMarkovKernel (Q j)]
    (g h : ℕ → Read X) (ζ : ℕ → Measure X)
    [∀ j, IsProbabilityMeasure (ζ j)] (N : ℕ)
    (forward : ∀ j < N, Q j ∘ₘ ζ j = ζ (j + 1)) :
    (∑ j ∈ Finset.range N, ∫ x, correction P Q g h N j x ∂ζ j) =
      total ζ h N - ∫ x, value P g N 0 x ∂ζ 0 := by
  let a := fun j ↦ ∫ x, value P g N j x ∂ζ j
  have step (j : ℕ) (hj : j ∈ Finset.range N) :
      (∫ x, correction P Q g h N j x ∂ζ j) =
        (∫ x, h j x ∂ζ j) + (a (j + 1) - a j) := by
    have hjN := Finset.mem_range.mp hj
    have hp : Integrable (fun x ↦ ∫ y, value P g N (j+1) y ∂P j x) (ζ j) :=
      (row (P j) (value P g N (j+1))).integrable _
    have hq : Integrable (fun x ↦ ∫ y, value P g N (j+1) y ∂Q j x) (ζ j) :=
      (row (Q j) (value P g N (j+1))).integrable _
    have hv : (fun x ↦ value P g N j x) =
        fun x ↦ g j x + ∫ y, value P g N (j + 1) y ∂P j x :=
      funext (value_step P g hjN)
    have ha : a j = (∫ x, g j x ∂ζ j) +
        ∫ x, (∫ y, value P g N (j + 1) y ∂P j x) ∂ζ j := by
      dsimp only [a]
      rw [hv]
      exact integral_add ((g j).integrable _) hp
    have hn : a (j + 1) =
        ∫ x, (∫ y, value P g N (j + 1) y ∂Q j x) ∂ζ j := by
      dsimp only [a]
      rw [← forward j hjN]
      exact KernelPoisson.integral_comp (Q j) (ζ j)
        (value P g N (j+1)).measurable (value P g N (j+1)).norm_le
    unfold correction
    have hadd := integral_add (((h j).integrable (ζ j)).sub ((g j).integrable _))
      (hq.sub hp)
    have hsub := integral_sub ((h j).integrable (ζ j)) ((g j).integrable _)
    have hrows := integral_sub hq hp
    simp only [Pi.sub_apply] at hadd hsub hrows
    rw [hadd, hsub, hrows]
    change _ = _ + (a (j+1) - a j)
    rw [ha, hn]
    ring
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, sum_increment]
  have ht : a N = 0 := by simp [a, value_terminal]
  rw [ht]
  change total ζ h N + (0 - a 0) = total ζ h N - a 0
  ring

/-- MY1.2, with the complete initial-law term and both direct and future
corrections. The reference backward recurrence is a construction. -/
theorem difference (P Q : ℕ → Kernel X X)
    [∀ j, IsMarkovKernel (P j)] [∀ j, IsMarkovKernel (Q j)]
    (g h : ℕ → Read X) (ζC ζL : ℕ → Measure X)
    [∀ j, IsProbabilityMeasure (ζC j)] [∀ j, IsProbabilityMeasure (ζL j)]
    (N : ℕ) (forwardC : ∀ j < N, P j ∘ₘ ζC j = ζC (j+1))
    (forwardL : ∀ j < N, Q j ∘ₘ ζL j = ζL (j+1)) :
    total ζL h N - total ζC g N =
      ((∫ x, value P g N 0 x ∂ζL 0) - (∫ x, value P g N 0 x ∂ζC 0)) +
      ∑ j ∈ Finset.range N, ∫ x, correction P Q g h N j x ∂ζL j := by
  have hc := telescoping P P g g ζC N forwardC
  have hl := telescoping P Q g h ζL N forwardL
  have hz : (∑ j ∈ Finset.range N, ∫ x, correction P P g g N j x ∂ζC j) = 0 := by
    simp [correction]
  rw [hz] at hc
  linarith

/-- With one continuing kernel and scoring rule, acquisition affects only
the initial-law term. The future effect remains inside the backward value. -/
theorem common_rule (P : ℕ → Kernel X X) [∀ j, IsMarkovKernel (P j)]
    (g : ℕ → Read X) (ζC ζL : ℕ → Measure X)
    [∀ j, IsProbabilityMeasure (ζC j)] [∀ j, IsProbabilityMeasure (ζL j)]
    (N : ℕ) (forwardC : ∀ j < N, P j ∘ₘ ζC j = ζC (j+1))
    (forwardL : ∀ j < N, P j ∘ₘ ζL j = ζL (j+1)) :
    total ζL g N - total ζC g N =
      (∫ x, value P g N 0 x ∂ζL 0) - (∫ x, value P g N 0 x ∂ζC 0) := by
  simpa [correction] using difference P P g g ζC ζL N forwardC forwardL

end
end MindFormal.A678NativeRoles.FinitePerformance
