import MindFormal.Tools.A695GamesRoles.Prediction

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory
open scoped BigOperators

def binaryReturn {R : Type*} (reply : Set R) (reward cost : ℝ) (r : R) : ℝ :=
  (reward+cost)*reply.indicator (fun _ ↦ (1:ℝ)) r-cost

theorem binaryReturn_integral {R : Type*} [MeasurableSpace R]
    (ν : Measure R) [IsProbabilityMeasure ν] {reply : Set R} (hr : MeasurableSet reply)
    (reward cost : ℝ) :
    (∫ r, binaryReturn reply reward cost r ∂ν)=(reward+cost)*ν.real reply-cost := by
  unfold binaryReturn
  rw [integral_sub (((integrable_const (1:ℝ)).indicator hr).const_mul _) (integrable_const _),
    integral_const_mul]
  have hi : (∫ r, reply.indicator (fun _ ↦ (1:ℝ)) r ∂ν)=ν.real reply := by
    simpa using integral_indicator_const (μ := ν) (1:ℝ) hr
  rw [hi]
  simp only [integral_const,probReal_univ,one_smul]

def finiteReturn {R : Type*} (reply : ℕ → Set R) (reward cost : ℝ) (N : ℕ) (r : R) : ℝ :=
  ∑ j ∈ Finset.range N, binaryReturn (reply j) reward cost r

theorem finiteReturn_integrable {R : Type*} [MeasurableSpace R]
    (ν : Measure R) [IsProbabilityMeasure ν] (reply : ℕ → Set R)
    (hr : ∀ j, MeasurableSet (reply j)) (reward cost : ℝ) (N : ℕ) :
    Integrable (finiteReturn reply reward cost N) ν := by
  apply integrable_finsetSum
  intro j _
  exact (((integrable_const (1:ℝ)).indicator (hr j)).const_mul _).sub (integrable_const _)

theorem finiteReturn_integral {R : Type*} [MeasurableSpace R]
    (ν : Measure R) [IsProbabilityMeasure ν] (reply : ℕ → Set R)
    (hr : ∀ j, MeasurableSet (reply j)) (reward cost : ℝ) (N : ℕ) :
    (∫ r, finiteReturn reply reward cost N r ∂ν)=
      (reward+cost)*(∑ j ∈ Finset.range N,ν.real (reply j))-(N:ℝ)*cost := by
  have hi (j : ℕ) : Integrable (binaryReturn (reply j) reward cost) ν :=
    (((integrable_const (1:ℝ)).indicator (hr j)).const_mul _).sub (integrable_const _)
  unfold finiteReturn
  rw [integral_finsetSum _ (fun j _ ↦ hi j)]
  simp_rw [binaryReturn_integral ν (hr _) reward cost]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp

theorem fixed_response_control {R : Type*} [MeasurableSpace R]
    (ν : Measure R) [IsProbabilityMeasure ν] (reply : ℕ → Set R)
    (hr : ∀ j, MeasurableSet (reply j)) (reward cost safe p0 training : ℝ) (N : ℕ)
    (fixed : ∀ j < N, ν.real (reply j)=p0) :
    ((∫ r, finiteReturn reply reward cost N r ∂ν)+training)-
      ((N:ℝ)*safe+training) = (N:ℝ)*payoffGap reward cost safe p0 := by
  rw [finiteReturn_integral ν reply hr]
  have hs : (∑ j ∈ Finset.range N,ν.real (reply j))=(N:ℝ)*p0 := by
    simp only [Finset.sum_congr rfl (fun j hj ↦ fixed j (Finset.mem_range.mp hj)),
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [hs]
  unfold payoffGap
  ring

theorem no_static_gain {C : Type*} [Fintype C]
    (weight score : C → ℝ) (best : C)
    (hw : ∀ c, 0 ≤ weight c) (ht : ∑ c, weight c=1)
    (optimal : ∀ c, score c ≤ score best) :
    (∑ c, weight c*score c) ≤ score best := by
  calc
    _ ≤ ∑ c, weight c*score best := Finset.sum_le_sum (fun c _ ↦
      mul_le_mul_of_nonneg_left (optimal c) (hw c))
    _ = score best := by rw [← Finset.sum_mul,ht,one_mul]

end
end MindFormal.A695GamesRoles
