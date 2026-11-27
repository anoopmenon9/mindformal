import MindFormal.Tools.ReceiptTiming.Transport

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {I : Type*} [Fintype I]

def matrixApply (A : I → I → ℝ) (v : I → ℝ) (i : I) : ℝ := ∑ j, A i j*v j
def matrixCompose (A B : I → I → ℝ) (i j : I) : ℝ := ∑ k, A i k*B k j
def matrixIdentity (i j : I) : ℝ := if i=j then 1 else 0

theorem matrixApply_compose (A B : I → I → ℝ) (v : I → ℝ) :
    matrixApply (matrixCompose A B) v = matrixApply A (matrixApply B v) := by
  funext i
  unfold matrixApply matrixCompose
  simp_rw [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem matrixApply_identity (v : I → ℝ) : matrixApply matrixIdentity v = v := by
  ext i
  simp [matrixApply,matrixIdentity]

theorem matrixApply_add (A : I → I → ℝ) (v w : I → ℝ) :
    matrixApply A (v+w) = matrixApply A v+matrixApply A w := by
  ext i
  simp [matrixApply,mul_add,Finset.sum_add_distrib]

/-- The complete identity-response content transport at one kind/horizon.
Off-diagonal entries are retained. -/
def contentTransport (η τ : ℝ) (C C' : I → ℝ) (i j : I) : ℝ :=
  η*C i*(C' j-C j/τ)

theorem full_content_drift (η τ K : ℝ) (C C' v : I → ℝ) (i : I) :
    C i*η*(K+∑ j,(C' j-C j/τ)*v j) =
      η*C i*K+matrixApply (contentTransport η τ C C') v i := by
  unfold matrixApply contentTransport
  rw [mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

/-- W2.2's product calculation for a given fundamental matrix and its inverse.
The inverse obeys its local ODE; its terminal value is never placed inside
the original-innovation integral. All original sources are carried by `m`. -/
theorem inverse_transport {H : ℝ} (hH : 0 ≤ H)
    (V L : ℝ → I → I → ℝ) (v f m : ℝ → I → ℝ)
    (hV : ∀ i j, AbsolutelyContinuousOnInterval (fun t ↦ V t i j) 0 H)
    (hL : ∀ i j, ContinuousOn (fun t ↦ L t i j) (uIcc 0 H))
    (hv : ∀ i, ContinuousOn (fun t ↦ v t i) (uIcc 0 H))
    (hf : ∀ i, IntervalIntegrable (fun t ↦ f t i) volume 0 H)
    (hm : ∀ i, ContinuousOn (fun t ↦ m t i) (uIcc 0 H))
    (hdV : ∀ t ∈ Ioo 0 H, ∀ i j,
      deriv (fun s ↦ V s i j) t = -matrixCompose (V t) (L t) i j)
    (heq : ∀ t ∈ uIcc 0 H, ∀ i,
      v t i-v 0 i =
        (∫ s in (0:ℝ)..t,matrixApply (L s) (v s) i+f s i)+(m t i-m 0 i)) (i : I) :
    matrixApply (V H) (v H) i = matrixApply (V 0) (v 0) i+
      (∫ t in (0:ℝ)..H,matrixApply (V t) (f t) i)+
      ∑ j, transportedInnovation (fun t ↦ V t i j) (fun t ↦ m t j) H := by
  have hb (j : I) : IntervalIntegrable
      (fun t ↦ matrixApply (L t) (v t) j+f t j) volume 0 H := by
    apply IntervalIntegrable.add _ (hf j)
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_finsetSum _ fun k _ ↦ (hL j k).mul (hv k)
  have hi (j : I) := weighted_integral_equation (fun t ↦ V t i j) (fun t ↦ v t j)
    (fun t ↦ matrixApply (L t) (v t) j+f t j) (fun t ↦ m t j)
    (hV i j) (hb j) (hm j) (fun t ht ↦ heq t ht j)
  have hprod (j : I) : IntervalIntegrable
      (fun t ↦ V t i j*(matrixApply (L t) (v t) j+f t j)+
        deriv (fun s ↦ V s i j) t*v t j) volume 0 H :=
    ((hb j).continuousOn_mul (hV i j).continuousOn).add
      ((hV i j).intervalIntegrable_deriv.mul_continuousOn (hv j))
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ hi j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hs
  rw [← intervalIntegral.integral_finsetSum (fun j _ ↦ hprod j)] at hs
  have hcancel : (∫ t in (0:ℝ)..H,∑ j,
      (V t i j*(matrixApply (L t) (v t) j+f t j)+
        deriv (fun s ↦ V s i j) t*v t j)) =
      ∫ t in (0:ℝ)..H,matrixApply (V t) (f t) i := by
    apply intervalIntegral.integral_congr_Ioo_of_le hH
    intro t ht
    dsimp only
    simp_rw [hdV t ht,mul_add,Finset.sum_add_distrib,neg_mul,
      Finset.sum_neg_distrib]
    have hc := congrFun (matrixApply_compose (V t) (L t) (v t)) i
    change matrixApply (V t) (matrixApply (L t) (v t)) i+
      matrixApply (V t) (f t) i-matrixApply (matrixCompose (V t) (L t)) (v t) i = _
    rw [hc]
    ring
  rw [hcancel] at hs
  unfold matrixApply at hs ⊢
  linarith

/-- The terminal fundamental matrix is applied after both integrals.
The two-sided inverse law identifies the original value vector. -/
theorem matrix_transport (U V : I → I → ℝ) (v₀ vH forcing noise : I → ℝ)
    (hUV : matrixCompose U V = matrixIdentity)
    (hrep : matrixApply V vH = v₀+forcing+noise) :
    vH = matrixApply U (v₀+forcing+noise) := by
  rw [← hrep,← matrixApply_compose,hUV,matrixApply_identity]

end
end MindFormal.ReceiptTiming
