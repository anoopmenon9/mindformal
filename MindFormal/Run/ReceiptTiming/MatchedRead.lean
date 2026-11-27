import MindFormal.Run.ReceiptTiming.ActualRead
import MindFormal.Tools.ReceiptTiming.Criterion
import MindFormal.Tools.ReceiptTiming.WeightOperator

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Λ]
variable {d : MindDriftData C n T Λ} {H : ℝ≥0}

abbrev ReadSlot := Fin n × T

abbrev ReadMatrices (A : IIIHistory d H) :=
  ∀ p : ReadSlot (n:=n) (T:=T),FundamentalPair H (actualContentMatrix d A.state p.1 p.2)

def IIIHistory.fullRead (A : IIIHistory d H)
    (ell : ReadSlot (n:=n) (T:=T) → C → ℝ) : ℝ :=
  ∑ p,vectorRead (ell p) (contentValues A.state p.1 p.2 H)

def IIIHistory.fullEntering (A : IIIHistory d H) (F : ReadMatrices A)
    (ell : ReadSlot (n:=n) (T:=T) → C → ℝ) : ℝ :=
  ∑ p,A.entering p.1 p.2 (F p) (ell p)

def IIIHistory.fullNoise (A : IIIHistory d H) (F : ReadMatrices A)
    (ell : ReadSlot (n:=n) (T:=T) → C → ℝ) : ℝ :=
  ∑ p,A.transportedNoise p.1 p.2 (F p) (ell p)

def IIIHistory.kernel (A : IIIHistory d H) (F : ReadMatrices A)
    (ell : ReadSlot (n:=n) (T:=T) → C → ℝ) (p : ReadSlot (n:=n) (T:=T)) : ℝ → ℝ :=
  rewardKernel (F p) (d.η p.1) A.presences (ell p)

def IIIHistory.contribution (A : IIIHistory d H) (F : ReadMatrices A)
    (ell : ReadSlot (n:=n) (T:=T) → C → ℝ) (p : ReadSlot (n:=n) (T:=T)) : ℝ :=
  ∫ t in (0:ℝ)..H,A.kernel F ell p t*d.reward (A.input t) p.1

/-- The complete fixed read keeps separate signed kernels for every kind
and horizon. In particular cost retains its own eta and its negative read. -/
theorem IIIHistory.full_read_representation (A : IIIHistory d H)
    (hd : PhysicalCoefficientRegularity d) (hid : ∀ r,d.response r=r)
    (hf : ∀ kind i,IntervalIntegrable
      (fun t ↦ actualContentForcing d A.input A.state kind t i) volume 0 H)
    (F : ReadMatrices A) (ell : ReadSlot (n:=n) (T:=T) → C → ℝ) :
    A.fullRead ell=A.fullEntering F ell+
      (∑ p,A.contribution F ell p)+A.fullNoise F ell := by
  unfold IIIHistory.fullRead IIIHistory.fullEntering IIIHistory.fullNoise
  have he (p : ReadSlot (n:=n) (T:=T)) :=
    A.read_representation hd hid p.1 p.2 (hf p.1) (F p) (ell p)
  simp only [ReadRepresentation] at he
  simp_rw [he]
  simp only [Finset.sum_add_distrib,IIIHistory.contribution,IIIHistory.kernel]

/-- Matching is imposed on the transported entering term, original noise,
the actual reward kernel and every other signed kind/horizon contribution.
These are additional conditions on actual continuations, not consequences
of equal reward totals or shared raw Brownian paths. -/
structure MatchedReads (A B : IIIHistory d H) (FA : ReadMatrices A) (FB : ReadMatrices B)
    (ell : ReadSlot (n:=n) (T:=T) → C → ℝ) (reward : ReadSlot (n:=n) (T:=T))
    (w : ℝ → ℝ) : Prop where
  entering : A.fullEntering FA ell=B.fullEntering FB ell
  noise : A.fullNoise FA ell=B.fullNoise FB ell
  kernelA : EqOn (A.kernel FA ell reward) w (Icc 0 (H:ℝ))
  kernelB : EqOn (B.kernel FB ell reward) w (Icc 0 (H:ℝ))
  otherKernels : ∀ p,p≠reward → EqOn (A.kernel FA ell p) (B.kernel FB ell p) (Icc 0 (H:ℝ))
  otherDeliveries : ∀ p,p≠reward → EqOn
    (fun t ↦ d.reward (A.input t) p.1) (fun t ↦ d.reward (B.input t) p.1) (Icc 0 (H:ℝ))

/-- W2.3's scalar difference is derived from the complete actual read.
Other kinds, including the signed cost kernel, remain explicitly matched. -/
theorem matched_read_difference (A B : IIIHistory d H)
    (hd : PhysicalCoefficientRegularity d) (hid : ∀ r,d.response r=r)
    (hfA : ∀ kind i,IntervalIntegrable
      (fun t ↦ actualContentForcing d A.input A.state kind t i) volume 0 H)
    (hfB : ∀ kind i,IntervalIntegrable
      (fun t ↦ actualContentForcing d B.input B.state kind t i) volume 0 H)
    (FA : ReadMatrices A) (FB : ReadMatrices B)
    (ell : ReadSlot (n:=n) (T:=T) → C → ℝ) (reward : ReadSlot (n:=n) (T:=T))
    (w : ℝ → ℝ) (hw : AbsolutelyContinuousOnInterval w 0 H)
    (hKA : IntervalIntegrable (fun t ↦ d.reward (A.input t) reward.1) volume 0 H)
    (hKB : IntervalIntegrable (fun t ↦ d.reward (B.input t) reward.1) volume 0 H)
    (hm : MatchedReads A B FA FB ell reward w) :
    B.fullRead ell-A.fullRead ell=
      ∫ t in (0:ℝ)..H,w t*(d.reward (B.input t) reward.1-d.reward (A.input t) reward.1) := by
  have hdiff (p : ReadSlot (n:=n) (T:=T)) :
      B.contribution FB ell p-A.contribution FA ell p=
      if p=reward then
        (∫ t in (0:ℝ)..H,w t*(d.reward (B.input t) reward.1-d.reward (A.input t) reward.1))
      else 0 := by
    by_cases hp : p=reward
    · subst p
      rw [ite_eq_left rfl]
      have ha : A.contribution FA ell reward=
          ∫ t in (0:ℝ)..H,w t*d.reward (A.input t) reward.1 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le H.coe_nonneg] at ht
        dsimp only
        rw [hm.kernelA ht]
      have hb : B.contribution FB ell reward=
          ∫ t in (0:ℝ)..H,w t*d.reward (B.input t) reward.1 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le H.coe_nonneg] at ht
        dsimp only
        rw [hm.kernelB ht]
      rw [ha,hb,← intervalIntegral.integral_sub
        (hKB.continuousOn_mul hw.continuousOn) (hKA.continuousOn_mul hw.continuousOn)]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    · rw [ite_eq_right hp,sub_eq_zero]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le H.coe_nonneg] at ht
      dsimp only
      rw [hm.otherKernels p hp ht]
      exact congrArg (fun r ↦ B.kernel FB ell p t*r) (hm.otherDeliveries p hp ht).symm
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _ ↦ hdiff p)
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hsum
  rw [A.full_read_representation hd hid hfA FA ell,
    B.full_read_representation hd hid hfB FB ell,hm.entering,hm.noise]
  linarith

end
end MindFormal.ReceiptTiming
