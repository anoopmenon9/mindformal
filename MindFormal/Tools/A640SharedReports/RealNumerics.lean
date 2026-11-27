import MindFormal.Tools.A640SharedReports.Binomial
import MindFormal.Tools.A640SharedReports.Numerics
import MindFormal.Tools.A640SharedReports.GroupChannel

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open scoped BigOperators

theorem likelihood_cast (ρ:ℚ) (m j:ℕ) :
    (countPlusQ ρ m j:ℝ)=likelihoodPlus (ρ:ℝ) m j ∧
    (countMinusQ ρ m j:ℝ)=likelihoodMinus (ρ:ℝ) m j := by
  constructor <;> simp [countPlusQ,countMinusQ,likelihoodPlus,likelihoodMinus]

theorem variance_cast (ρ:ℚ) (m:ℕ) :
    (varianceQ ρ m:ℝ)=binomialVariance (ρ:ℝ) m := by
  simp only [varianceQ,binomialVariance,Rat.cast_sum,Rat.cast_div,Rat.cast_mul,
    Rat.cast_ofNat,Rat.cast_add,(likelihood_cast ρ m _).1,(likelihood_cast ρ m _).2]

def conjunctionRisk (N k:ℕ) : ℝ :=
  missingRisk (1/4) (1/4) (1/4) (binomialVariance (1/10) k) (binomialVariance (1/10) (N-k))

theorem conjunction_cast (N k:ℕ) :
    (conjunctionRiskQ N k:ℝ)=conjunctionRisk N k := by
  simp only [conjunctionRiskQ,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sub,
    Rat.cast_add,variance_cast,Rat.cast_one,conjunctionRisk,missingRisk]
  ring

def RealGroupTable (N:ℕ) (minimizers:Finset ℕ) (mixed uniform:ℕ) : Prop :=
  (∀ k:Fin (N+1),
    (∀ j:Fin (N+1),conjunctionRisk N k ≤ conjunctionRisk N j) ↔ k.val∈minimizers) ∧
  (∀ k∈minimizers,|conjunctionRisk N k-(mixed:ℝ)/1000000| ≤ 1/2000000) ∧
  |conjunctionRisk N 0-(uniform:ℝ)/1000000| ≤ 1/2000000

theorem table_cast {N:ℕ} {mins:Finset ℕ} {mixed uniform:ℕ} (h:GroupTable N mins mixed uniform) :
    RealGroupTable N mins mixed uniform := by
  refine ⟨?_,?_,?_⟩
  · intro k
    have he: (∀ j:Fin (N+1),conjunctionRisk N k ≤ conjunctionRisk N j) ↔
        (∀ j:Fin (N+1),conjunctionRiskQ N k ≤ conjunctionRiskQ N j) := by
      simp_rw [← conjunction_cast, Rat.cast_le]
    exact he.trans (h.1 k)
  · intro k hk
    have hh:=h.2.1 k hk
    unfold roundedWithin at hh
    have hc:=Rat.cast_le (K:=ℝ) (p:=|conjunctionRiskQ N k-(mixed:ℚ)/1000000|) (q:=(1/2000000))
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,
      Rat.cast_ofNat,Rat.cast_one,conjunction_cast] using hc.mpr hh
  · have hh:=h.2.2
    unfold roundedWithin at hh
    have hc:=Rat.cast_le (K:=ℝ) (p:=|conjunctionRiskQ N 0-(uniform:ℚ)/1000000|) (q:=(1/2000000))
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,
      Rat.cast_ofNat,Rat.cast_one,conjunction_cast] using hc.mpr hh

theorem conjunction_is_channel_risk (N k:ℕ) :
    let w:=fun i:Fin (k+1) ↦ countMass (1/10) k i
    let z:=fun j:Fin (N-k+1) ↦ countMass (1/10) (N-k) j
    let u:=fun i:Fin (k+1) ↦ countPosterior (1/10) k i
    let v:=fun j:Fin (N-k+1) ↦ countPosterior (1/10) (N-k) j
    finiteRisk w z u v (1/4) (1/4) (1/4) (1/4)
      (fun i j ↦ posteriorTask (1/4) (1/4) (1/4) (1/4) (u i) (v j))=
      conjunctionRisk N k := by
  dsimp only
  rw [group_channel_projection (by norm_num : (1/10:ℝ)∈Set.Icc 0 1)
    (by norm_num : (1/10:ℝ)∈Set.Icc 0 1)]
  simp [finiteExecution,conjunctionRisk]

end
end MindFormal.A640SharedReports
