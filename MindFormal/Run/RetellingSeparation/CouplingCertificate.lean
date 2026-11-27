import MindFormal.Run.RetellingSeparation.CoupledPermutation
set_option linter.style.header false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set ContentPermutation
variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The primitive permutation checks are packaged so concrete instances can
check each field independently, without repeatedly expanding a complete run. -/
structure PermutationCouplingCertificate (D E : PhysicalCouplingData H N n T Λ)
    (e : Fin N ≃ Fin N) : Prop where
  data : E.data = D.data
  start : E.start.val = state e D.start.val
  driver : ∀ t, E.driver t = state e (D.driver t)
  pause : E.pause = D.pause
  guards : ∀ c X i, E.guard c (physicalPermute e X) i = D.guard c X (e i)
  scores : ∀ c X i, E.score c (physicalPermute e X) i = D.score c X (e i)
  input : ∀ h k : ClockHistories N, (∀ c, historyPermuted e (h c).val (k c).val) →
    ∀ t ∈ Icc 0 H, ∀ i, E.world.input (k false).val t i = D.world.input (h false).val t (e i)
  reward : ∀ h k : ClockHistories N, (∀ c, historyPermuted e (h c).val (k c).val) →
    ∀ t ∈ Icc 0 H, D.data.reward (E.world.input (k false).val t) =
      D.data.reward (D.world.input (h false).val t)
  strict : ∀ c m t i, ((D.observe D.coupledPath c).search m).event = some (t, i) →
    ∀ j, j ≠ i → 0 ≤ D.guard c (D.coupledPath.IccExtend D.horizon_nonneg t) j →
      D.score c (D.coupledPath.IccExtend D.horizon_nonneg t) j <
        D.score c (D.coupledPath.IccExtend D.horizon_nonneg t) i

theorem coupled_permutation_certificate (D E : PhysicalCouplingData H N n T Λ)
    (e : Fin N ≃ Fin N) (h : PermutationCouplingCertificate D E e) :
    E.coupledPath = candidate D D.coupledHistory e :=
  coupled_permutation D E e h.data h.start h.driver h.pause h.guards h.scores
    h.input h.reward h.strict
end
end MindFormal.RetellingSeparation
