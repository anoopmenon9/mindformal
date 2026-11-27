import MindFormal.Example.A617Judgment.EpisodeActivity
import MindFormal.Tools.A617Judgment.EpisodeRowBounds
set_option linter.style.header false

/-! The complete native II row in NC1's neutral family. The value equation
and every value innovation remain installed; they do not enter this neutral
row because its drive and gain are value independent. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N : ℕ} (P : Parameters)

theorem relation_drift (z : MindState (Fin N) 1 Unit Unit)
    (u : Fin N → ℝ) (i j : Fin N) :
    assembledDrift (canonicalPresenceData (mind P).drift) u 0 z (.inl (i,j)) =
      P.m*(instantForce P.β u (mindActivity z) (fun k ↦ mindTrace z k ()) i j -
        (instantMatrix P.β (mindActivity z) (fun k ↦ mindTrace z k ()) i *ᵥ
          mindRelation z i) j) := by
  change ((1-P.β)*mindTrace z j ()*(u i+(1/8)*0-
      ∑ k, mindRelation z i k*mindActivity z k) +
    P.β*mindActivity z i*(mindTrace z j ()-mindRelation z i j))*P.m = _
  simp only [instantForce,instantMatrix,Matrix.mulVec,dotProduct,add_mul,ite_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_zero,add_zero]
  have hs : (∑ k, (1-P.β)*mindTrace z j ()*mindActivity z k*mindRelation z i k) =
      ((1-P.β)*mindTrace z j ())*∑ k, mindRelation z i k*mindActivity z k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hs]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

theorem native_relation_integral {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ s ∈ Icc 0 t, (G).pulse s = 0) (i j : Fin N) :
    mindRelation ((G).state t) i j =
      (∫ s in 0..t, P.m*(instantForce P.β ((G).input s)
        (mindActivity ((G).state s)) (fun k ↦ mindTrace ((G).state s) k ()) i j -
      (instantMatrix P.β (mindActivity ((G).state s))
        (fun k ↦ mindTrace ((G).state s) k ()) i *ᵥ
          mindRelation ((G).state s) i) j)) +
      (G).driver t.toNNReal (.inl (i,j)) := by
  have he := physicalGlobal_coordinate_equation (G) t ht (.inl (i,j))
  have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  rw [hstart] at he
  simp only [Pi.zero_apply,zero_add,add_zero] at he
  change mindRelation ((G).state t) i j = _ at he
  rw [he]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  dsimp only
  rw [hp s hs]
  exact relation_drift P _ _ i j

end
end MindFormal.A617Judgment.EpisodeFamily
