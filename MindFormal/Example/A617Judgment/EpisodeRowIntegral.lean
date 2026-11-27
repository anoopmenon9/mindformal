import MindFormal.Example.A617Judgment.EpisodeWriter
import MindFormal.Tools.A617Judgment.EpisodeCoefficientIntegrals
set_option linter.style.header false

/-! Vector form of the actual zero-start native relation equation during
training. Only the presented input and quiet-pulse hypotheses are used. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

theorem native_row_integral {t U : ℝ} (ht : 0 ≤ t)
    (world : ℝ → Fin N)
    (hin : ∀ s ∈ Icc 0 t, (G).input s = Pi.single (world s) U)
    (hp : ∀ s ∈ Icc 0 t, (G).pulse s = 0)
    (hi : IntervalIntegrable (fun s ↦
      instantForce P.β (fun k ↦ portSignal U world k s) (mindActivity ((G).state s))
        (fun k ↦ mindTrace ((G).state s) k ()) -
      fun i j ↦ (instantMatrix P.β (mindActivity ((G).state s))
        (fun k ↦ mindTrace ((G).state s) k ()) i *ᵥ
          mindRelation ((G).state s) i) j) volume 0 t) (i : Fin N) :
    mindRelation ((G).state t) i =
      P.m • (∫ s in 0..t,
        instantForce P.β (fun k ↦ portSignal U world k s) (mindActivity ((G).state s))
          (fun k ↦ mindTrace ((G).state s) k ()) i -
        instantMatrix P.β (mindActivity ((G).state s))
          (fun k ↦ mindTrace ((G).state s) k ()) i *ᵥ mindRelation ((G).state s) i) +
      fun j ↦ (G).driver t.toNNReal (.inl (i,j)) := by
  have hii : IntervalIntegrable (fun s ↦
      instantForce P.β (fun k ↦ portSignal U world k s) (mindActivity ((G).state s))
        (fun k ↦ mindTrace ((G).state s) k ()) i -
      instantMatrix P.β (mindActivity ((G).state s))
        (fun k ↦ mindTrace ((G).state s) k ()) i *ᵥ mindRelation ((G).state s) i) volume 0 t :=
    ⟨hi.1.eval i,hi.2.eval i⟩
  ext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,intervalIntegral_eval hii]
  rw [← intervalIntegral.integral_const_mul]
  rw [native_relation_integral P B hB H W ω ht hp i j]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  dsimp only
  rw [hin s hs]
  have hu : (Pi.single (world s) U : Fin N → ℝ) = fun k ↦ portSignal U world k s := by
    funext k
    by_cases hk : world s=k
    · subst k
      simp [portSignal]
    · simp [portSignal,hk]
  rw [hu]
  rfl

end
end MindFormal.A617Judgment.EpisodeFamily
