import MindFormal.Example.A617Judgment.SupportNativeWriters
import MindFormal.Tools.A617Judgment.SupportAffineIdentity
import MindFormal.Tools.A617Judgment.EpisodeCoefficientIntegrals
import MindFormal.Run.ActualWriting
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory Episodes
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] {P : Parameters d}

omit [NeZero d]

theorem requested_eq (s : Fin d) (i : Port d) :
    requested s i=if i=optionPort s then 1 else 0 := by
  have he : i.val=s.val ↔ i=optionPort s := ⟨fun h ↦ Fin.ext h,fun h ↦ congrArg Fin.val h⟩
  simp only [requested,he]

namespace Curriculum
variable (D : Curriculum P)

theorem base_input (s : Fin d) :
    (fun i ↦ D.U*requested s i)=Pi.single (optionPort s) D.U := by
  funext i
  rw [requested_eq]
  by_cases hi : i=optionPort s
  · subst i; simp
  · simp [hi]

theorem level_bounds (s : Fin d) (i : Port d) :
    (0 ≤ D.level s i ∧ D.level s i ≤ D.U+2*P.dp*D.Y0) ∧
    (0 ≤ D.U*requested s i ∧ D.U*requested s i ≤ D.U) ∧
    (0 ≤ D.level s i-D.U*requested s i ∧
      D.level s i-D.U*requested s i ≤ 2*P.dp*D.Y0) := by
  have hs (b : Fin 2) : 0 ≤ (Pi.single (primaryPort d b) (P.dp*D.reward b s) : Port d → ℝ) i ∧
      (Pi.single (primaryPort d b) (P.dp*D.reward b s) : Port d → ℝ) i ≤ P.dp*D.Y0 := by
    by_cases hi : i=primaryPort d b
    · simp only [Pi.single_apply,hi,ite_true]
      exact ⟨mul_nonneg P.dp_pos.le (D.reward_nonneg b s),
        mul_le_mul_of_nonneg_left (D.reward_le b s) P.dp_pos.le⟩
    · simp only [Pi.single_apply,hi,ite_false]
      exact ⟨le_rfl,mul_nonneg P.dp_pos.le D.Y0_pos.le⟩
  have hb : 0 ≤ D.U*requested s i ∧ D.U*requested s i ≤ D.U := by
    rw [requested_eq]
    split_ifs
    · simpa only [mul_one] using And.intro D.U_pos.le (le_rfl : D.U ≤ D.U)
    · simpa only [mul_zero] using And.intro (le_rfl : (0 : ℝ) ≤ 0) D.U_pos.le
  have he : D.level s i=D.U*requested s i+
      (Pi.single (primaryPort d 0) (P.dp*D.reward 0 s) : Port d → ℝ) i+
      (Pi.single (primaryPort d 1) (P.dp*D.reward 1 s) : Port d → ℝ) i := by
    rw [show D.U*requested s i=(Pi.single (optionPort s) D.U : Port d → ℝ) i from
      congrFun (D.base_input s) i]
    rfl
  rw [he]
  exact ⟨⟨by linarith [(hs 0).1,(hs 1).1],by linarith [(hs 0).2,(hs 1).2]⟩,
    hb,⟨by linarith [(hs 0).1,(hs 1).1],by linarith [(hs 0).2,(hs 1).2]⟩⟩
end Curriculum

def slowDrift (G : PhysicalGlobalData (d + 3) 2 Unit Unit) (t : ℝ) : Slow d → ℝ :=
  fun c ↦ assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (slowCoordinate c)

theorem slowPath_continuous (G : PhysicalGlobalData (d + 3) 2 Unit Unit) :
    Continuous (fun t ↦ slowState (G.state t)) := by
  apply continuous_pi
  intro c
  simp only [slowState_apply]
  exact (continuous_apply _).comp G.state.continuous

theorem slowDrift_integrable (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable (slowDrift G) volume 0 T := by
  apply intervalIntegrable_of_eval
  intro c
  exact physicalGlobal_drift_coordinate_integrable G (slowCoordinate c) le_rfl hT

namespace Parameters
variable (P : Parameters d)

def slowParameters (D : Curriculum P) : SlowParameters :=
  ⟨P.β,P.m,P.η,P.τ,P.rate,P.ε,D.U⟩

theorem native_slow_writer (D : Curriculum P) (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData P.mind.drift) (t : ℝ) (s : Fin d)
    (hin : G.input t = D.level s) (hp : G.pulse t = 0) :
    slowDrift G t=(P.slowParameters D).writer P.Ls (fun b ↦ D.reward b s)
      (D.level s) (mindActivity (G.state t)) (fun j ↦ mindTrace (G.state t) j ())
      (slowState (G.state t)) := by
  funext c
  unfold slowDrift
  rw [hdata,hin,hp]
  rcases c with ⟨i,j⟩|⟨i,b⟩
  · exact P.native_II _ _ i j
  · exact P.native_III D s (G.state t) (G.realPath t).property i b

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld P.mind B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (P.experimentWorld B hB H W) ω

theorem native_slow_integral {t : ℝ} (ht : 0 ≤ t) :
    slowState ((G).state t)=(∫ s in 0..t,slowDrift (G) s)+
      fun c ↦ (G).driver t.toNNReal (slowCoordinate c) := by
  have hstart : (G).state 0=0 := by rw [physicalGlobal_state_zero]; rfl
  funext c
  rw [Pi.add_apply,intervalIntegral_eval (slowDrift_integrable (G) ht),slowState_apply]
  have he := StateExperiment.support_history_equation (P.experimentWorld B hB H W) ω t ht
    (slowCoordinate c)
  dsimp only at he
  rw [hstart] at he
  rcases c with ⟨i,j⟩|⟨i,b⟩ <;>
    simpa only [slowCoordinate,Pi.zero_apply,zero_add,add_zero,slowDrift] using he

end Parameters
end
end MindFormal.A617Judgment.SupportLearning
