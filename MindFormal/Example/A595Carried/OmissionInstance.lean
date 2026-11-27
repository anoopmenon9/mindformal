import MindFormal.Example.Coholding.Primitives
import MindFormal.Run.A595Carried.NativeReference

set_option linter.style.header false
set_option linter.style.longLine false

/-! RC1 paragraph 5's neutral family, used by RC5. The acquired relations
are not data: every complete history below starts from the zero state.
Values, both writers and all original nontrace innovations are retained. -/
namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord (N : ℕ) := CoordinateIndex (Fin N) 1 Unit Unit
abbrev Sources (N : ℕ) := CoholdingExample.Sources N
abbrev State (N : ℕ) := MindState (Fin N) 1 Unit Unit

structure Parameters where
  m : ℝ
  β : ℝ
  α : ℝ
  m_pos : 0 < m
  m_lt_one : m < 1
  β_pos : 0 < β
  β_lt_one : β < 1
  α_nonneg : 0 ≤ α

def base : CoholdingExample.Parameters :=
  ⟨1,1,1,by norm_num,by norm_num,by norm_num⟩

def activity (P : Parameters) : ActivityParameters where
  ν := 1
  σ := 1
  g := P.m^2
  ν_pos := by norm_num
  σ_pos := by norm_num
  g_pos := sq_pos_of_pos P.m_pos
  g_lt_one := by nlinarith [P.m_pos,P.m_lt_one]

def mind (N : ℕ) (P : Parameters) (ε : ℝ) :
    EquationInstance N 1 Unit Unit (Sources N) :=
  let I := CoholdingExample.mind N base ε
  {I with
    activity := activity P
    β := P.β
    drive := fun u q _ ↦ u+q
    gain := fun _ ↦ P.m
    reads := {I.reads with awarenessBar := P.α}}

theorem admission (N : ℕ) (P : Parameters) {ε : ℝ} (hε : 0 < ε) :
    InstanceAdmission (mind N P ε) := by
  have A := CoholdingExample.admission N base hε
  have hd : LocallyLipschitz
      (fun z : ℝ × ℝ × (Fin 1 → Unit → ℝ) ↦ z.1+z.2.1) :=
    LipschitzWith.prod_fst.locallyLipschitz.add
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hq (q : ℝ) (hq : q∈({0,1}:Set ℝ)) : 0 ≤ q ∧ q ≤ 1 := by
    rcases hq with rfl | hq <;> simp_all
  refine {A with
    binding_positive := P.β_pos
    binding_lt_one := P.β_lt_one
    awareness_nonnegative := P.α_nonneg
    regular := {A.regular with
      drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz
        (LipschitzWith.prod_fst.locallyLipschitz.add (LocallyLipschitz.const q)) _
      gain := lipschitzOnBalls_of_locallyLipschitz (LocallyLipschitz.const P.m) _
      beta_nonnegative := P.β_pos.le
      beta_le_one := P.β_lt_one.le
      drive_growth := ⟨2,by norm_num,fun u hu q hqr v ↦ ?_⟩
      gain_bound := ⟨P.m,P.m_pos.le,fun _ _ ↦ le_of_eq (abs_of_pos P.m_pos)⟩}
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz hd _
    drive_nonnegative := fun u hu q hqr _ ↦ add_nonneg hu (hq q hqr).1
    drive_input_monotone := fun _ _ _ _ _ _ _ huw ↦ by dsimp [mind]; linarith
    drive_attended := fun _ _ _ ↦ by dsimp [mind]; linarith
    drive_magnitude_monotone := fun _ _ _ _ _ _ _ ↦ le_rfl
    drive_magnitude_bounded := fun u hu q hqr _ _ _ ↦
      ⟨u+1,fun _ ↦ by
        change |u+q| ≤ u+1
        rw [abs_of_nonneg (add_nonneg hu (hq q hqr).1)]
        linarith [(hq q hqr).2]⟩
    drive_zero := fun _ ↦ by simp [mind]
    gain_positive := fun _ _ ↦ P.m_pos
    gain_monotone := fun _ _ _ _ _ ↦ le_rfl}
  change |u+q| ≤ 2*(1+u+‖v‖)
  rw [abs_of_nonneg (add_nonneg hu (hq q hqr).1)]
  linarith [(hq q hqr).2,norm_nonneg v]

def constantNoise (N : ℕ) (P : Parameters) (ε : ℝ) :
    ConstantInstanceNoise (mind N P ε) :=
  ⟨(CoholdingExample.constantNoise N base ε).matrix,fun _ ↦ rfl⟩

def start (N : ℕ) : PhysicalState N 1 Unit Unit := CoholdingExample.start N

theorem start_zero (N : ℕ) : (start N).val=0 := rfl

theorem coefficients (N : ℕ) (P : Parameters) (ε : ℝ) :
    (mind N P ε).drift.activity.ν=1 ∧
    (mind N P ε).drift.activity.σ=1 ∧
    (mind N P ε).drift.activity.g=P.m^2 ∧
    (mind N P ε).drift.β=P.β ∧
    (∀ u q v,(mind N P ε).drift.drive u q v=u+q) ∧
    (∀ r,(mind N P ε).drift.presence r=r ()) ∧
    (∀ r,(mind N P ε).drift.residue r=0) ∧
    (∀ z,(mind N P ε).drift.gain z=P.m) ∧
    (∀ u,(mind N P ε).drift.reward u=0) := by
  simp [mind,activity,EquationInstance.drift,CoholdingExample.mind,
    RationalMind.toInstance,CoholdingExample.rationalData]
  rfl

theorem activity_loading (N : ℕ) (P : Parameters) (ε : ℝ) (i : Fin N) :
    (constantNoise N P ε).matrix (.inr (.inl i)) (.inr (.inl i))=ε := by
  simp [constantNoise,CoholdingExample.constantNoise,CoholdingExample.rationalLoading]

theorem relation_loading (N : ℕ) (P : Parameters) (ε : ℝ) (i j : Fin N) :
    (constantNoise N P ε).matrix (.inl (i,j)) (.inl (i,j))=ε := by
  simp [constantNoise,CoholdingExample.constantNoise,CoholdingExample.rationalLoading]

theorem value_loading (N : ℕ) (P : Parameters) (ε : ℝ) (i : Fin N) :
    (constantNoise N P ε).matrix (.inr (.inr (.inl (i,0,())))) (.inr (.inr (i,0,())))=ε := by
  simp [constantNoise,CoholdingExample.constantNoise,CoholdingExample.rationalLoading]

theorem action_guard (N : ℕ) (P : Parameters) (ε : ℝ)
    (s : PhysicalState N 1 Unit Unit) (i : Fin N) :
    (mind N P ε).reads.guards false s i=mindActivity s.val i-3 := by
  exact CoholdingExample.action_guard N base ε s i

theorem focus_guard (N : ℕ) (P : Parameters) (ε : ℝ)
    (s : PhysicalState N 1 Unit Unit) (i : Fin N) :
    (mind N P ε).reads.guards true s i=
      min (mindActivity s.val i-P.α) (mindActivity s.val i-2) := by
  simp [mind,CoholdingExample.mind,RationalMind.toInstance,
    CoholdingExample.rationalData,PhysicalNativeReads.guards,
    RationalMind.readMap,linearRead,physicalReadState]

end
end MindFormal.A595Carried.Omission
