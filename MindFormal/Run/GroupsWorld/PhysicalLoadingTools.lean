import MindFormal.Run.GroupsWorld.Admission
import MindFormal.Run.GroupsWorld.NativeCoefficients
import MindFormal.Equations.PhysicalCoefficientRegularity
set_option linter.style.header false

/-! Physical-domain retractions and finite binary interpolation for original
Hilbert--Schmidt loading maps. Signed relation and value coordinates remain signed. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set Filter
open scoped NNReal Topology

theorem locallyLipschitz_comp_into {E X F : Type*} [NormedAddCommGroup E]
    [PseudoMetricSpace X] [PseudoMetricSpace F] {f : E → F} {S : Set E}
    (hf : LipschitzOnBalls f S) {r : X → E} {K : ℝ≥0}
    (hr : LipschitzWith K r) (hS : ∀ x, r x ∈ S) : LocallyLipschitz (f ∘ r) := by
  intro x
  let R : ℝ := ‖r x‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨L, hL⟩ := hf R hR
  have hx : r x ∈ Metric.ball 0 R := by
    rw [mem_ball_zero_iff]
    exact lt_add_one _
  refine ⟨L * K, r ⁻¹' Metric.ball 0 R,
    hr.continuous.continuousAt (Metric.isOpen_ball.mem_nhds hx), ?_⟩
  exact hL.comp hr.lipschitzOnWith fun z hz ↦
    ⟨hS z, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz).le⟩

variable {C V Λ : Type*} {n : ℕ} [Fintype C] [Fintype V] [Fintype Λ]

def physicalMask : CoordinateIndex C n V Λ → Bool :=
  Sum.elim (fun _ ↦ false) (Sum.elim (fun _ ↦ true)
    (Sum.elim (fun _ ↦ false) (fun _ ↦ true)))

def physicalState (s : MindState C n V Λ) : MindState C n V Λ :=
  fun i ↦ if physicalMask i then max (s i) 0 else s i

theorem physicalState_lipschitz :
    LipschitzWith 1 (physicalState (C := C) (n := n) (V := V) (Λ := Λ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, NNReal.coe_one, one_mul, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr
  intro i
  by_cases hm : physicalMask i = true
  · simpa only [physicalState, hm, Bool.true_eq, ite_true, Pi.sub_apply,
      Real.norm_eq_abs, Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
      ((LipschitzWith.id.max_const 0).dist_le_mul (x i) (y i)).trans
        (by simpa only [Real.dist_eq, Real.norm_eq_abs, Pi.sub_apply,
          NNReal.coe_one, one_mul] using norm_le_pi_norm (x - y) i)
  · simpa [physicalState, hm] using norm_le_pi_norm (x - y) i

theorem physicalState_norm_le (s : MindState C n V Λ) : ‖physicalState s‖ ≤ ‖s‖ := by
  have hz : physicalState (0 : MindState C n V Λ) = 0 := by
    funext i
    simp [physicalState]
  simpa only [hz, dist_zero_right, NNReal.coe_one, one_mul] using
    physicalState_lipschitz.dist_le_mul s 0

omit [Fintype C] [Fintype V] [Fintype Λ] in
theorem physicalState_mem (s : MindState C n V Λ) : PhysicalMindState (physicalState s) := by
  constructor
  · intro i
    exact le_max_right _ _
  · intro i l
    exact le_max_right _ _

omit [Fintype C] [Fintype V] [Fintype Λ] in
theorem physicalState_eq {s : MindState C n V Λ} (hs : PhysicalMindState s) :
    physicalState s = s := by
  funext i
  rcases i with ij | i | iba | il
  · rfl
  · exact max_eq_left (hs.1 i)
  · rfl
  · exact max_eq_left (hs.2 il.1 il.2)

def booleanMode (b : C → Bool) : C → ℝ := fun i ↦ if b i then 1 else 0

omit [Fintype C] in
theorem booleanMode_mem (b : C → Bool) (i : C) : booleanMode b i ∈ ({0, 1} : Set ℝ) := by
  simp only [booleanMode]
  split_ifs <;> simp

theorem booleanMode_norm_le (b : C → Bool) : ‖booleanMode b‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  simp only [booleanMode]
  split_ifs <;> norm_num

def modeProductWeight (q : C → ℝ) (b : C → Bool) : ℝ :=
  ∏ i, if b i then modeWeight (q i) else 1 - modeWeight (q i)

theorem modeProductWeight_bounds (q : C → ℝ) (b : C → Bool) :
    0 ≤ modeProductWeight q b ∧ modeProductWeight q b ≤ 1 := by
  have hw (i : C) : 0 ≤ (if b i then modeWeight (q i) else 1 - modeWeight (q i)) ∧
      (if b i then modeWeight (q i) else 1 - modeWeight (q i)) ≤ 1 := by
    have h0 : 0 ≤ modeWeight (q i) := le_min (le_max_right _ _) zero_le_one
    have h1 : modeWeight (q i) ≤ 1 := min_le_right _ _
    split_ifs <;> constructor <;> linarith
  exact ⟨Finset.prod_nonneg (fun i _ ↦ (hw i).1),
    Finset.prod_le_one₀ (fun i _ ↦ (hw i).1) (fun i _ ↦ (hw i).2)⟩

theorem modeProductWeight_boolean (b b' : C → Bool) :
    modeProductWeight (booleanMode b') b = if b = b' then 1 else 0 := by
  classical
  have he (i : C) : (if b i then modeWeight (booleanMode b' i) else
      1 - modeWeight (booleanMode b' i)) = if b i = b' i then 1 else 0 := by
    cases hi : b i <;> cases hj : b' i <;> norm_num [booleanMode, modeWeight, hi, hj]
  by_cases h : b = b'
  · subst b'
    simp only [modeProductWeight, he, ite_true, Finset.prod_const_one]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ b' i := not_forall.mp (fun he ↦ h (funext he))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [he i, ite_eq_right hi])

theorem modeProductWeight_localLipschitz (b : C → Bool) :
    LocallyLipschitz (fun q : C → ℝ ↦ modeProductWeight q b) := by
  classical
  have hw (i : C) : LocallyLipschitz (fun q : C → ℝ ↦
      if b i then modeWeight (q i) else 1 - modeWeight (q i)) := by
    have hq : LocallyLipschitz (fun q : C → ℝ ↦ modeWeight (q i)) :=
      (((LipschitzWith.eval i).locallyLipschitz.max_const 0).min_const 1)
    split_ifs
    · exact hq
    · exact (LocallyLipschitz.const 1).sub hq
  have hp (s : Finset C) : LocallyLipschitz (fun q : C → ℝ ↦
      ∏ i ∈ s, if b i then modeWeight (q i) else 1 - modeWeight (q i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (LocallyLipschitz.const (1 : ℝ) :
        LocallyLipschitz (fun _ : C → ℝ ↦ (1 : ℝ)))
    | @insert i s hi ih => simpa only [Finset.prod_insert hi] using
        localLipschitz_real_mul (hw i) ih
  exact hp Finset.univ

end
end MindFormal.GroupsWorld
