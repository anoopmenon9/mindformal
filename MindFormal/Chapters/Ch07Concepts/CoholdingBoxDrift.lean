import MindFormal.Chapters.Ch07Concepts.CoholdingBoxValue
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set
open scoped BigOperators
open CoholdingExample

variable {N : ℕ}

theorem sourceLK_nonneg (N : ℕ) (P : Parameters) {U X K V : ℝ}
    (hX : 0 ≤ X) (hK : 0 ≤ K) : 0 ≤ sourceLK N P U X K V := by
  have hν : 0 ≤ (P.ν : ℝ) := by exact_mod_cast P.ν_pos.le
  have hx : 0 ≤ sourceLx N P X K := by
    unfold sourceLx
    positivity
  exact hx.trans ((le_max_left _ _).trans (le_max_left _ _))

/-- CT1 C6's displayed L_K is a Lipschitz constant for the actual full
formation drift on its rectangular physical box. No coordinate family is
dropped from the maximum norm or from the native III sum. -/
theorem formation_drift_difference (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    {Ub X K V : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) (hU : ∀ i, |U i| ≤ Ub)
    {s t : CoholdingExample.State N} (hs : InFormationBox X K V s)
    (ht : InFormationBox X K V t) :
    ‖assembledDrift (coefficients N P e) U 0 s - assembledDrift (coefficients N P e) U 0 t‖ ≤
      sourceLK N P Ub X K V * ‖s - t‖ := by
  have hLK := sourceLK_nonneg N P (U := Ub) (V := V) hX hK
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hLK (norm_nonneg _))).mpr
  intro c
  change |assembledDrift (coefficients N P e) U 0 s c -
    assembledDrift (coefficients N P e) U 0 t c| ≤ _
  have hx : sourceLx N P X K ≤ sourceLK N P Ub X K V :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hr : sourceLr P ≤ sourceLK N P Ub X K V :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hw : sourceLW N P Ub X K ≤ sourceLK N P Ub X K V :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hv : sourceLv N P X V ≤ sourceLK N P Ub X K V :=
    (le_max_right _ _).trans (le_max_right _ _)
  rcases c with ij | (i | (⟨i, b, τ⟩ | ⟨i, l⟩))
  · exact (formation_relation_difference P e U hX hK hU hs ht ij.1 ij.2).trans
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  · exact (formation_activity_difference P e U hX hK hs ht i).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  · have hb : b = 0 := Subsingleton.elim _ _
    subst b
    cases τ
    exact (formation_value_difference P e U hX hs ht i).trans
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  · cases l
    exact (formation_trace_difference P e U s t i).trans
      (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

/-- Finite rectangular clearance of a deterministic proposed path.
This contains only source geometry; it contains no actual trajectory or event. -/
def InFormationInterior (X K V δ : ℝ) (s : CoholdingExample.State N) : Prop :=
  PhysicalMindState s ∧
  (∀ i, mindActivity s i + δ ≤ X) ∧
  (∀ i, mindTrace s i () + δ ≤ X) ∧
  (∀ i j, |mindRelation s i j| + δ ≤ K) ∧
  ∀ i, |mindValue s i 0 ()| + δ ≤ V

theorem interior_box {X K V δ : ℝ} (hδ : 0 ≤ δ)
    {s : CoholdingExample.State N} (hs : InFormationInterior X K V δ s) :
    InFormationBox X K V s := by
  refine ⟨fun i ↦ ⟨hs.1.1 i, ?_⟩, fun i ↦ ⟨hs.1.2 i (), ?_⟩,
    fun i j ↦ ?_, fun i ↦ ?_⟩
  · linarith [hs.2.1 i]
  · linarith [hs.2.2.1 i]
  · linarith [hs.2.2.2.1 i j]
  · linarith [hs.2.2.2.2 i]

theorem box_of_near_interior {X K V δ : ℝ}
    {s t : CoholdingExample.State N} (hs : InFormationInterior X K V δ s)
    (ht : PhysicalMindState t) (hst : ‖t - s‖ ≤ δ) : InFormationBox X K V t := by
  have hc (c : CoordinateIndex (Fin N) 1 Unit Unit) : |t c - s c| ≤ δ :=
    (coordinate_distance t s c).trans hst
  have habs (c : CoordinateIndex (Fin N) 1 Unit Unit) : |t c| ≤ δ + |s c| := by
    calc
      _ = |(t c - s c) + s c| := by rw [sub_add_cancel]
      _ ≤ |t c - s c| + |s c| := abs_add_le _ _
      _ ≤ _ := add_le_add (hc c) le_rfl
  refine ⟨fun i ↦ ⟨ht.1 i, ?_⟩, fun i ↦ ⟨ht.2 i (), ?_⟩,
    fun i j ↦ ?_, fun i ↦ ?_⟩
  · have h := (abs_le.mp (hc (.inr (.inl i)))).2
    change mindActivity t i - mindActivity s i ≤ δ at h
    linarith [hs.2.1 i]
  · have h := (abs_le.mp (hc (.inr (.inr (.inr (i, ())))))).2
    change mindTrace t i () - mindTrace s i () ≤ δ at h
    linarith [hs.2.2.1 i]
  · have h := habs (.inl (i, j))
    change |mindRelation t i j| ≤ δ + |mindRelation s i j| at h
    linarith [hs.2.2.2.1 i j]
  · have h := habs (.inr (.inr (.inl (i, 0, ()))))
    change |mindValue t i 0 ()| ≤ δ + |mindValue s i 0 ()| at h
    linarith [hs.2.2.2.2 i]

end
end MindFormal.ConceptPreparation
