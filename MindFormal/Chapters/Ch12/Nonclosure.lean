import MindFormal.Chapters.Ch07.CoupledRecall
set_option linter.style.header false

namespace MindFormal.Judgment
noncomputable section
open scoped BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype Λ]

/-- Change just one learned relation, retaining activities, values and traces. -/
def shiftRelation (s : MindState (Fin N) n T Λ) (i j : Fin N) (δ : ℝ) :
    MindState (Fin N) n T Λ := fun c ↦ match c with
  | .inl (k, l) => s c + if k = i ∧ l = j then δ else 0
  | .inr _ => s c

omit [Fintype Λ] in
/-- The relation perturbation preserves physicality and the complete reported
activity vector, not merely a selected subset. -/
theorem shiftRelation_physical (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s)
    (i j : Fin N) (δ : ℝ) :
    PhysicalMindState (shiftRelation s i j δ) ∧
    mindActivity (shiftRelation s i j δ) = mindActivity s ∧
    mindValue (shiftRelation s i j δ) = mindValue s ∧
    mindTrace (shiftRelation s i j δ) = mindTrace s := ⟨hs, rfl, rfl, rfl⟩

omit [Fintype Λ] in
/-- The complete raw-input effect of a single relation change. -/
theorem raw_shiftRelation (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j k : Fin N) (δ : ℝ) :
    rawInput (fun l ↦ d.drive (u l) (q l) (mindValue (shiftRelation s i j δ) l))
      (fun l ↦ d.residue (mindTrace (shiftRelation s i j δ) l))
      (mindRelation (shiftRelation s i j δ)) (mindActivity (shiftRelation s i j δ)) k =
    rawInput (fun l ↦ d.drive (u l) (q l) (mindValue s l))
      (fun l ↦ d.residue (mindTrace s l)) (mindRelation s) (mindActivity s) k +
      if k = i then δ * mindActivity s j else 0 := by
  classical
  have hv : mindValue (shiftRelation s i j δ) = mindValue s := rfl
  have hr : mindTrace (shiftRelation s i j δ) = mindTrace s := rfl
  simp only [hv, hr, rawInput, mindRelation, mindActivity, shiftRelation,
    add_mul, Finset.sum_add_distrib]
  by_cases hk : k = i
  · simp [hk, ite_mul, Finset.sum_ite_eq', add_assoc]
  · simp [hk]

/-- J2's activity-only nonclosure, at the entry's positive rectifier branch.
Any full mind can be used: gain, vector values, focus and returned inputs are
retained. This statement concerns instantaneous drift, not a law of future paths. -/
theorem activity_drift_nonclosure (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) (δ : ℝ)
    (hψ : ∀ z, d.transform.ψ z = max z 0) (hδ : 0 < δ)
    (hx : 0 < mindActivity s j)
    (hraw : 0 < rawInput (fun l ↦ d.drive (u l) (q l) (mindValue s l))
      (fun l ↦ d.residue (mindTrace s l)) (mindRelation s) (mindActivity s) i)
    (hbranch : d.activity.g < assembledInputs d u q s i / pool d.activity.σ
      (assembledInputs d u q s)) :
    mindActivity (shiftRelation s i j δ) = mindActivity s ∧
    assembledDrift d u q s (.inr (.inl i)) <
      assembledDrift d u q (shiftRelation s i j δ) (.inr (.inl i)) := by
  let Z := assembledInputs d u q s
  let Z' := assembledInputs d u q (shiftRelation s i j δ)
  have hZ : ∀ k, 0 ≤ Z k := fun k ↦ d.transform.nonneg _
  have hZ' : ∀ k, 0 ≤ Z' k := fun k ↦ d.transform.nonneg _
  have hdiff : Z' i - Z i = δ * mindActivity s j := by
    dsimp [Z', Z, assembledInputs]
    rw [raw_shiftRelation, ite_eq_left rfl, hψ, hψ,
      max_eq_left hraw.le, max_eq_left (by positivity)]
    ring
  have hother : ∀ k, k ≠ i → Z' k = Z k := by
    intro k hk
    dsimp [Z', Z, assembledInputs]
    rw [raw_shiftRelation, ite_eq_right hk, add_zero]
  have hp := pool_pos _ Z d.activity.σ_pos hZ
  have hp' := pool_pos _ Z' d.activity.σ_pos hZ'
  have hzP : Z i < pool d.activity.σ Z := by
    have hh : Z i ≤ ∑ k, Z k := Finset.single_le_sum (fun k _ ↦ hZ k) (Finset.mem_univ i)
    unfold pool
    linarith [d.activity.σ_pos]
  have hshare := pool_share_change Z Z' i d.activity.σ_pos hZ hZ' hother
  have hinc : Z i / pool d.activity.σ Z < Z' i / pool d.activity.σ Z' := by
    have hpos : 0 < (pool d.activity.σ Z - Z i) * (Z' i - Z i) /
        (pool d.activity.σ Z * (pool d.activity.σ Z + (Z' i - Z i))) := by
      rw [← hshare.1, hdiff]
      exact div_pos (mul_pos (sub_pos.mpr hzP) (mul_pos hδ hx)) (mul_pos hp hp')
    linarith [hshare.2.1]
  have htarget : normalizedTarget d.activity.σ d.activity.g Z i <
      normalizedTarget d.activity.σ d.activity.g Z' i := by
    unfold normalizedTarget
    rw [max_eq_left (sub_nonneg.mpr hbranch.le),
      max_eq_left (sub_nonneg.mpr (hbranch.trans hinc).le)]
    linarith
  refine ⟨rfl, ?_⟩
  change d.activity.ν * (normalizedTarget d.activity.σ d.activity.g Z i - mindActivity s i) <
    d.activity.ν * (normalizedTarget d.activity.σ d.activity.g Z' i - mindActivity s i)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right htarget _) d.activity.ν_pos

end
end MindFormal.Judgment
