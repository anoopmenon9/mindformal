import MindFormal.Example.PageReductions.Bank
import MindFormal.Example.PageReductions.FlatBounds
import MindFormal.Example.PageBankTargets
set_option linter.style.header false

/-! PAGE2's original .0099001 writer constant and .002 raw allowance. -/
namespace MindFormal.PageReductions.Bank
noncomputable section
open Set
variable {s : ℝ} (hs : 0 < s)

theorem relation_drift_bound (z : MindState (Fin 3) 1 Unit Unit)
    (u q : Fin 3 → ℝ) {U W : ℝ} (hz : PhysicalMindState z)
    (hx : ∀ i, mindActivity z i ≤ 1)
    (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ U) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (i j : Fin 3) :
    |assembledDrift (canonicalPresenceData (Flat.mind (parameters s hs)).drift)
      u q z (.inl (i, j))| ≤ U / 10000 + (51 / 5000) * W + 99001 / 10000000 := by
  have hC (j : Fin 3) :
      |(Flat.mind (parameters s hs)).drift.presence (mindTrace z j)| ≤ 1 := by
    change |Saturation.ratio (mindTrace z j ())| ≤ 1
    rw [abs_of_nonneg (Saturation.ratio_bounds (hz.2 j ())).1]
    exact (Saturation.ratio_bounds (hz.2 j ())).2.le
  have hh := Flat.relation_drift_bound (parameters s hs) z u q hz hx hC hW hu hq i j
  exact hh.trans_eq (by dsimp [parameters]; norm_num; ring)

theorem raw_perturbation (z : MindState (Fin 3) 1 Unit Unit)
    (u q : Fin 3 → ℝ) {W : ℝ} (hz : PhysicalMindState z)
    (hx : ∀ i, mindActivity z i ≤ 1) (hr : ∀ i, mindTrace z i () ≤ 1)
    (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin 3) :
    |corridorRaw (canonicalPresenceData (Flat.mind (parameters s hs)).drift)
      u q z i - u i| ≤ 3 * W + 1 / 500 := by
  have hh := Flat.raw_perturbation (parameters s hs) z u q hz hx hr hW hq i
  convert hh using 1; first | rfl | (norm_num [parameters]; ring)

theorem input_perturbation (z : MindState (Fin 3) 1 Unit Unit)
    (u q : Fin 3 → ℝ) {W : ℝ} (hz : PhysicalMindState z)
    (hx : ∀ i, mindActivity z i ≤ 1) (hr : ∀ i, mindTrace z i () ≤ 1)
    (hW : ∀ i j, |mindRelation z i j| ≤ W) (hu : 0 ≤ u)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin 3) :
    |assembledInputs (canonicalPresenceData (Flat.mind (parameters s hs)).drift)
      u q z i - u i| ≤ 3 * W + 1 / 500 := by
  have hh := abs_max_sub_max_le_abs
    (corridorRaw (canonicalPresenceData (Flat.mind (parameters s hs)).drift) u q z i) (u i) 0
  rw [max_eq_left (show (0 : ℝ) ≤ u i from hu i)] at hh
  exact hh.trans (raw_perturbation hs z u q hz hx hr hW hq i)

/-- Original B2 envelope, retaining its own forcing constant. -/
def relationEnvelope (R : ℝ) : ℝ :=
  (R + 1 / 1000) * Real.exp (51 / 25000) +
    ((1 + R) / 10 + 99001 / 10000000) *
      (Real.exp (51 / 25000) - 1) / (51 / 5000)

theorem relationEnvelope_lt {R : ℝ} (hR : 5 ≤ R) :
    relationEnvelope R < (103 / 100) * R := by
  apply lt_of_le_of_lt (b := PageBank.relationEnvelope R) ?_ (PageBank.relationEnvelope_lt hR)
  have he : 0 ≤ Real.exp (51 / 25000 : ℝ) - 1 := by
    exact sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  dsimp [relationEnvelope, PageBank.relationEnvelope]
  nlinarith

theorem header_relation_number :
    (1 / 1000 : ℝ) * Real.exp (51 / 500000) +
      (600 / 10000 + 99001 / 10000000) *
        (Real.exp (51 / 500000) - 1) / (51 / 5000) < 7 / 1000 := by
  have he : 0 ≤ Real.exp (51 / 500000 : ℝ) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have hh := PageBank.header_relation_number
  linarith

theorem raw_allowance {R : ℝ} (hR : 5 ≤ R) :
    3 * ((103 / 100) * R) + 1 / 500 < (31 / 1000) * (100 * (1 + R)) := by
  linarith

/-- B3's original activity margins have no value-read error term. -/
theorem score_numbers :
    (49 / 100 : ℝ) < (78 / 100) * (1 - Real.exp (-1)) - 2 / 1000 ∧
    (3679 / 10000 : ℝ) < (37 / 100) * (1 - Real.exp (-20)) - 2 / 1000 ∧
    (91 / 100 : ℝ) * Real.exp (-20) + 2 / 1000 < 3 / 1000 := by
  have h1 := PageBank.exp_neg_one_bound
  have h20 := PageBank.exp_neg_twenty_bound
  constructor
  · linarith
  constructor <;> linarith

end
end MindFormal.PageReductions.Bank
