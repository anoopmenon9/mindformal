import MindFormal.Example.PageBank
set_option linter.style.header false

/-! The complete bank coefficient bounds retain native focus, every value
coordinate, both writers and every incoming relation, including the diagonal. -/
namespace MindFormal.PageFamily
noncomputable section
open Set
open scoped BigOperators

/-- PG1.7: the full incoming prediction for any page-family dimension and
activity cap. The finite row includes its diagonal and every competitor. -/
theorem prediction_bound {N : ℕ} (z : MindState (Fin N) 2 Unit Unit) {W X : ℝ}
    (hx : ∀ i, |mindActivity z i| ≤ X)
    (i : Fin N) (hW : ∀ j, |mindRelation z i j| ≤ W) :
    |∑ j, mindRelation z i j * mindActivity z j| ≤ N * W * X := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW i)
  calc
    _ ≤ ∑ j, |mindRelation z i j * mindActivity z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, W * X := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hW j) (hx j) (abs_nonneg _) hW0
    _ = _ := by simp; ring

/-- PG1.7 and PG1.14c: raw-input perturbation for the full page family.
Primitive state/row caps and a return difference at most ε give the exact
recurrence, residue, pulse, two-value and return contributions. -/
theorem raw_perturbation {N : ℕ} (P : Parameters N) (z : MindState (Fin N) 2 Unit Unit)
    (u u₀ q : Fin N → ℝ) {W X ε : ℝ} (hz : PhysicalMindState z)
    (hx : ∀ i, mindActivity z i ≤ X) (hr : ∀ i, mindTrace z i () ≤ X)
    (hW : ∀ i j, |mindRelation z i j| ≤ W) (hu : 0 ≤ u)
    (hret : ∀ i, |u i - u₀ i| ≤ ε) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ))
    (i : Fin N) :
    |corridorRaw (canonicalPresenceData (mind P).drift) u q z i - u₀ i| ≤
      N * W * X + P.a * X + 3 * P.a + ε := by
  have hd := drive_bounds P.a_pos.le (hu i) (hq i) (mindValue z i)
  have hp := prediction_bound z (fun k ↦ by
    rw [abs_of_nonneg (hz.1 k)]; exact hx k) i (hW i)
  have he : |drive P.a (u i) (q i) (mindValue z i) - u i| ≤ 3 * P.a :=
    abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hr' : |P.a * mindTrace z i ()| ≤ P.a * X := by
    rw [abs_of_nonneg (mul_nonneg P.a_pos.le (hz.2 i ()))]
    exact mul_le_mul_of_nonneg_left (hr i) P.a_pos.le
  change |drive P.a (u i) (q i) (mindValue z i) + P.a * mindTrace z i () +
    ∑ j, mindRelation z i j * mindActivity z j - u₀ i| ≤ _
  have heq : drive P.a (u i) (q i) (mindValue z i) + P.a * mindTrace z i () +
      ∑ j, mindRelation z i j * mindActivity z j - u₀ i =
    ((drive P.a (u i) (q i) (mindValue z i) - u i) +
      (P.a * mindTrace z i () + ∑ j, mindRelation z i j * mindActivity z j)) +
        (u i - u₀ i) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add he ((abs_add_le _ _).trans (add_le_add hr' hp))))
    (hret i)).trans_eq (by ring))

/-- Positive-part transformation preserves the page family's raw perturbation
bound, for an arbitrary nonnegative comparison display. -/
theorem input_perturbation {N : ℕ} (P : Parameters N)
    (z : MindState (Fin N) 2 Unit Unit) (u u₀ q : Fin N → ℝ) {W X ε : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hr : ∀ i, mindTrace z i () ≤ X) (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀) (hret : ∀ i, |u i - u₀ i| ≤ ε)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (i : Fin N) :
    |assembledInputs (canonicalPresenceData (mind P).drift) u q z i - u₀ i| ≤
      N*W*X+P.a*X+3*P.a+ε := by
  have hh := abs_max_sub_max_le_abs
    (corridorRaw (canonicalPresenceData (mind P).drift) u q z i) (u₀ i) 0
  rw [max_eq_left (show (0 : ℝ) ≤ u₀ i from hu₀ i)] at hh
  exact hh.trans (raw_perturbation P z u u₀ q hz hx hr hW hu hret hq i)

/-- Full writer bound for any page-family coefficients and any presence
ceiling. Saturated bank presence and the role's c(r)=r are its instances. -/
theorem relation_drift_bound {N : ℕ} (P : Parameters N)
    (z : MindState (Fin N) 2 Unit Unit) (u q : Fin N → ℝ) {U W X C : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hC : ∀ j, |(mind P).drift.presence (mindTrace z j)| ≤ C)
    (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ U) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (i j : Fin N) :
    |assembledDrift (canonicalPresenceData (mind P).drift) u q z (.inl (i,j))| ≤
      2*P.m*((1-P.β)*C*(U+3*P.a+N*W*X)+P.β*X*(C+W)) := by
  let d := canonicalPresenceData (mind P).drift
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW i j)
  have hU0 : 0 ≤ U := (hu i).1.trans (hu i).2
  have hX0 : 0 ≤ X := (hz.1 i).trans (hx i)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC j)
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have ha := P.a_pos.le
  have hpred := prediction_bound z (fun k ↦ by
    rw [abs_of_nonneg (hz.1 k)]; exact hx k) i (hW i)
  have hdrive := drive_bounds ha (hu i).1 (hq i) (mindValue z i)
  have hgain := gain_bounds P.m_pos
    (fun a b ↦ |assembledResidual d u z a b|) (fun _ _ ↦ abs_nonneg _)
  have hd : |d.drive (u i) (q i) (mindValue z i)| ≤ U+3*P.a := by
    change |drive P.a (u i) (q i) (mindValue z i)| ≤ _
    rw [abs_of_nonneg ((hu i).1.trans hdrive.1)]
    linarith [(hu i).2]
  have hm : |d.gain (fun a b ↦ |assembledResidual d u z a b|)| ≤ 2*P.m := by
    change |gain P.m (fun a b ↦ |assembledResidual d u z a b|)| ≤ 2*P.m
    rw [abs_of_pos (P.m_pos.trans_le hgain.1)]
    exact hgain.2.le
  have hfirst : |(1-d.β)*d.presence (mindTrace z j)*
      (d.drive (u i) (q i) (mindValue z i)-
        ∑ l, mindRelation z i l*mindActivity z l)| ≤
      (1-P.β)*C*(U+3*P.a+N*W*X) := by
    change |(1-P.β)*(mind P).drift.presence (mindTrace z j)*(_-_)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg hb1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hC j) hb1)
      ((abs_sub _ _).trans (add_le_add hd hpred)) (abs_nonneg _) (mul_nonneg hb1 hC0)
  have hsecond : |d.β*mindActivity z i*
      (d.presence (mindTrace z j)-mindRelation z i j)| ≤ P.β*X*(C+W) := by
    change |P.β*mindActivity z i*((mind P).drift.presence (mindTrace z j)-_)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg (hz.1 i)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hx i) hb)
      ((abs_sub _ _).trans (add_le_add (hC j) (hW i j))) (abs_nonneg _) (mul_nonneg hb hX0)
  change |(_+_)*d.gain _| ≤ _
  rw [abs_mul]
  have hh := mul_le_mul ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) hm
    (abs_nonneg _) (by positivity)
  exact hh.trans_eq (by ring)

end
end MindFormal.PageFamily

namespace MindFormal.PageBank
noncomputable section
open Set
open scoped BigOperators

variable {s : ℝ} (hs : 0 < s)

/-- The full incoming prediction is bounded without freezing a relation. -/
theorem prediction_bound (z : MindState (Fin 3) 2 Unit Unit) {W : ℝ}
    (hx : ∀ i, |mindActivity z i| ≤ 1)
    (hW : ∀ i j, |mindRelation z i j| ≤ W) (i : Fin 3) :
    |∑ j, mindRelation z i j * mindActivity z j| ≤ 3 * W := by
  simpa using PageFamily.prediction_bound z hx i (hW i)

/-- The exact PG1.14 structural drift bound, with U the largest offered input.
The nonconstant gain is bounded at its actual full residual. -/
theorem relation_drift_bound (z : MindState (Fin 3) 2 Unit Unit)
    (u q : Fin 3 → ℝ) {U W : ℝ} (hz : PhysicalMindState z)
    (hx : ∀ i, mindActivity z i ≤ 1)
    (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ U) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (i j : Fin 3) :
    |assembledDrift (canonicalPresenceData (PageFamily.mind (parameters s hs)).drift)
      u q z (.inl (i, j))| ≤ U / 10000 + (51 / 5000) * W + 99003 / 10000000 := by
  have hC (j : Fin 3) :
      |(PageFamily.mind (parameters s hs)).drift.presence (mindTrace z j)| ≤ 1 := by
    change |Saturation.ratio (mindTrace z j ())| ≤ 1
    rw [abs_of_nonneg (Saturation.ratio_bounds (hz.2 j ())).1]
    exact (Saturation.ratio_bounds (hz.2 j ())).2.le
  have hh := PageFamily.relation_drift_bound (parameters s hs) z u q hz hx hC hW hu hq i j
  exact hh.trans_eq (by dsimp [parameters]; norm_num; ring)

/-- Residue, focus, both values and the full recurrence perturb raw input
by at most 3W+.004 on the bank's activity/trace box. -/
theorem raw_perturbation (z : MindState (Fin 3) 2 Unit Unit)
    (u q : Fin 3 → ℝ) {W : ℝ} (hz : PhysicalMindState z)
    (hx : ∀ i, mindActivity z i ≤ 1) (hr : ∀ i, mindTrace z i () ≤ 1)
    (hW : ∀ i j, |mindRelation z i j| ≤ W) (hu : 0 ≤ u)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin 3) :
    |corridorRaw (canonicalPresenceData (PageFamily.mind (parameters s hs)).drift)
      u q z i - u i| ≤ 3 * W + 1 / 250 := by
  simpa only [parameters, Nat.cast_ofNat, mul_one, add_zero, show
    (1 / 1000 : ℝ) + 3 * (1 / 1000) = 1 / 250 by norm_num, add_assoc] using
    PageFamily.raw_perturbation (parameters s hs) z u u q hz hx hr hW hu
      (ε := 0) (fun k ↦ by simp) hq i

end
end MindFormal.PageBank
