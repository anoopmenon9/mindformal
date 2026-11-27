import MindFormal.Chapters.Ch14.ChanceCycle
set_option linter.style.header false

/-! PC1.4 at the retained A428 scope. Every coefficient in this file is
reference data: relations, vector values, focus contributions and feature
supports are held only in this comparison. Native coefficients are not held. -/
namespace MindFormal.ChanceControls
noncomputable section
open Set ChanceCycle

def winner : Fin 3 → Fin 2 := ![0, 0, 1]

def strictCycle (prize coupling : ℝ) (contrast : Fin 3 → ℝ) : Prop :=
  max (2 * contrast 0) (2 * contrast 1) < prize / coupling ∧
    prize / coupling < contrast 2

def strictAdvantages (target : Fin 3 → Fin 2 → ℝ) : Prop :=
  ∀ q j, j ≠ winner q → target q j < target q (winner q)

/-- Full-pool PC1.5 gives the target equivalence. Separation is a
consequence of the strict condition, never an additional premise. -/
theorem advantages_iff (baseline prize coupling cutoff : ℝ)
    (total contrast : Fin 3 → ℝ) (hcoupling : 0 < coupling)
    (hpool : ∀ q, 0 < total q)
    (hpositive : ∀ q i, 0 < queryTargets baseline prize coupling cutoff total contrast q i) :
    strictAdvantages (queryTargets baseline prize coupling cutoff total contrast) ↔
      strictCycle prize coupling contrast := by
  have h := reference_iff baseline prize coupling cutoff total contrast
    hcoupling hpool hpositive
  simpa [strictAdvantages, strictCycle, winner, Fin.forall_fin_succ, queryTargets] using h

/-- The forward reference race retains the full priority domain. Strict
target advantages themselves exclude a priority tie in this implication. -/
theorem strict_first {N : ℕ} (target need : Fin N → ℝ) (w : Fin N)
    {ν H : ℝ} (hν : 0 < ν) (hH : 0 ≤ H) (hneed : ∀ i, 0 < need i)
    (hdeadline : need w ≤ referenceActivity ν (target w) 0 H)
    (hpairs : ∀ j, j ≠ w → 0 < target j → need w * target j < need j * target w) :
    ∃ t ≤ H, FirstAt (fun j ↦ referenceActivity ν (target j) 0) need t w := by
  apply (Choice.held_first_iff target need hν hH hneed w).mpr
  refine ⟨hdeadline, fun j hj ↦ ?_⟩
  by_cases he : j = w
  · subst j
    exact ⟨le_rfl, fun _ ↦ le_rfl⟩
  · have hp := hpairs j he hj
    exact ⟨hp.le, fun h ↦ False.elim (hp.ne h)⟩

/-- The retained reference statement, including every other output.
The two offered ports share a positive remaining requirement and start at
zero. The clock is released at zero; deadline is tested on its actual
reference curve. Other outputs have their own positive requirements and
strict cross-product exclusions. Priority is unrestricted, including at
equal target pairs outside the strict sufficient branch. -/
theorem retained_reference {N : ℕ} (baseline prize coupling cutoff : ℝ)
    (total contrast deadline : Fin 3 → ℝ) (port : Fin 3 → Fin 2 → Fin N)
    (target need : Fin 3 → Fin N → ℝ) {requirement ν : ℝ}
    (hcoupling : 0 < coupling) (hpool : ∀ q, 0 < total q)
    (hpositive : ∀ q i, 0 < queryTargets baseline prize coupling cutoff total contrast q i)
    (hrequirement : 0 < requirement) (hν : 0 < ν)
    (hH : ∀ q, 0 ≤ deadline q) (hneed : ∀ q j, 0 < need q j)
    (hroute : ∀ q i, target q (port q i) =
      queryTargets baseline prize coupling cutoff total contrast q i)
    (hequal : ∀ q i, need q (port q i) = requirement)
    (hdeadline : ∀ q, requirement ≤ referenceActivity ν
      (queryTargets baseline prize coupling cutoff total contrast q (winner q)) 0 (deadline q))
    (hother : ∀ q j, (∀ i, j ≠ port q i) → 0 < target q j →
      requirement * target q j < need q j *
        queryTargets baseline prize coupling cutoff total contrast q (winner q)) :
    (strictAdvantages (queryTargets baseline prize coupling cutoff total contrast) ↔
      strictCycle prize coupling contrast) ∧
    (strictCycle prize coupling contrast → ∀ q, ∃ t ≤ deadline q,
      FirstAt (fun j ↦ referenceActivity ν (target q j) 0) (need q) t (port q (winner q))) := by
  have hi := advantages_iff baseline prize coupling cutoff total contrast
    hcoupling hpool hpositive
  refine ⟨hi, fun hc q ↦ ?_⟩
  apply strict_first (target q) (need q) (port q (winner q)) hν (hH q) (hneed q)
  · simpa only [hequal, hroute] using hdeadline q
  · intro j hj hjpos
    by_cases hp : ∃ i, j = port q i
    · obtain ⟨i, rfl⟩ := hp
      have hne : i ≠ winner q := fun he ↦ hj (congrArg (port q) he)
      simpa only [hequal, hroute] using
        mul_lt_mul_of_pos_left ((hi.mpr hc) q i hne) hrequirement
    · simpa only [hequal, hroute] using
        hother q j (by simpa only [not_exists, not_and, ne_eq] using hp) hjpos

end
end MindFormal.ChanceControls
