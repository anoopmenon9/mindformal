import MindFormal.Example.AstraCarried.SeedReference
import MindFormal.Example.AstraCarried.ActivityODE

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

/-- A derived deterministic comparison read, always embedded in the
full physical zero-gain reference. Native approximation pays its gain
and original-noise discrepancies separately. -/
def idealActivity (P : Parameters) (W : RelationBank N) (U : Fin N → ℝ)
    (hU : ∀ i, 0 ≤ U i) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (t : ℝ) : Fin N → ℝ :=
  mindActivity (((Calendar.constant U hU).reference P
    ⟨seedState W a 0,seedState_physical W a 0 ha (fun _ ↦ le_rfl)⟩).state t)

/-- Seed equality is transported with its nonnegativity proof, without
unfolding the constructed global reference. -/
theorem idealActivity_seed_congr (P : Parameters) (W : RelationBank N)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) {a b : Fin N → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (he : a = b) :
    idealActivity P W U hU a ha = idealActivity P W U hU b hb := by
  subst b
  rfl

theorem idealActivity_of_ode (P : Parameters) (W : RelationBank N) (U : Fin N → ℝ)
    (hU : ∀ i, 0 ≤ U i) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
    {x : ℝ → Fin N → ℝ} (hx : ContinuousOn x (Ici 0))
    (hxn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) (hx0 : x 0 = a)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s ↦ x s i)
      ((P.ν : ℝ) * (heldTarget W U (x t) i - x t i)) t)
    {t : ℝ} (ht : 0 ≤ t) : idealActivity P W U hU a ha t = x t := by
  let y := forwardActivity x
  have hh := reference_of_activity_ode P W U hU 0 (fun _ ↦ le_rfl)
    hx hxn hd ⟨t,ht⟩
  have hz : (⟨activityLift P W 0 y 0,
      activityLift_physical P W 0 (fun _ ↦ le_rfl) (forwardActivity_continuous hx)
        (fun s hs i ↦ by rw [forwardActivity_eq hs]; exact hxn s hs i) le_rfl⟩ :
      PhysicalState N 1 Unit Unit) =
      ⟨seedState W a 0,seedState_physical W a 0 ha (fun _ ↦ le_rfl)⟩ := by
    apply Subtype.ext
    change activityLift P W 0 y 0 = seedState W a 0
    rw [activityLift_zero]
    change seedState W (forwardActivity x 0) 0 = seedState W a 0
    rw [forwardActivity_eq le_rfl,hx0]
  dsimp only at hh
  rw [hz] at hh
  have he := congrArg mindActivity (hh ⟨t,ht,le_rfl⟩)
  rw [referencePath_eval] at he
  change idealActivity P W U hU a ha t = forwardActivity x t at he
  rwa [forwardActivity_eq ht] at he

end
end MindFormal.AstraCarried
