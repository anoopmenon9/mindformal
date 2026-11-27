import MindFormal.Example.Coholding.CH1.ComparisonClocks
import MindFormal.Example.Coholding.CH1.CurrentPool
set_option linter.style.header false

/-! CH1 comparison clocks tested against the current complete target pool.
The cutoff hold identifies the scalar with CH1.1 evaluated on the entire paired
arrays; it is not an assumed crossing or a fitted event time. -/

namespace MindFormal.CoholdingCH1
noncomputable section
open Set

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]
  {d : MindDriftData C n T Λ} {H : ℝ} {i : C}

def HeldWriterComparison.target (A : HeldWriterComparison d H i) (t : ℝ) : ℝ :=
  normalizedTarget d.activity.σ d.activity.g
    (assembledInputs d (A.input t) A.focus (A.state t)) i

/-- The literal positive-target, positive-sender complete-cutoff hold in the
comparison. `single` retains its entire pool, while the joint array is calculated
from the original complete state, drive, residue, relation row and feedback. -/
structure HeldPoolComparison (A : HeldWriterComparison d H i) (j : C) (χ : ℝ) where
  single : ℝ → C → ℝ
  nonnegative : ∀ t ∈ Icc 0 H, ∀ k, 0 ≤ single t k
  sender_positive : 0 < A.activity j
  single_positive : ∀ t ∈ Icc 0 H,
    0 < single t i / pool d.activity.σ (single t) - d.activity.g
  joint_positive : ∀ t ∈ Icc 0 H,
    0 < assembledInputs d (A.input t) A.focus (A.state t) i /
      pool d.activity.σ (assembledInputs d (A.input t) A.focus (A.state t)) - d.activity.g
  h_cutoff : ∀ t ∈ Icc 0 H,
    cutoff d.activity.σ (single t) (assembledInputs d (A.input t) A.focus (A.state t))
      i (A.activity j) (mindRelation (A.state t) i j) = χ

namespace HeldPoolComparison
variable {A : HeldWriterComparison d H i} {j : C} {χ : ℝ}

def target (P : HeldPoolComparison A j χ) (t : ℝ) : ℝ :=
  normalizedTarget d.activity.σ d.activity.g (P.single t) i

/-- Cost, equality and help are all tested using the original full joint pool. -/
theorem comparisons (P : HeldPoolComparison A j χ) {t : ℝ} (ht : t ∈ Icc 0 H) :
    (A.target t < P.target t ↔ mindRelation (A.state t) i j < χ) ∧
    (A.target t = P.target t ↔ mindRelation (A.state t) i j = χ) ∧
    (P.target t < A.target t ↔ χ < mindRelation (A.state t) i j) := by
  let joint := assembledInputs d (A.input t) A.focus (A.state t)
  have hj : ∀ k, 0 ≤ joint k := fun k => d.transform.nonneg _
  have hs := P.nonnegative t ht
  have hσ := d.activity.σ_pos
  let coefficient := restPool d.activity.σ (P.single t) i * A.activity j /
    (pool d.activity.σ (P.single t) * pool d.activity.σ joint)
  have hc : 0 < coefficient := div_pos
    (mul_pos (restPool_pos hσ _ hs i) P.sender_positive)
    (mul_pos (pool_pos _ _ hσ hs) (pool_pos _ _ hσ hj))
  have he := target_difference (link := mindRelation (A.state t) i j)
    hσ (P.single t) joint hs hj i P.sender_positive
    (P.single_positive t ht) (P.joint_positive t ht)
  have hcut : cutoff d.activity.σ (P.single t) joint i
      (A.activity j) (mindRelation (A.state t) i j) = χ := P.h_cutoff t ht
  rw [hcut] at he
  have hdiff : A.target t - P.target t =
      coefficient * (mindRelation (A.state t) i j - χ) := by
    change normalizedTarget _ _ joint i - normalizedTarget _ _ (P.single t) i = _
    rw [he]
    dsimp [coefficient]
    ring
  constructor
  · rw [← sub_neg, hdiff]
    constructor
    · intro h
      by_contra hn
      have hw : 0 ≤ mindRelation (A.state t) i j - χ := sub_nonneg.mpr (le_of_not_gt hn)
      exact (not_lt_of_ge (mul_nonneg hc.le hw)) h
    · intro h
      exact mul_neg_of_pos_of_neg hc (sub_neg.mpr h)
  constructor
  · rw [← sub_eq_zero, hdiff, mul_eq_zero]
    simp only [hc.ne', false_or, sub_eq_zero]
  · rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left hc, sub_pos]

/-- First equality and the adjacent strict cost/help regimes on the entire
held window. If the displayed clock lies in that window, equality occurs there. -/
def FirstHelpClock (P : HeldPoolComparison A j χ) (clock : ℝ) : Prop :=
  0 < clock ∧ ∀ t ∈ Icc 0 H,
    (A.target t < P.target t ↔ t < clock) ∧
    (A.target t = P.target t ↔ t = clock) ∧
    (P.target t < A.target t ↔ clock < t)

theorem firstHelpClock_of_link (P : HeldPoolComparison A j χ) {clock : ℝ}
    (hpos : 0 < clock)
    (hlink : ∀ t ∈ Icc 0 H,
      (mindRelation (A.state t) i j < χ ↔ t < clock) ∧
      (mindRelation (A.state t) i j = χ ↔ t = clock) ∧
      (χ < mindRelation (A.state t) i j ↔ clock < t)) :
    P.FirstHelpClock clock := by
  refine ⟨hpos, fun t ht => ?_⟩
  have hp := P.comparisons ht
  have hl := hlink t ht
  exact ⟨hp.1.trans hl.1, hp.2.1.trans hl.2.1, hp.2.2.trans hl.2.2⟩

theorem constant_help_clock (P : HeldPoolComparison A j χ) (base : ℝ)
    (hb : 0 < base) (hd : 0 < A.damping) (hL : 0 < A.limit j)
    (hχ : 0 < χ) (hχL : χ < A.limit j)
    (hgain : ∀ z, (0 : T → Fin n → ℝ) ≤ z → d.gain z = base) :
    (∀ t ∈ Icc 0 H, ∀ k,
      mindRelation (A.state t) i k = heldLink (A.limit k) A.damping (base * t)) ∧
    P.FirstHelpClock (fixedHelpTime (A.limit j) A.damping χ base) := by
  have h := A.constant_clock j base χ hb hd hL hχ hgain
  have ht := h.2.2 hχL
  exact ⟨h.1, P.firstHelpClock_of_link ht.1 ht.2⟩

end HeldPoolComparison

namespace HeldPoolComparison
variable {C Λ : Type*} [Fintype C] [Fintype Λ]
  {d : MindDriftData C 1 Unit Λ} {H : ℝ} {i j : C}
  {A : HeldWriterComparison d H i} {χ : ℝ}

theorem moving_help_clock (P : HeldPoolComparison A j χ) (base : ℝ)
    (hb : 0 < base) (hd : 0 < A.damping) (hL : 0 < A.limit j)
    (hχ : 0 < χ) (hχL : χ < A.limit j)
    (hk : ∀ z, d.response z = z) (hγ : 0 < A.valueRate 0 ())
    (hgain : ∀ z, (0 : Unit → Fin 1 → ℝ) ≤ z →
      d.gain z = base * (1 + z () 0 / (1 + z () 0))) :
    (∀ t ∈ Icc 0 H, assembledResidual d (A.input t) (A.state t) () 0 =
      A.initialError 0 () * Real.exp (-A.valueRate 0 () * t)) ∧
    (∀ t ∈ Icc 0 H, d.gain (fun a b => |assembledResidual d (A.input t) (A.state t) a b|) =
      deliveryGain base |A.initialError 0 ()| (A.valueRate 0 ()) t) ∧
    (∀ t ∈ Icc 0 H, ∀ k, mindRelation (A.state t) i k = heldLink (A.limit k) A.damping
      (deliveryDose base |A.initialError 0 ()| (A.valueRate 0 ()) t)) ∧
    P.FirstHelpClock (movingHelpTime base |A.initialError 0 ()| (A.valueRate 0 ())
      (helpDose (A.limit j) A.damping χ)) := by
  have h := A.moving_clock j base χ hb hd hL hχ hk hγ hgain
  have ht := h.2.2.2.2 hχL
  exact ⟨h.1, h.2.1, h.2.2.1, P.firstHelpClock_of_link ht.1 ht.2⟩

end HeldPoolComparison
end
end MindFormal.CoholdingCH1
