import MindFormal.Tools.A881AcquiredRoutes.ProjectiveBranches
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
set_option linter.style.header false

/-! First contact on a closed valid segment.  The test uses a closed
superlevel set, so isolated tangencies and terminal contacts are retained.
`none` denotes infinity; an already eligible entering state is assigned zero.
No transversality or supplied root is used. -/
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

def contactSet (f : ℝ → ℝ) (H : ℝ) : Set ℝ := Icc 0 H ∩ {t | 0 ≤ f t}

def firstContact (f : ℝ → ℝ) (H : ℝ) : Option ℝ :=
  if (contactSet f H).Nonempty then some (sInf (contactSet f H)) else none

theorem firstContact_none (f : ℝ → ℝ) (H : ℝ) :
    firstContact f H = none ↔ ∀ t ∈ Icc (0 : ℝ) H, f t < 0 := by
  simp only [firstContact, ite_eq_right_iff, Option.some_ne_none, imp_false]
  simp [contactSet, Set.Nonempty, not_le]

theorem firstContact_some {f : ℝ → ℝ} (hf : Continuous f) {H τ : ℝ} :
    firstContact f H = some τ ↔
      τ ∈ Icc (0 : ℝ) H ∧ 0 ≤ f τ ∧
        ∀ t ∈ Icc (0 : ℝ) H, t < τ → f t < 0 := by
  have hc : IsCompact (contactSet f H) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hf)
  constructor
  · intro h
    have hn : (contactSet f H).Nonempty := by
      by_contra hn
      simp [firstContact, hn] at h
    have he : sInf (contactSet f H) = τ := by simpa [firstContact, hn] using h
    have hm := hc.sInf_mem hn
    rw [he] at hm
    refine ⟨hm.1, hm.2, ?_⟩
    intro t ht hlt
    by_contra! hft
    have hl : τ ≤ t := he ▸ csInf_le hc.bddBelow ⟨ht, hft⟩
    exact (not_le_of_gt hlt) hl
  · rintro ⟨hτ, hfτ, hbefore⟩
    have hn : (contactSet f H).Nonempty := ⟨τ, hτ, hfτ⟩
    have hm := hc.sInf_mem hn
    have he : sInf (contactSet f H) = τ := by
      apply le_antisymm (csInf_le hc.bddBelow ⟨hτ, hfτ⟩)
      by_contra! hlt
      exact (not_lt_of_ge hm.2) (hbefore _ hm.1 hlt)
    simp [firstContact, hn, he]

theorem firstContact_entry {f : ℝ → ℝ} (hf : Continuous f) {H : ℝ}
    (hH : 0 ≤ H) (h0 : 0 ≤ f 0) : firstContact f H = some 0 := by
  apply firstContact_some hf |>.mpr
  exact ⟨⟨le_rfl, hH⟩, h0, fun t ht hlt => False.elim (not_lt_of_ge ht.1 hlt)⟩

/-- From a strictly below entry, the constructed first contact is an
actual zero with a strictly below prefix, even at a tangency or endpoint. -/
theorem firstContact_root {f : ℝ → ℝ} (hf : Continuous f) {H τ : ℝ}
    (h0 : f 0 < 0) (hh : firstContact f H = some τ) :
    0 < τ ∧ f τ = 0 ∧ τ ≤ H ∧
      ∀ t ∈ Icc (0 : ℝ) H, t < τ → f t < 0 := by
  obtain ⟨hτ, hfτ, hb⟩ := (firstContact_some hf).mp hh
  have hp : 0 < τ := by
    by_contra! hn
    have hz : τ = 0 := le_antisymm hn hτ.1
    rw [hz] at hfτ
    exact (not_le_of_gt h0) hfτ
  have hz : f τ = 0 := by
    apply le_antisymm _ hfτ
    by_contra! hfpos
    obtain ⟨t, ht, hft⟩ := intermediate_value_Ico hp.le hf.continuousOn ⟨h0.le, hfpos⟩
    have htH : t ∈ Icc (0 : ℝ) H := ⟨ht.1, ht.2.le.trans hτ.2⟩
    have hh := hb t htH ht.2
    rw [hft] at hh
    exact lt_irrefl _ hh
  exact ⟨hp, hz, hτ.2, hb⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

def Branch.F (b : Branch I) (i : I) (h ℓ : ℝ) : ℝ := b.U ℓ i - h * b.V ℓ

theorem Branch.F_continuous (b : Branch I) (i : I) (h : ℝ) : Continuous (b.F i h) :=
  continuous_iff_continuousAt.mpr fun ℓ =>
    ((b.U_derivative ℓ i).continuousAt.sub ((b.V_derivative ℓ).continuousAt.const_mul h))

theorem Branch.below_iff (b : Branch I) (i : I) (h : ℝ) {ℓ : ℝ}
    (hV : 0 < b.V ℓ) : b.x ℓ i < h ↔ b.F i h ℓ < 0 := by
  rw [Branch.x, div_lt_iff₀ hV]
  dsimp [Branch.F]
  constructor <;> intro hh <;> linarith

theorem Branch.contact_iff (b : Branch I) (i : I) (h : ℝ) {ℓ : ℝ}
    (hV : 0 < b.V ℓ) : h ≤ b.x ℓ i ↔ 0 ≤ b.F i h ℓ := by
  rw [Branch.x, le_div_iff₀ hV]
  dsimp [Branch.F]
  constructor <;> intro hh <;> linarith

/-- R3's segment root is constructed from the explicit exponential.
This statement includes `none`, entry contact, and a first zero from below. -/
theorem Branch.first_valid_contact (b : Branch I) (i : I) (h : ℝ) {H : ℝ}
    (hH : 0 ≤ H) (hraw : ∀ s ∈ Icc (0 : ℝ) H, ∀ k ∈ b.K, 0 ≤ b.raw s k) :
    (firstContact (b.F i h) H = none ↔
      ∀ ℓ ∈ Icc (0 : ℝ) H, b.x ℓ i < h) ∧
    (h ≤ b.entering i → firstContact (b.F i h) H = some 0) ∧
    (b.entering i < h → ∀ τ, firstContact (b.F i h) H = some τ →
      0 < τ ∧ b.F i h τ = 0 ∧ τ ≤ H ∧
        ∀ ℓ ∈ Icc (0 : ℝ) H, ℓ < τ → b.x ℓ i < h) := by
  have hv := b.V_positive hH hraw
  refine ⟨?_, ?_, ?_⟩
  · rw [firstContact_none]
    exact forall₂_congr fun ℓ hℓ => (b.below_iff i h (hv ℓ hℓ)).symm
  · intro he
    apply firstContact_entry (b.F_continuous i h) hH
    have hentry := b.entering_state
    apply (b.contact_iff i h (hv 0 ⟨le_rfl, hH⟩)).mp
    simpa only [hentry.2.1] using he
  · intro he τ hτ
    have hzero : b.F i h 0 < 0 := by
      apply (b.below_iff i h (hv 0 ⟨le_rfl, hH⟩)).mp
      simpa only [b.entering_state.2.1] using he
    obtain ⟨hp, hz, hend, hb⟩ := firstContact_root (b.F_continuous i h) hzero hτ
    exact ⟨hp, hz, hend, fun ℓ hℓ hl =>
      (b.below_iff i h (hv ℓ hℓ)).mpr (hb ℓ hℓ hl)⟩

end
end MindFormal.A881AcquiredRoutes
