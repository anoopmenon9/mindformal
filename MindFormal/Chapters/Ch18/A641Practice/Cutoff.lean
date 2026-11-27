import MindFormal.Chapters.Ch18.A641Practice.Dilution
import MindFormal.Run.A641Practice.QueryHistory
import MindFormal.Tools.A641Practice.Cutoff
import Mathlib.Data.Finset.Max
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set Filter
open scoped Topology

/-- The finite inventory is part of the comparison. A maximum makes no
monotonicity assertion about success at smaller counts. -/
def supportedCounts (inventory : Finset ℕ) (L z g α : ℝ) (w : ℕ → ℝ) : Finset ℕ :=
  inventory.filter (fun k ↦ 0 < k ∧ g*(L+k*z) < z ∧ α < queryLimit L z g k (w k))

def largestSupportedCount (inventory : Finset ℕ) (L z g α : ℝ) (w : ℕ → ℝ) : ℕ :=
  (supportedCounts inventory L z g α w).sup id

/-- AS6.8 uses the link derived from the entire exchangeable averaged
writer, never a fitted cue correlation. The query is the named held
comparison; its clipped branch contributes no successful counts. -/
@[clause "23.9" 8]
theorem result_23_9_8_L646 {C : ℕ → Type*} [∀ k, Fintype (C k)] {T Λ E : Type*}
    [Fintype Λ] [MeasurableSpace E] {n : ℕ}
    {β Ccue xcue eteach xteach w₀ μ₀ μ₁ p L z g α : ℝ}
    (F : AveragedTeachingFamily C n T Λ E β Ccue xcue eteach xteach w₀
      (independentMoment₁ μ₀ μ₁ p) (independentMoment₂ μ₀ μ₁ p) (fun k ↦ μ₁*p^(k+1)))
    (hβ : β ∈ Ioo (0:ℝ) 1) (hC : 0 < Ccue) (hx : 0 < xcue)
    (he : 0 < eteach) (hi : 0 < xteach) (h₀ : 0 < μ₀) (h₁ : 0 < μ₁)
    (hp : p ∈ Ioo (0:ℝ) 1) (hL : 0 < L) (hz : 0 < z) (hg : 0 ≤ g) (hα : 0 < α)
    (inventory : Finset ℕ) :
    let d := (1-β)*Ccue*xcue
    let binding := β*xteach
    let b := Ccue*((1-β)*eteach+β*xteach)
    let w := independentLink b d binding μ₀ μ₁ p
    let Υ := b*μ₁/(d*min μ₀ μ₁)
    (∀ k j, Tendsto (fun t ↦ F.W k t j) atTop (𝓝 (w k))) ∧
    (∀ k : ℕ, g*(L+(k+1)*z) < z →
      queryShare L z g (k+1) (w k) ≤ Υ*p^k/(4*L) ∧
      queryShare L z g (k+1) (w k) ≤ Υ*p^k/(p*z*(k+1)^2) ∧
      (α < queryLimit L z g (k+1) (w k) →
        1 < Υ/(4*L*(g+α)) ∧
        (k:ℝ)+1 < 1+Real.log (Υ/(4*L*(g+α)))/Real.log (1/p))) ∧
    (∀ k ∈ supportedCounts inventory L z g α (fun k ↦ w (k-1)),
      k ≤ largestSupportedCount inventory L z g α (fun k ↦ w (k-1))) ∧
    ((supportedCounts inventory L z g α (fun k ↦ w (k-1))).Nonempty →
      largestSupportedCount inventory L z g α (fun k ↦ w (k-1)) ∈
        supportedCounts inventory L z g α (fun k ↦ w (k-1))) := by
  have hd : 0 < (1-β)*Ccue*xcue := mul_pos (mul_pos (sub_pos.mpr hβ.2) hC) hx
  have hb : 0 < β*xteach := mul_pos hβ.1 hi
  have hB : 0 < Ccue*((1-β)*eteach+β*xteach) :=
    mul_pos hC (add_pos (mul_pos (sub_pos.mpr hβ.2) he) hb)
  have hp₀ := hp.1
  have hΥ : 0 < (Ccue*((1-β)*eteach+β*xteach))*μ₁/(((1-β)*Ccue*xcue)*min μ₀ μ₁) :=
    div_pos (mul_pos hB h₁) (mul_pos hd (lt_min h₀ h₁))
  have family := result_23_9_5_L646 F hβ hC hx he hi h₀ h₁ hp
  dsimp only at family ⊢
  refine ⟨fun k ↦ (family.1 k).2,?_,?_,?_⟩
  · intro k hq
    have hw : 0 ≤ independentLink (Ccue*((1-β)*eteach+β*xteach))
        ((1-β)*Ccue*xcue) (β*xteach) μ₀ μ₁ p k := by
      unfold independentLink
      exact div_nonneg (by positivity) (independent_denominator_positive hd hb h₀ h₁ hp k).le
    have bound := independent_query_bound hL hz hg hΥ hp hw (family.2.2.2.2 k) hq
    refine ⟨bound.1,bound.2,?_⟩
    intro hent
    have hU : 0 < L+((k:ℝ)+1)*z := by positivity
    have hK : 0 < (k:ℝ)+1 := by positivity
    have hraw := (query_cue_root hU (mul_nonneg hK.le hw) hg hq).2.1
    unfold queryLimit queryOutcome at hent
    rw [hraw] at hent
    have hshare : g+α < queryShare L z g (k+1)
        (independentLink (Ccue*((1-β)*eteach+β*xteach)) ((1-β)*Ccue*xcue) (β*xteach) μ₀ μ₁ p k) := by
      rcases lt_max_iff.mp hent with hs|hs
      · dsimp only [queryShare]; linarith
      · exact False.elim ((not_lt_of_ge hα.le) hs)
    exact geometric_cutoff hΥ hL (by linarith) hp (hshare.trans_le bound.1)
  · intro k hk
    exact Finset.le_sup (f:=id) hk
  · intro hs
    rcases Finset.sup_mem_of_nonempty (f:=id) hs with ⟨k,hk,heq⟩
    dsimp only [largestSupportedCount]
    simp only [id_eq] at heq
    rw [← heq]
    exact hk

end
end MindFormal.A641Practice
