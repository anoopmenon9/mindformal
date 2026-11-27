import MindFormal.Example.PageReductions.DelayedRoleRead
set_option linter.style.header false

/-! The finite TR3 reference calendar contains teaching, its zero wait,
novel telling and the final blank. Waiting translates the novel displays;
it neither deletes old trace tails nor resets any coordinate. -/
namespace MindFormal.PageReductions.Role
noncomputable section
open Set MeasureTheory Page
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {K J N : ℕ}

def splice (a : Fin K → ℝ) (b : Fin J → ℝ) (τ : ℝ) : Fin K ⊕ Fin J → ℝ :=
  Sum.elim a (fun j ↦ τ+b j)

theorem splice_order (a z : Fin K → ℝ) (b e : Fin J → ℝ) (τ : ℝ)
    (ha : ∀ k, a k ≤ z k) (hb : ∀ j, b j ≤ e j) :
    ∀ k, splice a b τ k ≤ splice z e τ k := by
  intro k
  cases k with
  | inl k => exact ha k
  | inr j => exact add_le_add le_rfl (hb j)

theorem splice_nonneg (a : Fin K → ℝ) (b : Fin J → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ j, 0 ≤ b j) :
    ∀ k, 0 ≤ splice a b τ k := by
  intro k
  cases k with
  | inl k => exact ha k
  | inr j => exact add_nonneg hτ (hb j)

theorem splice_disjoint (a z : Fin K → ℝ) (b e : Fin J → ℝ) (τ : ℝ)
    (hold : Pairwise fun k l ↦ Disjoint (Ioc (a k) (z k)) (Ioc (a l) (z l)))
    (hnew : Pairwise fun k l ↦ Disjoint (Ioc (b k) (e k)) (Ioc (b l) (e l)))
    (hz : ∀ k, z k ≤ τ) (hb : ∀ j, 0 ≤ b j) :
    Pairwise fun k l ↦ Disjoint (Ioc (splice a b τ k) (splice z e τ k))
      (Ioc (splice a b τ l) (splice z e τ l)) := by
  intro k l hkl
  cases k with
  | inl k =>
    cases l with
    | inl l => exact hold (by simpa using hkl)
    | inr l =>
      apply Set.disjoint_left.mpr
      rintro t ⟨_,ht⟩ ⟨hl,_⟩
      change t ≤ z k at ht
      change τ+b l < t at hl
      linarith [hz k,hb l]
  | inr k =>
    cases l with
    | inl l =>
      apply Set.disjoint_left.mpr
      rintro t ⟨hk,_⟩ ⟨_,ht⟩
      change t ≤ z l at ht
      change τ+b k < t at hk
      linarith [hz l,hb k]
    | inr l =>
      apply Set.disjoint_left.mpr
      rintro t ⟨hk1,hk2⟩ ⟨hl1,hl2⟩
      change τ+b k < t at hk1
      change t ≤ τ+e k at hk2
      change τ+b l < t at hl1
      change t ≤ τ+e l at hl2
      exact Set.disjoint_left.mp (hnew (by simpa using hkl))
        (show t-τ ∈ Ioc (b k) (e k) by constructor <;> linarith)
        (show t-τ ∈ Ioc (b l) (e l) by constructor <;> linarith)

theorem splice_before (a z : Fin K → ℝ) (b e : Fin J → ℝ)
    (v : Fin K → Fin N → ℝ) (w : Fin J → Fin N → ℝ) (τ t : ℝ)
    (ha : ∀ k, a k ≤ z k) (hb : ∀ j, b j ≤ e j) (hb0 : ∀ j, 0 ≤ b j) (ht : t ≤ τ) :
    stepSignal (pulseCut (splice a b τ) (splice z e τ)) (pulseJump (Sum.elim v w)) t =
      stepSignal (pulseCut a z) (pulseJump v) t := by
  funext i
  rw [pulse_steps _ _ _ (splice_order a z b e τ ha hb),Fintype.sum_sum_type,
    pulse_steps a z v ha]
  simp only [splice,Sum.elim_inl,Sum.elim_inr]
  have hn : ∀ j, ¬ t ∈ Ioc (τ+b j) (τ+e j) := by
    intro j hj
    linarith [hj.1,hb0 j]
  simp only [hn,ite_false,Finset.sum_const_zero,add_zero]
  rfl

theorem splice_after (a z : Fin K → ℝ) (b e : Fin J → ℝ)
    (v : Fin K → Fin N → ℝ) (w : Fin J → Fin N → ℝ) (τ t : ℝ)
    (ha : ∀ k, a k ≤ z k) (hb : ∀ j, b j ≤ e j) (hz : ∀ k, z k ≤ τ) (ht : τ < t) :
    stepSignal (pulseCut (splice a b τ) (splice z e τ)) (pulseJump (Sum.elim v w)) t =
      stepSignal (pulseCut b e) (pulseJump w) (t-τ) := by
  funext i
  rw [pulse_steps _ _ _ (splice_order a z b e τ ha hb),Fintype.sum_sum_type,
    pulse_steps b e w hb]
  simp only [splice,Sum.elim_inl,Sum.elim_inr]
  have hn : ∀ k, ¬ t ∈ Ioc (a k) (z k) := by
    intro k hk
    linarith [hk.2,hz k]
  simp only [hn,ite_false,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have he : t ∈ Ioc (τ+b j) (τ+e j) ↔ t-τ ∈ Ioc (b j) (e j) := by
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  change (if t ∈ Ioc (τ+b j) (τ+e j) then w j i else 0) = _
  simp only [he]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem delayed_training (P : Flat.Parameters N) (B : EquationGround Ω (Flat.Coord N))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime B.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (a z : Fin K → ℝ) (v : Fin K → Fin N → ℝ)
    (b e : Fin J → ℝ) (w : Fin J → Fin N → ℝ)
    (L : ℝ) (cue : Fin N) (address : Fin N → Fin N) (U : ℝ) (hσ : P.activity.σ ≤ U)
    (hv : ∀ k i, 0 ≤ v k i ∧ v k i ≤ U) (hw : ∀ k i, 0 ≤ w k i ∧ w k i ≤ U)
    (ha : ∀ k, a k ≤ z k) (hb : ∀ j, b j ≤ e j)
    (had : Pairwise fun k l ↦ Disjoint (Ioc (a k) (z k)) (Ioc (a l) (z l)))
    (hbd : Pairwise fun k l ↦ Disjoint (Ioc (b k) (e k)) (Ioc (b l) (e l)))
    (hz : ∀ ω k, z k ≤ τ ω) (hb0 : ∀ j, 0 ≤ b j)
    (t : ℝ) (hist : FiniteActionHistory (Fin N)) (ω : Ω) (ht : t ≤ (τ ω : ℝ) + L) :
    strictPastInput (delayedWorld P B τ hτ a z v b e w L cue address U hσ hv hw).world t hist ω =
      stepSignal (pulseCut (splice a b (τ ω)) (splice z e (τ ω))) (pulseJump (Sum.elim v w)) t := by
  by_cases ht0 : t ≤ τ ω
  · rw [splice_before a z b e v w (τ ω) t ha hb hb0 ht0,
      delayed_prefix P B τ hτ a z v b e w L cue address U hσ hv hw t hist hist ω ht0]
    exact Calendar.world_read P B a z v (fun k i ↦ (hv k i).1) ha had t hist ω
  · have ht0' := lt_of_not_ge ht0
    rw [splice_after a z b e v w (τ ω) t ha hb (hz ω) ht0']
    exact delayed_loading P B τ hτ a z v b e w L cue address U hσ hv hw hb hbd t hist ω ht0' ht

end
end MindFormal.PageReductions.Role
