import MindTag
import MindFormal.Run.A881AcquiredRoutes.Contracts
set_option linter.style.header false

/-! The held, frozen acquired-bank comparison has the full moving pool.
The native records and causal input are constructed from its path; the
atlas states the printed branch validity and complete coverage conditions.
-/
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set Filter
open scoped Topology

/-- 11.6.2, L884. Every valid held-cue cell, including the final endpoint,
is the augmented matrix exponential with its entering activity. Its
physical clock is log(V)/ν, strictly increasing with derivative P/ν and
P≥σ, and its inactive coordinates retain entering activity divided by V.
The native atlas cuts at all input, sign, IV/V and expiry changes; adjoining
cells restart at the same continuous state. The bank is frozen only for
this explicitly declared comparison. -/
@[clause "11.6" 2]
theorem result_11_6_2_L884 {N : ℕ} {D : NativeComparison N} {S : Type*}
    (A : NativeAtlas D S) : R2Calculation A :=
  native_R2 A

/-- 11.6.3, L884. On a finite valid itinerary the least segment contact
is exactly the first actual awareness contact. Closed contacts cover
tangencies, final endpoints and already-above entries. The actual IV/V
races determine maximum/priority, refractory releases, q and the strict
past world input. Equal awareness times remain simultaneous awareness.
At an accumulation of cells, branch values tend to the actual continuous
state, without asserting a finite root list there. -/
@[clause "11.6" 3]
theorem result_11_6_3_L884 {N : ℕ} {D : NativeComparison N} {S : Type*}
    (A : NativeAtlas D S) : (∀ [Finite S], R3Calculation A) ∧
      ∀ {S' : Type*} (C : NativeAtlas D S') (s : ℕ → S') (ℓ : ℕ → ℝ),
        (∀ k, ℓ k ∈ Icc (0 : ℝ) (((C.cell (s k)).held.segment D.continuous).length)) →
        ∀ τ, Tendsto (fun k =>
          ((C.cell (s k)).held.segment D.continuous).clock (ℓ k)) atTop (𝓝 τ) →
          Tendsto (fun k => (C.cell (s k)).held.branch.x (ℓ k)) atTop (𝓝 (D.x τ)) :=
  by
    refine ⟨native_R3 A, ?_⟩
    intro S' C s ℓ hℓ τ ht
    exact C.accumulation_values s ℓ hℓ τ ht

/-- 11.6.4, L884. A previously unaware content has no awareness hit in
any declared continuation or duration exactly when Uᵢ−αV is strictly
negative on every closed valid segment. Whole-interval atlas coverage
includes entry, terminal and accumulation points. The result quantifies
over the entire allowed protocol family, with no holdability assumption
and no substitution of a non-strict supremum test. -/
@[clause "11.6" 4]
theorem result_11_6_4_L884 {N : ℕ} {P : Type*} {S : P → Type*}
    (D : P → NativeComparison N) (A : ∀ p, NativeAtlas (D p) (S p))
    (i : Fin N) (α : ℝ) :
    (¬ ∃ p t, t ∈ Icc (0 : ℝ) (D p).H ∧ α ≤ (D p).x t i) ↔
      ∀ p s ℓ, ℓ ∈ Icc (0 : ℝ) (((A p).cell s).held.segment (D p).continuous).length →
        ((A p).cell s).held.branch.F i α ℓ < 0 :=
  native_all_continuations_foreclosure D A i α

end
end MindFormal.A881AcquiredRoutes
