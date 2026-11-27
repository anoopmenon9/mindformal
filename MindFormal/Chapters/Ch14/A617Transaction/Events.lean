import MindTag
import MindFormal.Run.A617Transaction.Events
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade
open CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := Fin N) (N := M) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0}

/-- TX1.10: complete evolving-reference drift, original rows, floor and
one run bill derive all tested first-act labels and brackets. The state
radius is a proof enclosure, with no physical regulator there. -/
@[clause "17.10" 20]
theorem result_17_10_20_L619 (a : Fin N) (C : CorridorControl E a H)
    {K : Type*} (index : K → ℕ) (winner : K → Fin (M a)) (entry deadline : K → ℝ)
    (Q : ∀ ω ∈ C.enclosure, ∀ k,
      FirstReferenceMargins C ω (index k) (winner k) (entry k) (deadline k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.enclosure ∧
      1-C.failure ≤ μ.real good ∧ ∀ ω ∈ good, C.Tube ω ∧
        ∀ k, FirstMark (nativeHistories E.observed H ω) a (index k) (winner k) (entry k) (deadline k) := by
  obtain ⟨good,hgm,hgc,hp,ht⟩ := C.certificate
  exact ⟨good,hgm,hgc,hp,fun ω hω ↦ ⟨ht ω hω,
    fun k ↦ ((Q ω (hgc hω) k).native (ht ω hω)).mark⟩⟩

/-- TR4.3: one full-state battery simultaneously produces every actual
quote, seller assent and buyer assent. Every earlier act and all rivals
are certified by reference inequalities. Legal settlement then follows
from the original F4 ledger, while the continuation keeps all its writers. -/
@[clause "17.19" 3]
theorem result_17_19_3_L619
    (C : ∀ a, CorridorControl E a H) (cap : Set Ω) (hm : MeasurableSet cap)
    {ε : ℝ} (hp : 1-ε ≤ μ.real cap) (hc : ∀ a, cap ⊆ (C a).enclosure)
    {Offer : Type*} (offers : Offer → Ticket M)
    (T : ∀ ω ∈ cap, ∀ k, TicketReferenceMargins C ω (offers k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1-min 1 (ε+∑ a, ∑ c, CountableScopeRepair.rowPrice ((C a).allowance c)
        ((C a).rowBound c^2*(H:ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good, (∀ a, (C a).Tube ω) ∧ ∀ k,
        (offers k).Marks (nativeHistories E.observed H ω) ∧
        ∀ s : Ledger N, (offers k).represented=true → 0 ≤ (offers k).price →
          (offers k).seller.val ∈ s.holders → (offers k).buyer.val ∉ s.holders →
          (offers k).price ≤ s.cash (offers k).buyer →
          ((offers k).settle (nativeHistories E.observed H ω) s).holders=
            transfer s.holders (offers k).seller.val (offers k).buyer.val := by
  obtain ⟨good,hgm,hgc,hp',ht⟩ := finite_native_common (fun _ : Fin N ↦ E) id H C cap hm hp hc
  refine ⟨good,hgm,hgc,hp',?_⟩
  intro ω hω
  have ht' : ∀ a, (C a).Tube ω := fun a ↦ (ht ω hω a).2.1
  refine ⟨ht',?_⟩
  intro k
  have hm' := (T ω (hgc hω) k).native ht'
  exact ⟨hm'.marks,fun s hr hp hs hb hf ↦ hm'.executes s hr hp hs hb hf⟩

end
end MindFormal.A617Transaction
