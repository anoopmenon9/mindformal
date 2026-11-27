import MindFormal.Tools.CompanionTransactions.FiniteHitting

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set
open scoped ENNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {Q : Type*}

def reachable (P : Q → Q → ℝ≥0∞) (x : Q) : Set Q :=
  {y | ∃ n, supportPath P n x y}

theorem reachable_self (P : Q → Q → ℝ≥0∞) (x : Q) : x ∈ reachable P x := ⟨0, rfl⟩

theorem reachable_closed (P : Q → Q → ℝ≥0∞) (x : Q) : SupportClosed P (reachable P x) := by
  rintro y ⟨n, hn⟩ z hz
  exact ⟨n+1, supportPath_append P hn ⟨z, hz, rfl⟩⟩

theorem closed_path (P : Q → Q → ℝ≥0∞) {C : Set Q} (hc : SupportClosed P C)
    {x y : Q} (hx : x ∈ C) {n : ℕ} (hp : supportPath P n x y) : y ∈ C := by
  induction n generalizing x with
  | zero => exact (show x = y from hp) ▸ hx
  | succ n ih =>
    obtain ⟨z, hz, ht⟩ := hp
    exact ih (hc x hx z hz) ht

/-- In a finite support graph, recurrent closed classes are exactly
minimal nonempty closed sets. Communication is derived below. -/
def ClosedRecurrentClass (P : Q → Q → ℝ≥0∞) (C : Finset Q) : Prop :=
  C.Nonempty ∧ SupportClosed P (C : Set Q) ∧
    ∀ D : Finset Q, D.Nonempty → SupportClosed P (D : Set Q) → D ⊆ C → C ⊆ D

theorem exists_closed_class (P : Q → Q → ℝ≥0∞) (B : Finset Q)
    (hb : B.Nonempty) (hc : SupportClosed P (B : Set Q)) :
    ∃ C ⊆ B, ClosedRecurrentClass P C := by
  let family : Finset (Finset Q) := B.powerset.filter
    (fun (D : Finset Q) ↦ D.Nonempty ∧ SupportClosed P (D : Set Q))
  have hf : family.Nonempty := ⟨B, by simp [family, hb, hc]⟩
  obtain ⟨C, hC, hmin⟩ := family.exists_min_image Finset.card hf
  have hC' : C ⊆ B ∧ C.Nonempty ∧ SupportClosed P (C : Set Q) := by
    simpa only [family, Finset.mem_filter, Finset.mem_powerset] using hC
  refine ⟨C, hC'.1, hC'.2.1, hC'.2.2, ?_⟩
  intro D hd hdc hsub
  have hdmem : D ∈ family := by
    simp only [family, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hsub.trans hC'.1, hd, hdc⟩
  have he : D = C := Finset.eq_of_subset_of_card_le hsub (hmin D hdmem)
  exact he ▸ Finset.Subset.refl C

theorem ClosedRecurrentClass.communicates (P : Q → Q → ℝ≥0∞)
    {C : Finset Q} (hc : ClosedRecurrentClass P C) {x y : Q} (hx : x ∈ C) (hy : y ∈ C) :
    y ∈ reachable P x := by
  let D := C.filter (fun z ↦ z ∈ reachable P x)
  have hD : D.Nonempty := ⟨x, by simp [D, reachable_self, hx]⟩
  have hsub : D ⊆ C := Finset.filter_subset _ _
  have hclosed : SupportClosed P (D : Set Q) := by
    intro z hz w hw
    exact Finset.mem_filter.mpr ⟨hc.2.1 z (hsub hz) w hw,
      reachable_closed P x z (Finset.mem_filter.mp hz).2 w hw⟩
  exact (Finset.mem_filter.mp (hc.2.2 D hD hclosed hsub hy)).2

theorem closed_class_disjoint (P : Q → Q → ℝ≥0∞) {A : Set Q}
    (ha : SupportClosed P A) {C : Finset Q} (hc : ClosedRecurrentClass P C)
    (hn : ¬ (C : Set Q) ⊆ A) : Disjoint (C : Set Q) A := by
  rw [Set.disjoint_left]
  intro x hx hxa
  let D := C.filter (· ∈ A)
  have hd : D.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hxa⟩⟩
  have hdc : SupportClosed P (D : Set Q) := by
    intro y hy z hz
    obtain ⟨hyc, hya⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hc.2.1 y hyc z hz, ha y hya z hz⟩
  have hsub := hc.2.2 D hd hdc (Finset.filter_subset _ _)
  exact hn (fun y hy ↦ (Finset.mem_filter.mp (hsub hy)).2)

end
end MindFormal.CompanionTransactions
