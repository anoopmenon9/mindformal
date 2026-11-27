import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.openClassical false

/-! Declared finite carvings and their block-function spaces (19.29, part 1
and MT1.4). A carving of a finite label set is a setoid; `P ≤ Q` says every
`P` block lies in a `Q` block (P refines Q). Mathlib's `⊔` on setoids is the
finest common coarsening (the source's meet `∧`, the common description) and
`⊓` the coarsest common refinement (the source's join `∨`, pooled records). -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Classical

variable {X : Type*}

/-- The block-function space of a declared carving: the real functions
constant on every block. -/
def blockSpace (P : Setoid X) : Submodule ℝ (X → ℝ) where
  carrier := {f | ∀ ⦃z z' : X⦄, P z z' → f z = f z'}
  add_mem' {f g} hf hg z z' h := by simp only [Pi.add_apply, hf h, hg h]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf z z' h := by simp only [Pi.smul_apply, hf h]

theorem mem_blockSpace {P : Setoid X} {f : X → ℝ} :
    f ∈ blockSpace P ↔ ∀ ⦃z z' : X⦄, P z z' → f z = f z' := Iff.rfl

/-- The common description: the finest common coarsening (source `∧`). -/
abbrev commonCarving (P Q : Setoid X) : Setoid X := P ⊔ Q

/-- The pooled description: the coarsest common refinement (source `∨`). -/
abbrev pooledCarving (P Q : Setoid X) : Setoid X := P ⊓ Q

/-- The indicator of the block of `z`. -/
def blockIndicator (P : Setoid X) (z : X) : X → ℝ := fun y ↦ if P z y then 1 else 0

theorem blockIndicator_mem (P : Setoid X) (z : X) : blockIndicator P z ∈ blockSpace P := by
  intro y y' h
  simp only [blockIndicator]
  have : P z y ↔ P z y' := ⟨fun h' ↦ P.trans h' h, fun h' ↦ P.trans h' (P.symm h)⟩
  simp only [this]

/-- MT1, part 1: refinement is exactly inclusion of block-function spaces. -/
theorem refines_iff_blockSpace_le (P Q : Setoid X) :
    P ≤ Q ↔ blockSpace Q ≤ blockSpace P := by
  constructor
  · intro h f hf z z' hzz
    exact hf (Setoid.le_def.mp h hzz)
  · intro h
    rw [Setoid.le_def]
    intro z z' hzz
    have hm := h (blockIndicator_mem Q z) hzz
    simp only [blockIndicator, Q.refl z, ↓reduceIte] at hm
    by_contra hn
    simp only [hn, ↓reduceIte] at hm
    exact one_ne_zero hm

/-- The common description space is the intersection of the private spaces
(MT1.4). -/
theorem blockSpace_common (P Q : Setoid X) :
    blockSpace (commonCarving P Q) = blockSpace P ⊓ blockSpace Q := by
  apply le_antisymm
  · exact le_inf ((refines_iff_blockSpace_le P _).mp le_sup_left)
      ((refines_iff_blockSpace_le Q _).mp le_sup_right)
  · intro f ⟨hP, hQ⟩ z z' h
    rw [commonCarving, Setoid.sup_eq_eqvGen] at h
    induction h with
    | rel a b hab => exact hab.elim (fun h ↦ hP h) (fun h ↦ hQ h)
    | refl => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Pooling two declared records gives the coarsest common refinement. -/
theorem pooled_records {YA YB : Type*} (RA : X → YA) (RB : X → YB) :
    Setoid.ker (fun z ↦ (RA z, RB z)) = pooledCarving (Setoid.ker RA) (Setoid.ker RB) := by
  ext z z'
  simp only [Setoid.ker_def, Prod.mk.injEq, Setoid.inf_def, Pi.inf_apply,
    inf_Prop_eq]

/-- Each private description lies in the pooled space. -/
theorem blockSpace_pooled (P Q : Setoid X) :
    blockSpace P ⊔ blockSpace Q ≤ blockSpace (pooledCarving P Q) :=
  sup_le ((refines_iff_blockSpace_le _ P).mp inf_le_left)
    ((refines_iff_blockSpace_le _ Q).mp inf_le_right)

variable [Fintype X]

/-- Every coarse block indicator is the sum of the indicators of the fine
blocks inside it (the capacity statement of the first ordering). -/
theorem blockIndicator_sum {P Q : Setoid X} (h : P ≤ Q) (z y : X) :
    blockIndicator Q z y = ∑ c ∈ (Finset.univ : Finset (Quotient P)).filter
      (fun c ↦ Q z c.out), (if (Quotient.mk P y : Quotient P) = c then 1 else 0) := by
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockIndicator]
  have hy : P (Quotient.mk P y).out y := Quotient.mk_out (s := P) y
  have hq : Q z (Quotient.mk P y).out ↔ Q z y :=
    ⟨fun h' ↦ Q.trans h' (Setoid.le_def.mp h hy),
      fun h' ↦ Q.trans h' (Q.symm (Setoid.le_def.mp h hy))⟩
  simp only [hq]

/-- The coarse quotient is the image of the fine one. -/
theorem card_quotient_le_of_le {P Q : Setoid X} (h : P ≤ Q) :
    Fintype.card (Quotient Q) ≤ Fintype.card (Quotient P) := by
  apply Fintype.card_le_of_surjective (Quotient.map' id fun _ _ hab ↦ Setoid.le_def.mp h hab)
  intro c
  induction c using Quotient.inductionOn with
  | h z => exact ⟨Quotient.mk P z, rfl⟩

/-- A coarsening with as many blocks is the same carving. -/
theorem eq_of_le_of_card {P Q : Setoid X} (h : P ≤ Q)
    (hc : Fintype.card (Quotient Q) = Fintype.card (Quotient P)) : Q ≤ P := by
  let f : Quotient P → Quotient Q := Quotient.map' id fun _ _ hab ↦ Setoid.le_def.mp h hab
  have hs : Function.Surjective f := by
    intro c
    induction c using Quotient.inductionOn with
    | h z => exact ⟨Quotient.mk P z, rfl⟩
  have hi : Function.Injective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs, hc.symm⟩ |>.1
  rw [Setoid.le_def]
  intro z z' hzz
  have : f (Quotient.mk P z) = f (Quotient.mk P z') := Quotient.sound hzz
  exact Quotient.exact (hi this)

/-- The dimension of a carving's description space is its block count. -/
def blockEquiv (P : Setoid X) : blockSpace P ≃ₗ[ℝ] (Quotient P → ℝ) where
  toFun f c := f.1 c.out
  invFun g := ⟨fun z ↦ g (Quotient.mk P z), fun _ _ h ↦ congrArg g (Quotient.sound h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext z
    exact f.2 (Quotient.mk_out (s := P) z)
  right_inv g := by
    ext c
    simp

theorem finrank_blockSpace (P : Setoid X) :
    Module.finrank ℝ (blockSpace P) = Fintype.card (Quotient P) := by
  rw [(blockEquiv P).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- MT1.4's counts: the common dimension is at most the smaller private
count, with equality exactly when one carving refines the other. -/
theorem common_card (P Q : Setoid X) :
    Fintype.card (Quotient (commonCarving P Q)) ≤
        min (Fintype.card (Quotient P)) (Fintype.card (Quotient Q)) ∧
      (Fintype.card (Quotient (commonCarving P Q)) =
          min (Fintype.card (Quotient P)) (Fintype.card (Quotient Q)) ↔ P ≤ Q ∨ Q ≤ P) := by
  have h₁ := card_quotient_le_of_le (le_sup_left : P ≤ P ⊔ Q)
  have h₂ := card_quotient_le_of_le (le_sup_right : Q ≤ P ⊔ Q)
  refine ⟨le_min h₁ h₂, ⟨fun he ↦ ?_, fun h ↦ ?_⟩⟩
  · rcases le_total (Fintype.card (Quotient P)) (Fintype.card (Quotient Q)) with hpq | hpq
    · rw [min_eq_left hpq] at he
      exact Or.inr (le_sup_right.trans (eq_of_le_of_card le_sup_left he))
    · rw [min_eq_right hpq] at he
      exact Or.inl (le_sup_left.trans (eq_of_le_of_card le_sup_right he))
  · rcases h with h | h
    · rw [commonCarving, sup_eq_right.mpr h, min_eq_right (card_quotient_le_of_le h)]
    · rw [commonCarving, sup_eq_left.mpr h, min_eq_left (card_quotient_le_of_le h)]

end
end MindFormal.A705SharedDescriptions
