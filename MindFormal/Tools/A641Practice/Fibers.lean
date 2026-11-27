import Mathlib

set_option linter.style.header false

namespace MindFormal.A641Practice
noncomputable section
open Set

/-- Identification relative to the declared compatible preparations and
the complete observation instrument, which may itself be a probability law. -/
def Identifies {M Y R : Type*} (compatible : Set M) (performance : M → Y)
    (readiness : M → R) : Prop :=
  ∃ decode : Y → R, ∀ m ∈ compatible, decode (performance m) = readiness m

theorem identification_iff_constant_on_fibers {M Y R : Type*} [Nonempty R]
    (compatible : Set M) (performance : M → Y) (readiness : M → R) :
    Identifies compatible performance readiness ↔
      ∀ m ∈ compatible, ∀ m' ∈ compatible,
        performance m = performance m' → readiness m = readiness m' := by
  classical
  constructor
  · rintro ⟨decode,h⟩ m hm m' hm' he
    rw [← h m hm, ← h m' hm', he]
  · intro h
    let decode : Y → R := fun y ↦
      if hy : ∃ m ∈ compatible, performance m = y then
        readiness hy.choose else Classical.choice inferInstance
    refine ⟨decode,fun m hm ↦ ?_⟩
    have hy : ∃ m' ∈ compatible, performance m' = performance m := ⟨m,hm,rfl⟩
    simp only [decode, dite_eq_left hy]
    exact h _ hy.choose_spec.1 m hm hy.choose_spec.2

theorem separating_read_obstructs_identification {M Y R : Type*} [Nonempty R]
    {compatible : Set M} {performance : M → Y} {readiness : M → R}
    {m m' : M} (hm : m ∈ compatible) (hm' : m' ∈ compatible)
    (he : performance m = performance m') (hr : readiness m ≠ readiness m') :
    ¬Identifies compatible performance readiness := by
  intro hi
  exact hr ((identification_iff_constant_on_fibers _ _ _).mp hi m hm m' hm' he)

end
end MindFormal.A641Practice
