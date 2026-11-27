import MindFormal.Tools.A705SharedDescriptions.Projection
import MindFormal.Tools.A705SharedDescriptions.Carvings

set_option linter.style.header false
set_option linter.style.longLine false

/-! Two small witnesses for 19.29 part 3. The two-bit conjunction lies in the
pooled description space but not in the sum of the two private spaces (the
join carries an interaction). A partner feature outside the recipient's span
gives zero exact gain for a target the recipient already recovers. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section

/-- The conjunction `PQ` on two bits. -/
def twoBitAnd : Bool × Bool → ℝ := fun p ↦ if p.1 && p.2 then 1 else 0

theorem twoBitAnd_pooled :
    twoBitAnd ∈ blockSpace (pooledCarving (Setoid.ker (Prod.fst : Bool × Bool → Bool))
      (Setoid.ker Prod.snd)) := by
  intro z z' h
  obtain ⟨h1, h2⟩ := h
  have : z = z' := Prod.ext h1 h2
  rw [this]

theorem twoBitAnd_not_sum :
    twoBitAnd ∉ blockSpace (Setoid.ker (Prod.fst : Bool × Bool → Bool)) ⊔
      blockSpace (Setoid.ker (Prod.snd : Bool × Bool → Bool)) := by
  intro h
  obtain ⟨g, hg, k, hk, hgk⟩ := Submodule.mem_sup.mp h
  have e : ∀ p, g p + k p = twoBitAnd p := fun p ↦ congrFun hgk p
  have g1 : g (true, true) = g (true, false) := hg (show (true, true).1 = (true, false).1 from rfl)
  have g0 : g (false, true) = g (false, false) := hg (show (false, true).1 = (false, false).1 from rfl)
  have k1 : k (true, true) = k (false, true) := hk (show (true, true).2 = (false, true).2 from rfl)
  have k0 : k (true, false) = k (false, false) := hk (show (true, false).2 = (false, false).2 from rfl)
  have a := e (true, true)
  have b := e (true, false)
  have c := e (false, true)
  have d := e (false, false)
  simp only [twoBitAnd, Bool.and_self, Bool.and_false, Bool.false_and, ite_true,
    Bool.false_eq_true, ite_false] at a b c d
  linarith

/-- The recipient's span `ℝe₀` in the plane. -/
def privateSpan : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {EuclideanSpace.single 0 1}

/-- A partner feature `e₁`, outside the recipient's span. -/
def privateFeature : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 1 1

/-- A target `e₀` the recipient already recovers. -/
def privateTarget : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

theorem privateTarget_mem : privateTarget ∈ privateSpan :=
  Submodule.mem_span_singleton_self _

theorem privateFeature_ne : residFeature privateSpan privateFeature () ≠ 0 := by
  have hperp : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ privateSpanᗮ := by
    rw [privateSpan, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [EuclideanSpace.inner_single_left]
  have h0 : privateSpan.starProjection (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 :=
    by rw [Submodule.starProjection_apply_eq_zero_iff]; exact hperp
  simp only [residFeature, privateFeature, h0, sub_zero]
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp at this

end
end MindFormal.A705SharedDescriptions
