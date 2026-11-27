import MindFormal.Example.ChoicePreparations.PoolAlgebra

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Pool
noncomputable section
open Set
open scoped BigOperators

/-- The full-pool cross-product gap, with one common support and
requirement per retained content. Equality and zero targets are retained. -/
theorem full_gap {N : ℕ} (σ g : ℝ) (load : Fin N → ℝ) (needs : Fin N → ℝ)
    (M H : Fin N) (hP : 0<pool σ load)
    (hM : 0≤load M/pool σ load-g) (hH : 0≤load H/pool σ load-g) :
    needs H*normalizedTarget σ g load M-needs M*normalizedTarget σ g load H=
      difference (needs M) (needs H) (load M) (load H) g (pool σ load)/pool σ load := by
  rw [normalizedTarget,max_eq_left hM,normalizedTarget,max_eq_left hH]
  unfold difference
  field_simp
  ring

/-- Every nonretained rival keeps its own finite comparison test. The
retained pair's two strict inequalities are derived from PI6.1 and the
complete error margins, so a pool crossing alone is never called a win. -/
theorem full_pairs {N : ℕ} (σ g : ℝ) (load : Bool → Fin N → ℝ)
    (needs : Fin N → ℝ) (M H : Fin N) (e : Bool → ℝ)
    (hP : ∀ m, 0<pool σ (load m))
    (hwinner : ∀ m, 0<normalizedTarget σ g (load m) (if m then H else M))
    (left : 0<normalizedTarget σ g (load false) H →
      e false*(normalizedTarget σ g (load false) M+normalizedTarget σ g (load false) H)<
      difference (needs M) (needs H) (load false M) (load false H) g (pool σ (load false))/
        pool σ (load false))
    (right : 0<normalizedTarget σ g (load true) M →
      e true*(normalizedTarget σ g (load true) M+normalizedTarget σ g (load true) H)<
      -(difference (needs M) (needs H) (load true M) (load true H) g (pool σ (load true))/
        pool σ (load true)))
    (mask : Fin N → Bool)
    (other : ∀ m j, j≠M → j≠H → mask j=true → 0<normalizedTarget σ g (load m) j →
      (needs (if m then H else M)+e m)*normalizedTarget σ g (load m) j<
        (needs j-e m)*normalizedTarget σ g (load m) (if m then H else M)) :
    ∀ m j, j≠(if m then H else M) → mask j=true → 0<normalizedTarget σ g (load m) j →
      (needs (if m then H else M)+e m)*normalizedTarget σ g (load m) j<
        (needs j-e m)*normalizedTarget σ g (load m) (if m then H else M) := by
  have raw {m i} (ht : 0<normalizedTarget σ g (load m) i) :
      0≤load m i/pool σ (load m)-g :=
    ((lt_max_iff.mp ht).resolve_right (lt_irrefl 0)).le
  intro m j hj hjm hT
  cases m
  · by_cases hjH : j=H
    · subst j
      simp only [Bool.false_eq_true,ite_false] at *
      have hf := full_gap σ g (load false) needs M H (hP false)
        (raw (hwinner false)) (raw hT)
      have hleft := left hT
      nlinarith
    · exact other false j hj hjH hjm hT
  · by_cases hjM : j=M
    · subst j
      simp only [ite_true] at *
      have ht := full_gap σ g (load true) needs M H (hP true)
        (raw hT) (raw (hwinner true))
      have hright := right hT
      nlinarith
    · exact other true j hjM hj hjm hT

end
end MindFormal.ChoicePreparations.Pool
