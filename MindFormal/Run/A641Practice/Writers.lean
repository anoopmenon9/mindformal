import MindFormal.Equations.AssembledDrift

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

def fullRelationBracket (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) : ℝ :=
  (1-d.β)*d.presence (mindTrace s j)*
    (d.drive (u i) (q i) (mindValue s i)-∑ l, mindRelation s i l*mindActivity s l)+
      d.β*mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j)

def fullValueLesson (d : MindDriftData C n T Λ) (u : C → ℝ)
    (s : MindState C n T Λ) (i : C) (b : Fin n) (a : T) : ℝ :=
  d.presence (mindTrace s i)*d.response (assembledResidual d u s a) b

theorem learning_rate_difference (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (b : Fin n) (a : T) (η' : Fin n → ℝ) :
    assembledDrift {d with η := η'} u q s (.inr (.inr (.inl (i,b,a))))-
      assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))) =
      (η' b-d.η b)*fullValueLesson d u s i b a := by
  have hres : assembledResidual {d with η := η'} u s a = assembledResidual d u s a := by
    funext b; rfl
  dsimp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, fullValueLesson]
  rw [hres]
  ring

/-- Changing positive element rates preserves the complete instantaneous
zero-drift equations. All residuals, other writers and target arguments
are computed from the same full state and received inputs. -/
theorem learning_rate_point_balance (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (η' : Fin n → ℝ)
    (hη : ∀ b, 0 < d.η b) (hη' : ∀ b, 0 < η' b) :
    assembledDrift {d with η := η'} u q s = 0 ↔ assembledDrift d u q s = 0 := by
  have hres (a : T) : assembledResidual {d with η := η'} u s a =
      assembledResidual d u s a := by funext b; rfl
  constructor <;> intro h <;> funext c
  · have hc := congrFun h c
    rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
    · exact hc
    · exact hc
    · change d.presence (mindTrace s i)*η' b*
        d.response (assembledResidual {d with η := η'} u s a) b = 0 at hc
      rw [hres] at hc
      change d.presence (mindTrace s i)*d.η b*d.response (assembledResidual d u s a) b = 0
      have he : d.presence (mindTrace s i)*d.response (assembledResidual d u s a) b = 0 := by
        apply (mul_eq_zero.mp (show (d.presence (mindTrace s i)*
          d.response (assembledResidual d u s a) b)*η' b = 0 by nlinarith only [hc])).resolve_right
        exact (hη' b).ne'
      calc
        _ = (d.presence (mindTrace s i)*d.response (assembledResidual d u s a) b)*d.η b := by ring
        _ = 0 := by rw [he, zero_mul]
    · exact hc
  · have hc := congrFun h c
    rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
    · exact hc
    · exact hc
    · change d.presence (mindTrace s i)*d.η b*d.response (assembledResidual d u s a) b = 0 at hc
      change d.presence (mindTrace s i)*η' b*
        d.response (assembledResidual {d with η := η'} u s a) b = 0
      rw [hres]
      have he : d.presence (mindTrace s i)*d.response (assembledResidual d u s a) b = 0 := by
        apply (mul_eq_zero.mp (show (d.presence (mindTrace s i)*
          d.response (assembledResidual d u s a) b)*d.η b = 0 by nlinarith only [hc])).resolve_right
        exact (hη b).ne'
      calc
        _ = (d.presence (mindTrace s i)*d.response (assembledResidual d u s a) b)*η' b := by ring
        _ = 0 := by rw [he, zero_mul]
    · exact hc

theorem binding_derivative (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) :
    HasDerivAt (fun β ↦ assembledDrift {d with β := β} u q s (.inl (i,j)))
      (d.gain (fun a b ↦ |assembledResidual d u s a b|)*
        (mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j)-
          d.presence (mindTrace s j)*
            (d.drive (u i) (q i) (mindValue s i)-∑ l, mindRelation s i l*mindActivity s l))) d.β := by
  let Cj := d.presence (mindTrace s j)
  let Ei := d.drive (u i) (q i) (mindValue s i)-∑ l, mindRelation s i l*mindActivity s l
  let B := mindActivity s i*(Cj-mindRelation s i j)
  let M := d.gain (fun a b ↦ |assembledResidual d u s a b|)
  have hres (β : ℝ) (a : T) :
      assembledResidual {d with β := β} u s a = assembledResidual d u s a := by
    funext b; rfl
  have hfun : (fun β ↦ assembledDrift {d with β := β} u q s (.inl (i,j))) =
      (fun β ↦ ((1-β)*Cj*Ei+β*B)*M) := by
    funext β
    dsimp only [assembledDrift, Sum.elim_inl]
    simp_rw [hres]
    dsimp only [Cj, Ei, B, M]
    ring
  rw [hfun]
  change HasDerivAt (fun β ↦ ((1-β)*Cj*Ei+β*B)*M) (M*(B-Cj*Ei)) d.β
  convert ((((hasDerivAt_id d.β).const_sub 1).mul_const (Cj*Ei)).add
    ((hasDerivAt_id d.β).mul_const B)).mul_const M using 1
  · ext β; dsimp only [id_eq, Pi.add_apply]; ring
  · ring

/-- Continuous drift balance, with no claim about event consistency,
existence, convergence or a noisy stationary law. -/
theorem full_point_balance (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (hrate : ∀ l, 0 < d.rate l) (hη : ∀ b, 0 < d.η b)
    (hM : 0 < d.gain (fun a b ↦ |assembledResidual d u s a b|)) :
    assembledDrift d u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, fullRelationBracket d u q s i j = 0) ∧
      (∀ i b a, fullValueLesson d u s i b a = 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hi := congrFun h (.inr (.inl i))
      change d.activity.ν*(_-mindActivity s i) = 0 at hi
      have hz := (mul_eq_zero.mp hi).resolve_left d.activity.ν_pos.ne'
      linarith
    · intro i l
      have hi := congrFun h (.inr (.inr (.inr (i,l))))
      change d.rate l*(mindActivity s i-mindTrace s i l) = 0 at hi
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hrate l).ne')).symm
    · intro i j
      have hi := congrFun h (.inl (i,j))
      change fullRelationBracket d u q s i j * _ = 0 at hi
      exact (mul_eq_zero.mp hi).resolve_right hM.ne'
    · intro i b a
      have hi := congrFun h (.inr (.inr (.inl (i,b,a))))
      change d.presence (mindTrace s i)*d.η b*d.response (assembledResidual d u s a) b = 0 at hi
      have he : fullValueLesson d u s i b a*d.η b = 0 := by
        dsimp only [fullValueLesson]
        nlinarith only [hi]
      exact (mul_eq_zero.mp he).resolve_right (hη b).ne'
  · rintro ⟨hx, hr, hW, hv⟩
    funext c
    rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
    · change fullRelationBracket d u q s i j * _ = 0
      rw [hW, zero_mul]
    · change d.activity.ν*(_-mindActivity s i) = 0
      rw [← hx i, sub_self, mul_zero]
    · change d.presence (mindTrace s i)*d.η b*d.response (assembledResidual d u s a) b = 0
      calc
        _ = fullValueLesson d u s i b a*d.η b := by dsimp only [fullValueLesson]; ring
        _ = 0 := by rw [hv, zero_mul]
    · change d.rate l*(mindActivity s i-mindTrace s i l) = 0
      rw [hr, sub_self, mul_zero]

end
end MindFormal.A641Practice
