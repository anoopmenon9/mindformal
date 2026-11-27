import MindFormal.Tools.A630TwoRaces.Calculus
import MindFormal.Run.GroupsWorld.Admission
import MindFormal.Run.PhysicalNativeReads
import MindFormal.Equations.FirstCrossing
set_option linter.style.header false

/-! Full-coefficient adapters for TR1.5--6 and TR1.21--23. All coordinates,
the complete pool, both relation writers and the moving surprise remain. -/
namespace MindFormal.A630TwoRaces
noncomputable section
open Set GroupsWorld
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

def rowBracket (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) : ℝ :=
  (1 - d.β) * d.presence (mindTrace s j) *
    (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l) +
      d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)

def gainAt (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) : ℝ := d.gain (fun a b ↦ |assembledResidual d u s a b|)

theorem relation_coefficient (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift d u q s (.inl (i, j)) = rowBracket d u q s i j * gainAt d u s := rfl

theorem onset_writers (d : MindDriftData (Fin N) n T Λ) (u q q' : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) :
    (∀ i j, assembledDrift d u q' s (.inl (i, j)) - assembledDrift d u q s (.inl (i, j)) =
      (1 - d.β) * d.presence (mindTrace s j) *
        (d.drive (u i) (q' i) (mindValue s i) - d.drive (u i) (q i) (mindValue s i)) *
          gainAt d u s) ∧
    (∀ i b a, assembledDrift d u q' s (.inr (.inr (.inl (i, b, a)))) =
      assembledDrift d u q s (.inr (.inr (.inl (i, b, a))))) := by
  constructor
  · intro i j; simp only [relation_coefficient, rowBracket]; ring
  · intro i b a; rfl

theorem sigma_antitone {σ σ' g : ℝ} (hσ : 0 < σ) (hσσ' : σ ≤ σ')
    (K : Fin N → ℝ) (hK : ∀ i, 0 ≤ K i) (i : Fin N) :
    normalizedTarget σ' g K i ≤ normalizedTarget σ g K i := by
  apply max_le_max _ le_rfl
  apply sub_le_sub_right
  apply div_le_div_of_nonneg_left (hK i) (pool_pos σ K hσ hK)
  simpa [pool] using hσσ'

theorem g_antitone {σ g g' : ℝ} (hgg' : g ≤ g') (K : Fin N → ℝ) (i : Fin N) :
    normalizedTarget σ g' K i ≤ normalizedTarget σ g K i :=
  max_le_max (sub_le_sub_left hgg' _) le_rfl

theorem fixed_state_focus {σ g : ℝ} (hσ : 0 < σ) (K : Fin N → ℝ)
    (hK : ∀ j, 0 ≤ K j) (i : Fin N) {d : ℝ} (hd : 0 ≤ d) :
    let K' := Function.update K i (K i + d)
    pool σ K' = pool σ K + d ∧
      (0 ≤ normalizedTarget σ g K' i - normalizedTarget σ g K i ∧
        normalizedTarget σ g K' i - normalizedTarget σ g K i ≤
          d * (pool σ K - K i) / (pool σ K * (pool σ K + d))) ∧
      (∀ j, j ≠ i →
        -K j * d / (pool σ K * (pool σ K + d)) ≤
          normalizedTarget σ g K' j - normalizedTarget σ g K j ∧
        normalizedTarget σ g K' j - normalizedTarget σ g K j ≤ 0) := by
  classical
  dsimp only
  have hp : pool σ (Function.update K i (K i + d)) = pool σ K + d := by
    have he : Function.update K i (K i + d) = fun j ↦ K j + if j = i then d else 0 := by
      funext j
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
    rw [he]
    simp [pool, Finset.sum_add_distrib, add_assoc]
  have hle (j) : K j ≤ pool σ K := by
    have := Finset.single_le_sum (fun l _ ↦ hK l) (Finset.mem_univ j)
    dsimp [pool]; linarith
  refine ⟨hp, ?_, ?_⟩
  · simpa only [normalizedTarget, hp, Function.update_self] using
      (focus_fractions (g := g) (pool_pos σ K hσ hK) (hK i) (hle i) hd).1
  · intro j hj
    simpa only [normalizedTarget, hp, Function.update_of_ne hj] using
      (focus_fractions (g := g) (pool_pos σ K hσ hK) (hK j) (hle j) hd).2

theorem residual_at_balance (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (hr : ∀ i l, mindTrace s i l = mindActivity s i)
    (a : T) (b : Fin n) :
    assembledResidual d u s a b = d.reward u b -
      (∑ j, d.presence (mindTrace s j) * mindValue s j b a) / d.τ a := by
  have h0 (j) : assembledPresenceRate d s j = 0 := by simp [assembledPresenceRate, hr]
  simp only [assembledResidual, h0, zero_sub, neg_mul, Finset.sum_neg_distrib,
    div_mul_eq_mul_div, ← Finset.sum_div]
  ring

variable [Fintype T]

theorem full_drift_balance {I : EquationInstance N n T Λ J} (A : DeterministicAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, rowBracket I.drift u q s i j = 0) ∧
      (∀ i b a, I.presence (mindTrace s i) * I.response (fun b' ↦ I.drift.reward u b' -
        (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) / I.τ a) b = 0) := by
  have hM : 0 < gainAt I.drift u s := A.gain_positive _ (fun _ _ ↦ abs_nonneg _)
  constructor
  · intro h
    have hc (k) := congrFun h k
    have hr : ∀ i l, mindTrace s i l = mindActivity s i := by
      intro i l
      have hh : I.rate l * (mindActivity s i - mindTrace s i l) = 0 :=
        hc (.inr (.inr (.inr (i, l))))
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (A.rate_positive l).ne')).symm
    refine ⟨?_, hr, ?_, ?_⟩
    · intro i
      have hh : I.activity.ν * (normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift u q s) i - mindActivity s i) = 0 := hc (.inr (.inl i))
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left I.activity.ν_pos.ne')).symm
    · intro i j
      exact (mul_eq_zero.mp (show rowBracket I.drift u q s i j * gainAt I.drift u s = 0
        from hc (.inl (i, j)))).resolve_right hM.ne'
    · intro i b a
      have hh : I.presence (mindTrace s i) * I.η b *
          I.response (assembledResidual I.drift u s a) b = 0 := hc (.inr (.inr (.inl (i, b, a))))
      have he : assembledResidual I.drift u s a = fun b' ↦ I.drift.reward u b' -
          (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) / I.τ a :=
        funext fun b' ↦ residual_at_balance I.drift u s hr a b'
      rw [he] at hh
      have hh' : I.η b * (I.presence (mindTrace s i) * I.response
          (fun b' ↦ I.drift.reward u b' -
            (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) / I.τ a) b) = 0 := by
        linear_combination hh
      exact (mul_eq_zero.mp hh').resolve_left (A.learning_positive b).ne'
  · rintro ⟨hx, hr, hW, hv⟩
    funext k
    rcases k with ⟨i, j⟩ | (i | (⟨i, b, a⟩ | ⟨i, l⟩))
    · rw [relation_coefficient, hW, zero_mul]; rfl
    · change I.activity.ν * (normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i - mindActivity s i) = 0
      rw [← hx, sub_self, mul_zero]
    · change I.presence (mindTrace s i) * I.η b *
          I.response (assembledResidual I.drift u s a) b = 0
      have he : assembledResidual I.drift u s a = fun b' ↦ I.drift.reward u b' -
          (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) / I.τ a :=
        funext fun b' ↦ residual_at_balance I.drift u s hr a b'
      rw [he]
      linear_combination I.η b * hv i b a
    · change I.rate l * (mindActivity s i - mindTrace s i l) = 0
      rw [hr, sub_self, mul_zero]

theorem positive_relation_row {I : EquationInstance N n T Λ J} (A : DeterministicAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s)
    (i : Fin N) (hi : 0 < mindActivity s i) :
    (∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) ↔
      ∀ j, mindRelation s i j = solvedRow I.β (mindActivity s i)
        (I.presence (mindTrace s j)) (∑ l, I.presence (mindTrace s l) * mindActivity s l)
        (I.drive (u i) (q i) (mindValue s i)) := by
  have hM : gainAt I.drift u s ≠ 0 := (A.gain_positive _ (fun _ _ ↦ abs_nonneg _)).ne'
  simp only [relation_coefficient, mul_eq_zero, hM, or_false]
  exact solved_row_balance _ _ _ A.binding_positive A.binding_lt_one hi
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (A.presence_nonnegative _ (hs.2 j)) (hs.1 j))

theorem injective_value_balance {I : EquationInstance N n T Λ J}
    (A : DeterministicAdmission I) (s : MindState (Fin N) n T Λ) (a : T)
    (r : Fin n → ℝ) (hp : ∃ i, 0 < I.presence (mindTrace s i))
    (hk : Function.Injective I.response) :
    (∀ i b, I.presence (mindTrace s i) * I.η b *
      I.response (fun b' ↦ r b' - (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) /
        I.τ a) b = 0) ↔
      ∀ b, (∑ j, I.presence (mindTrace s j) * mindValue s j b a) = I.τ a * r b := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hp
    have hz : I.response (fun b' ↦ r b' -
        (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) / I.τ a) = I.response 0 := by
      rw [A.response_zero]
      funext b
      exact (mul_eq_zero.mp (h i b)).resolve_left (mul_pos hi (A.learning_positive b)).ne'
    have hz' := hk hz
    intro b
    have hb := congrFun hz' b
    dsimp only [Pi.zero_apply] at hb
    have he := (div_eq_iff (A.horizon_positive a).ne').mp (sub_eq_zero.mp hb).symm
    simpa only [mul_comm] using he
  · intro h i b
    have hz : (fun b' ↦ r b' -
        (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) / I.τ a) = 0 := by
      funext b'; rw [h, mul_div_cancel_left₀ _ (A.horizon_positive a).ne', sub_self]; rfl
    rw [hz, A.response_zero, Pi.zero_apply, mul_zero]

theorem value_writer_sign {I : EquationInstance N n T Λ J} (A : DeterministicAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T)
    (hi : 0 < I.presence (mindTrace s i)) :
    let D := assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a))))
    (0 < D ↔ 0 < I.response (assembledResidual I.drift u s a) b) ∧
    (D < 0 ↔ I.response (assembledResidual I.drift u s a) b < 0) ∧
    (D = 0 ↔ I.response (assembledResidual I.drift u s a) b = 0) := by
  have hp := mul_pos hi (A.learning_positive b)
  refine ⟨mul_pos_iff_of_pos_left hp, ?_, mul_eq_zero_iff_left hp.ne'⟩
  constructor
  · intro h
    by_contra hn
    have hb : 0 ≤ I.response (assembledResidual I.drift u s a) b := le_of_not_gt hn
    exact (not_lt_of_ge (mul_nonneg hp.le hb)) h
  · exact mul_neg_of_pos_of_neg hp

theorem zero_relation_row {I : EquationInstance N n T Λ J} (A : DeterministicAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N)
    (hi : mindActivity s i = 0) :
    (∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) ↔
      (∀ j, I.presence (mindTrace s j) = 0) ∨
        (∑ l, mindRelation s i l * mindActivity s l) =
          I.drive (u i) (q i) (mindValue s i) := by
  have hM : gainAt I.drift u s ≠ 0 := (A.gain_positive _ (fun _ _ ↦ abs_nonneg _)).ne'
  have hβ : (1 : ℝ) ≠ I.drift.β := ne_of_gt A.binding_lt_one
  simp only [relation_coefficient, rowBracket, hi, mul_zero, zero_mul,
    add_zero, mul_eq_zero, hM, or_false, sub_eq_zero, hβ, false_or]
  constructor
  · intro h
    by_cases he : I.drive (u i) (q i) (mindValue s i) =
        ∑ l, mindRelation s i l * mindActivity s l
    · exact Or.inr he.symm
    · exact Or.inl fun j ↦ (h j).resolve_right he
  · rintro (h | h) j
    · exact Or.inl (h j)
    · exact Or.inr h.symm

theorem native_value_balance {I : EquationInstance N n T Λ J}
    (A : DeterministicAdmission I) (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hr : ∀ i l, mindTrace s i l = mindActivity s i) (a : T)
    (hp : ∃ i, 0 < I.presence (mindTrace s i)) (hk : Function.Injective I.response) :
    (∀ i b, assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) = 0) ↔
      ∀ b, (∑ j, I.presence (mindTrace s j) * mindValue s j b a) =
        I.τ a * I.drift.reward u b := by
  have he : assembledResidual I.drift u s a = fun b' ↦ I.drift.reward u b' -
      (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) / I.τ a :=
    funext fun b' ↦ residual_at_balance I.drift u s hr a b'
  change (∀ i b, I.presence (mindTrace s i) * I.η b *
    I.response (assembledResidual I.drift u s a) b = 0) ↔ _
  rw [he]
  exact injective_value_balance A s a (I.drift.reward u) hp hk

end
end MindFormal.A630TwoRaces
