import MindFormal.Run.A641Practice.Writers
import MindFormal.Equations.AdmittedMind
import MindFormal.Tools.A705SharedDescriptions.RowAlgebra

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29 part 8 on the complete assembled drift of an admitted instance:
the II row balance and its degeneracies, the full continuous balance with
the value condition, the matched-state increments of MT1.22, and the local
directions of gain, learning rate, drive, focus and readouts. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Finset A641Practice

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

omit [Fintype T] [Fintype J] in
/-- The relation coordinate is the complete bracket times the common gain. -/
theorem relation_coordinate (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift d u q s (.inl (i, j)) =
      fullRelationBracket d u q s i j * d.gain (fun a b ↦ |assembledResidual d u s a b|) := rfl

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem bracket_row (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    fullRelationBracket d u q s i j = rowBracket d.β (d.drive (u i) (q i) (mindValue s i))
      (mindActivity s i) (fun j ↦ d.presence (mindTrace s j)) (mindActivity s) (mindRelation s i) j := by
  simp only [fullRelationBracket, rowBracket]

/-- The gain is positive at every argument of an admitted instance. -/
theorem gain_pos (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) :
    0 < I.drift.gain (fun a b ↦ |assembledResidual I.drift u s a b|) :=
  hI.gain_positive _ fun _ _ ↦ abs_nonneg _

/-- MT1.20 on the complete drift of an admitted instance at a physical state:
at positive receiver activity the row's drift vanishes exactly at the
balanced entries; at zero activity, with some positive presence, exactly when
the prediction meets the drive; with every presence zero, always. -/
theorem drift_row_balance (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i : Fin N) :
    (0 < mindActivity s i →
      ((∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) ↔
        ∀ j, mindRelation s i j = balancedEntry I.β (I.drive (u i) (q i) (mindValue s i))
          (mindActivity s i) (I.presence (mindTrace s j))
          (∑ l, I.presence (mindTrace s l) * mindActivity s l))) ∧
    (mindActivity s i = 0 → (∃ j, I.presence (mindTrace s j) ≠ 0) →
      ((∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) ↔
        ∑ l, mindRelation s i l * mindActivity s l = I.drive (u i) (q i) (mindValue s i))) ∧
    (mindActivity s i = 0 → (∀ j, I.presence (mindTrace s j) = 0) →
      ∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) := by
  have hM := gain_pos I hI u s
  have hzero : ∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0 ↔
      fullRelationBracket I.drift u q s i j = 0 := fun j ↦ by
    rw [relation_coordinate, mul_eq_zero, or_iff_left hM.ne']
  have hC : ∀ l, 0 ≤ I.presence (mindTrace s l) := fun l ↦
    hI.presence_nonnegative _ fun l' ↦ hs.2 l l'
  have hS : 0 ≤ ∑ l, I.presence (mindTrace s l) * mindActivity s l :=
    sum_nonneg fun l _ ↦ mul_nonneg (hC l) (hs.1 l)
  simp only [hzero, bracket_row]
  refine ⟨fun hx ↦ row_balance _ _ _ hI.binding_positive hI.binding_lt_one hx hS,
    fun hx hc ↦ ?_, fun hx hc ↦ ?_⟩
  · rw [hx]; exact (row_balance_zero _ _ _ hI.binding_lt_one).1 hc
  · rw [hx]; exact (row_balance_zero _ _ _ hI.binding_lt_one).2 hc

omit [Fintype T] [Fintype J] in
/-- At balanced traces the presence rate vanishes and the value surprise is
`κ(u_B) - Π(τ)/τ`. -/
theorem residual_at_balance (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (hr : ∀ i l, mindTrace s i l = mindActivity s i) (a : T) (b : Fin n) :
    assembledResidual d u s a b =
      d.reward u b - (∑ j, d.presence (mindTrace s j) * mindValue s j b a) / d.τ a := by
  have hrate : ∀ j, assembledPresenceRate d s j = 0 := fun j ↦ by
    simp only [assembledPresenceRate, hr, sub_self, mul_zero, sum_const_zero]
  simp only [assembledResidual, hrate, zero_sub, neg_mul, sum_neg_distrib, sum_div]
  rw [sub_eq_add_neg]
  congr 1
  refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
  ring

/-- MT1.21's value condition: with some positive presence and a response
whose only zero is zero, the value balance holds exactly when the value in
view equals `τ κ(u_B)` element by element. -/
theorem value_balance (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (hr : ∀ i l, mindTrace s i l = mindActivity s i)
    (hk : ∀ z, I.response z = 0 → z = 0) (hpos : ∃ i, I.presence (mindTrace s i) ≠ 0) :
    (∀ i b a, fullValueLesson I.drift u s i b a = 0) ↔
      ∀ a b, ∑ j, I.presence (mindTrace s j) * mindValue s j b a = I.τ a * I.drift.reward u b := by
  obtain ⟨i₀, hi₀⟩ := hpos
  constructor
  · intro h a b
    have hz : I.response (assembledResidual I.drift u s a) = 0 := by
      funext b'
      have := h i₀ b' a
      simp only [fullValueLesson] at this
      exact (mul_eq_zero.mp this).resolve_left hi₀
    have hδ := congrFun (hk _ hz) b
    rw [Pi.zero_apply, residual_at_balance _ _ _ hr] at hδ
    change I.drift.reward u b - (∑ j, I.presence (mindTrace s j) * mindValue s j b a) / I.τ a = 0 at hδ
    have hτ := (hI.horizon_positive a).ne'
    have h2 : (∑ j, I.presence (mindTrace s j) * mindValue s j b a) / I.τ a = I.drift.reward u b := by
      linarith
    rw [div_eq_iff hτ] at h2
    linarith
  · intro h i b a
    have hτ := (hI.horizon_positive a).ne'
    have hδ : assembledResidual I.drift u s a = 0 := by
      funext b'
      rw [Pi.zero_apply, residual_at_balance _ _ _ hr]
      change I.drift.reward u b' - (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) / I.τ a = 0
      rw [h a b', mul_comm, mul_div_assoc, div_self hτ, mul_one, sub_self]
    change I.presence (mindTrace s i) * I.response (assembledResidual I.drift u s a) b = 0
    rw [hδ, hI.response_zero, Pi.zero_apply, mul_zero]

/-- The value condition does not fix each content's value: shifting value
between two contents in proportion to the other's presence keeps the value
in view, hence the balanced surprise. -/
def valueShift (s : MindState (Fin N) n T Λ) (c : Fin N → ℝ) (i i' : Fin N) (t : ℝ) :
    MindState (Fin N) n T Λ := fun co ↦
  match co with
  | .inr (.inr (.inl (k, _, _))) =>
    if k = i then s co + t * c i' else if k = i' then s co - t * c i else s co
  | co => s co

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem valueShift_view (s : MindState (Fin N) n T Λ) (c : Fin N → ℝ) {i i' : Fin N} (hii : i ≠ i')
    (t : ℝ) (b : Fin n) (a : T) :
    ∑ j, c j * mindValue (valueShift s c i i' t) j b a = ∑ j, c j * mindValue s j b a := by
  have hsplit : ∀ j, c j * mindValue (valueShift s c i i' t) j b a =
      c j * mindValue s j b a + (if j = i then c i * (t * c i') else 0) -
        (if j = i' then c i' * (t * c i) else 0) := by
    intro j
    simp only [mindValue, valueShift]
    by_cases h1 : j = i
    · subst h1; simp [hii]; ring
    · by_cases h2 : j = i'
      · subst h2; simp [h1]; ring
      · simp [h1, h2]
  simp only [hsplit, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem valueShift_other (s : MindState (Fin N) n T Λ) (c : Fin N → ℝ) (i i' : Fin N) (t : ℝ) :
    (∀ k, mindActivity (valueShift s c i i' t) k = mindActivity s k) ∧
      (∀ k l, mindTrace (valueShift s c i i' t) k l = mindTrace s k l) ∧
      (∀ k l, mindRelation (valueShift s c i i' t) k l = mindRelation s k l) := by
  refine ⟨fun k ↦ rfl, fun k l ↦ rfl, fun k l ↦ rfl⟩

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem valueShift_ne (s : MindState (Fin N) n T Λ) (c : Fin N → ℝ) {i i' : Fin N}
    (hc : c i' ≠ 0) {t : ℝ} (ht : t ≠ 0) (b : Fin n) (a : T) :
    mindValue (valueShift s c i i' t) i b a ≠ mindValue s i b a := by
  simp only [mindValue, valueShift, ite_true]
  intro h
  have : t * c i' = 0 := by linarith
  exact (mul_ne_zero ht hc) this

omit [Fintype T] [Fintype J] in
/-- MT1.22, relation part: at a matched complete state, a change of input or
attention (hence drive and delivery) changes the relation drift by the gain
change times the old complete bracket plus the new gain times
`(1-β) C_j Δe_i`. -/
theorem relation_increment (d : MindDriftData (Fin N) n T Λ) (u₀ q₀ u₁ q₁ : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift d u₁ q₁ s (.inl (i, j)) - assembledDrift d u₀ q₀ s (.inl (i, j)) =
      (d.gain (fun a b ↦ |assembledResidual d u₁ s a b|) -
          d.gain (fun a b ↦ |assembledResidual d u₀ s a b|)) * fullRelationBracket d u₀ q₀ s i j +
        d.gain (fun a b ↦ |assembledResidual d u₁ s a b|) * ((1 - d.β) * d.presence (mindTrace s j) *
          (d.drive (u₁ i) (q₁ i) (mindValue s i) - d.drive (u₀ i) (q₀ i) (mindValue s i))) := by
  simp only [relation_coordinate, fullRelationBracket]
  ring

omit [Fintype T] [Fintype J] in
/-- At a matched complete state a change of input moves the value surprise by
exactly the delivery change. -/
theorem residual_increment (d : MindDriftData (Fin N) n T Λ) (u₀ u₁ : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (a : T) :
    assembledResidual d u₁ s a = assembledResidual d u₀ s a + (d.reward u₁ - d.reward u₀) := by
  funext b
  simp only [assembledResidual, Pi.add_apply, Pi.sub_apply]
  ring

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Coordinatewise monotone moves: a function nondecreasing in every changed
coordinate does not decrease under a nonnegative change of those
coordinates. -/
theorem coordwise_mono {n : ℕ} (f : (Fin n → ℝ) → ℝ) (δ Δ : Fin n → ℝ) (S : Finset (Fin n))
    (hf : ∀ j ∈ S, ∀ v, Monotone (fun r ↦ f (Function.update v j r))) (hΔ : ∀ j ∈ S, 0 ≤ Δ j) :
    f δ ≤ f (fun k ↦ δ k + if k ∈ S then Δ k else 0) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ih' := ih (fun j hj ↦ hf j (mem_insert_of_mem hj)) (fun j hj ↦ hΔ j (mem_insert_of_mem hj))
    set g : Fin n → ℝ := fun k ↦ δ k + if k ∈ S then Δ k else 0
    have hg : (fun k ↦ δ k + if k ∈ insert a S then Δ k else 0) = Function.update g a (g a + Δ a) := by
      funext k
      by_cases hk : k = a
      · subst hk; simp [g, ha]
      · simp [g, hk]
    rw [hg]
    calc f δ ≤ f g := ih'
      _ = f (Function.update g a (g a)) := by rw [Function.update_eq_self]
      _ ≤ _ := hf a (mem_insert_self a S) g (by linarith [hΔ a (mem_insert_self a S)])

/-- MT1.22, value part, with its sign from `k`'s declared directions: the
matched-state value-drift change is `η_b C_i [k_b(δ⁰+Δκ) - k_b(δ⁰)]`; a
coordinatewise larger delivery gives a nonnegative change when `k_b` is
nondecreasing in every changed argument, and a nonpositive one when it is
nonincreasing in every changed argument. -/
theorem value_increment (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u₀ q₀ u₁ q₁ : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s)
    (i : Fin N) (b : Fin n) (a : T) :
    assembledDrift I.drift u₁ q₁ s (.inr (.inr (.inl (i, b, a)))) -
        assembledDrift I.drift u₀ q₀ s (.inr (.inr (.inl (i, b, a)))) =
      I.presence (mindTrace s i) * I.η b *
        (I.response (assembledResidual I.drift u₀ s a + (I.drift.reward u₁ - I.drift.reward u₀)) b -
          I.response (assembledResidual I.drift u₀ s a) b) ∧
    ((∀ j, 0 ≤ I.drift.reward u₁ j - I.drift.reward u₀ j) →
      (∀ j, I.drift.reward u₁ j ≠ I.drift.reward u₀ j →
        ∀ v, Monotone (fun r ↦ I.response (Function.update v j r) b)) →
      0 ≤ assembledDrift I.drift u₁ q₁ s (.inr (.inr (.inl (i, b, a)))) -
        assembledDrift I.drift u₀ q₀ s (.inr (.inr (.inl (i, b, a))))) ∧
    ((∀ j, 0 ≤ I.drift.reward u₁ j - I.drift.reward u₀ j) →
      (∀ j, I.drift.reward u₁ j ≠ I.drift.reward u₀ j →
        ∀ v, Antitone (fun r ↦ I.response (Function.update v j r) b)) →
      assembledDrift I.drift u₁ q₁ s (.inr (.inr (.inl (i, b, a)))) -
        assembledDrift I.drift u₀ q₀ s (.inr (.inr (.inl (i, b, a)))) ≤ 0) := by
  have hid : assembledDrift I.drift u₁ q₁ s (.inr (.inr (.inl (i, b, a)))) -
      assembledDrift I.drift u₀ q₀ s (.inr (.inr (.inl (i, b, a)))) =
      I.presence (mindTrace s i) * I.η b *
        (I.response (assembledResidual I.drift u₀ s a + (I.drift.reward u₁ - I.drift.reward u₀)) b -
          I.response (assembledResidual I.drift u₀ s a) b) := by
    change I.presence (mindTrace s i) * I.η b * I.response (assembledResidual I.drift u₁ s a) b -
      I.presence (mindTrace s i) * I.η b * I.response (assembledResidual I.drift u₀ s a) b = _
    rw [residual_increment I.drift u₀ u₁ s a]; ring
  have hC : 0 ≤ I.presence (mindTrace s i) := hI.presence_nonnegative _ fun l ↦ hs.2 i l
  have hCη : 0 ≤ I.presence (mindTrace s i) * I.η b := mul_nonneg hC (hI.learning_positive b).le
  set δ := assembledResidual I.drift u₀ s a
  set Δ := I.drift.reward u₁ - I.drift.reward u₀
  set S := univ.filter fun j ↦ I.drift.reward u₁ j ≠ I.drift.reward u₀ j
  have hpt : δ + Δ = fun k ↦ δ k + if k ∈ S then Δ k else 0 := by
    funext k
    by_cases hk : I.drift.reward u₁ k = I.drift.reward u₀ k
    · simp [S, hk, Δ]
    · simp [S, hk]
  refine ⟨hid, fun hΔ hm ↦ ?_, fun hΔ hm ↦ ?_⟩
  · rw [hid]
    apply mul_nonneg hCη
    rw [sub_nonneg, hpt]
    exact coordwise_mono (fun z ↦ I.response z b) δ Δ S
      (fun j hj ↦ hm j (mem_filter.mp hj).2) (fun j _ ↦ hΔ j)
  · rw [hid]
    apply mul_nonpos_of_nonneg_of_nonpos hCη
    rw [sub_nonpos, hpt]
    have := coordwise_mono (fun z ↦ -I.response z b) δ Δ S
      (fun j hj v ↦ (hm j (mem_filter.mp hj).2 v).neg) (fun j _ ↦ hΔ j)
    linarith

/-- Larger coordinatewise absolute surprise weakly raises the positive gain
and magnifies the current signed complete bracket: a positive bracket's write
grows, a negative one's falls further. -/
theorem gain_magnifies (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q u' q' : Fin N → ℝ) (s s' : MindState (Fin N) n T Λ) (i j : Fin N)
    (hF : fullRelationBracket I.drift u' q' s' i j = fullRelationBracket I.drift u q s i j)
    (hδ : ∀ a b, |assembledResidual I.drift u s a b| ≤ |assembledResidual I.drift u' s' a b|) :
    0 < I.drift.gain (fun a b ↦ |assembledResidual I.drift u s a b|) ∧
      I.drift.gain (fun a b ↦ |assembledResidual I.drift u s a b|) ≤
        I.drift.gain (fun a b ↦ |assembledResidual I.drift u' s' a b|) ∧
      (0 ≤ fullRelationBracket I.drift u q s i j →
        assembledDrift I.drift u q s (.inl (i, j)) ≤ assembledDrift I.drift u' q' s' (.inl (i, j))) ∧
      (fullRelationBracket I.drift u q s i j ≤ 0 →
        assembledDrift I.drift u' q' s' (.inl (i, j)) ≤ assembledDrift I.drift u q s (.inl (i, j))) ∧
      |assembledDrift I.drift u q s (.inl (i, j))| ≤ |assembledDrift I.drift u' q' s' (.inl (i, j))| := by
  have hM := gain_pos I hI u s
  have hle : I.drift.gain (fun a b ↦ |assembledResidual I.drift u s a b|) ≤
      I.drift.gain (fun a b ↦ |assembledResidual I.drift u' s' a b|) :=
    hI.gain_monotone (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _) (fun a b ↦ hδ a b)
  rw [relation_coordinate, relation_coordinate, hF]
  refine ⟨hM, hle, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · rw [mul_comm, mul_comm (fullRelationBracket _ _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_right hle h
  · rw [mul_comm, mul_comm (fullRelationBracket _ _ _ _ _ _)]
    exact mul_le_mul_of_nonpos_right hle h
  · rw [abs_mul, abs_mul, abs_of_pos hM, abs_of_pos (hM.trans_le hle)]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

omit [Fintype T] [Fintype J] in
/-- Increasing one value-learning rate scales that element's current signed
write by the rate ratio; every other coordinate of the drift is unchanged. -/
theorem learning_rate_scales (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (η' : Fin n → ℝ) (hη : ∀ b, 0 < d.η b) :
    (∀ i b a, assembledDrift {d with η := η'} u q s (.inr (.inr (.inl (i, b, a)))) =
        η' b / d.η b * assembledDrift d u q s (.inr (.inr (.inl (i, b, a))))) ∧
      (∀ i j, assembledDrift {d with η := η'} u q s (.inl (i, j)) = assembledDrift d u q s (.inl (i, j))) ∧
      (∀ i, assembledDrift {d with η := η'} u q s (.inr (.inl i)) = assembledDrift d u q s (.inr (.inl i))) ∧
      (∀ i l, assembledDrift {d with η := η'} u q s (.inr (.inr (.inr (i, l)))) =
        assembledDrift d u q s (.inr (.inr (.inr (i, l))))) := by
  refine ⟨fun i b a ↦ ?_, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  change d.presence (mindTrace s i) * η' b * d.response (assembledResidual d u s a) b =
    η' b / d.η b * (d.presence (mindTrace s i) * d.η b * d.response (assembledResidual d u s a) b)
  field_simp [(hη b).ne']

/-- The transformed inputs after an immediate focus increase on `i`: only
`i`'s input changes, by a nonnegative amount, strictly exactly on its active
branch (positive attended raw input). -/
theorem focus_inputs (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (hu : 0 ≤ u i) (hq : q i = 0) :
    (∀ j, j ≠ i → assembledInputs I.drift u (Function.update q i 1) s j = assembledInputs I.drift u q s j) ∧
      assembledInputs I.drift u q s i ≤ assembledInputs I.drift u (Function.update q i 1) s i ∧
      (assembledInputs I.drift u q s i < assembledInputs I.drift u (Function.update q i 1) s i ↔
        0 < rawInput (fun j ↦ I.drive (u j) (Function.update q i 1 j) (mindValue s j))
          (fun j ↦ I.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i) := by
  set q' := Function.update q i 1
  have hraw : ∀ j, j ≠ i →
      rawInput (fun k ↦ I.drive (u k) (q' k) (mindValue s k)) (fun k ↦ I.residue (mindTrace s k))
        (mindRelation s) (mindActivity s) j =
      rawInput (fun k ↦ I.drive (u k) (q k) (mindValue s k)) (fun k ↦ I.residue (mindTrace s k))
        (mindRelation s) (mindActivity s) j := fun j hj ↦ by
    simp only [rawInput, q', Function.update_of_ne hj]
  have hdrive : I.drive (u i) (q i) (mindValue s i) < I.drive (u i) (q' i) (mindValue s i) := by
    simp only [q', Function.update_self, hq]
    exact hI.drive_attended (u i) hu _
  set r₀ := rawInput (fun k ↦ I.drive (u k) (q k) (mindValue s k)) (fun k ↦ I.residue (mindTrace s k))
    (mindRelation s) (mindActivity s) i
  set r₁ := rawInput (fun k ↦ I.drive (u k) (q' k) (mindValue s k)) (fun k ↦ I.residue (mindTrace s k))
    (mindRelation s) (mindActivity s) i
  have hr : r₀ < r₁ := by
    simp only [r₀, r₁, rawInput]; linarith
  have hψ := I.transform
  have hpos : ∀ z, 0 < z → 0 < I.transform.ψ z := fun z hz ↦ by
    have := I.transform.increasing (show z / 2 ∈ Set.Ioi 0 by simp; linarith)
      (show z ∈ Set.Ioi 0 from hz) (by linarith)
    linarith [I.transform.nonneg (z / 2)]
  have hmono : I.transform.ψ r₀ ≤ I.transform.ψ r₁ := by
    by_cases h0 : r₀ ≤ 0
    · rw [I.transform.zero_of_nonpos r₀ h0]; exact I.transform.nonneg _
    · exact (I.transform.increasing (show r₀ ∈ Set.Ioi 0 by simp; linarith)
        (show r₁ ∈ Set.Ioi 0 by simp; linarith) hr).le
  refine ⟨fun j hj ↦ ?_, hmono, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · exact congrArg I.transform.ψ (hraw j hj)
  · by_contra hn
    push Not at hn
    change I.transform.ψ r₀ < I.transform.ψ r₁ at h
    rw [I.transform.zero_of_nonpos r₁ hn, I.transform.zero_of_nonpos r₀ (by linarith)] at h
    exact lt_irrefl _ h
  · change I.transform.ψ r₀ < I.transform.ψ r₁
    by_cases h0 : r₀ ≤ 0
    · rw [I.transform.zero_of_nonpos r₀ h0]; exact hpos r₁ h
    · exact I.transform.increasing (show r₀ ∈ Set.Ioi 0 by simp; linarith)
        (show r₁ ∈ Set.Ioi 0 by simp; linarith) hr

end
end MindFormal.A705SharedDescriptions
