import MindFormal.Run.A630TwoRaces.Weighted
import MindFormal.Run.A630TwoRaces.Coefficients
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set GroupsWorld CountableContinuationRepair A630TwoRaces
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

def otherPrediction (_d : MindDriftData (Fin N) n T Λ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) : ℝ :=
  (∑ l, mindRelation s i l * mindActivity s l) - mindRelation s i j * mindActivity s j

def acquisition (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) : ℝ :=
  gainAt d u s * d.presence (mindTrace s j) *
    ((1 - d.β) * (d.drive (u i) (q i) (mindValue s i) - otherPrediction d s i j) +
      d.β * mindActivity s i)

def damping (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) : ℝ :=
  gainAt d u s * ((1 - d.β) * d.presence (mindTrace s j) * mindActivity s j +
    d.β * mindActivity s i)

/-- SF1.10 is an identity for both writers with the current full gain. -/
theorem acquisition_identity (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift d u q s (.inl (i, j)) =
      acquisition d u q s i j - damping d u s i j * mindRelation s i j := by
  simp only [relation_coefficient, rowBracket, acquisition, damping, otherPrediction]
  ring

variable [Fintype T]

theorem damping_nonnegative {I : EquationInstance N n T Λ J} (A : DeterministicAdmission I)
    (u : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s)
    (i j : Fin N) : 0 ≤ damping I.drift u s i j := by
  unfold damping
  exact mul_nonneg (A.gain_positive _ (fun _ _ ↦ abs_nonneg _)).le
    (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr A.binding_lt_one.le)
      (A.presence_nonnegative _ (hs.2 j))) (hs.1 j))
      (mul_nonneg A.binding_positive.le (hs.1 i)))

theorem negative_acquisition_iff {I : EquationInstance N n T Λ J}
    (A : DeterministicAdmission I) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s)
    (i j : Fin N) (hz : mindRelation s i j = 0) :
    assembledDrift I.drift u q s (.inl (i, j)) < 0 ↔
      0 < I.presence (mindTrace s j) ∧
        I.β * mindActivity s i / (1 - I.β) <
          otherPrediction I.drift s i j - I.drive (u i) (q i) (mindValue s i) := by
  have hm := A.gain_positive (fun a b ↦ |assembledResidual I.drift u s a b|)
    (fun _ _ ↦ abs_nonneg _)
  have hc := A.presence_nonnegative _ (hs.2 j)
  have hb : 0 < 1 - I.β := sub_pos.mpr A.binding_lt_one
  rw [acquisition_identity, hz, mul_zero, sub_zero]
  change gainAt I.drift u s * I.presence (mindTrace s j) * _ < 0 ↔ _
  rw [div_lt_iff₀ hb]
  constructor
  · intro h
    have hp : 0 < I.presence (mindTrace s j) := by
      by_contra hn
      have he : I.presence (mindTrace s j) = 0 := le_antisymm (le_of_not_gt hn) hc
      simp only [he, mul_zero, zero_mul, lt_self_iff_false] at h
    refine ⟨hp, ?_⟩
    have hq : (1 - I.β) *
        (I.drive (u i) (q i) (mindValue s i) - otherPrediction I.drift s i j) +
          I.β * mindActivity s i < 0 := by
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg (mul_pos hm hp).le (le_of_not_gt hn))) h
    nlinarith
  · rintro ⟨hp, hq⟩
    apply mul_neg_of_pos_of_neg (mul_pos hm hp)
    change (1 - I.β) *
      (I.drive (u i) (q i) (mindValue s i) - otherPrediction I.drift s i j) +
        I.β * mindActivity s i < 0
    nlinarith

theorem acquisition_increment (G : SharpPath N n T Λ) (i j : Fin N)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    mindRelation (G.state t) i j - mindRelation (G.state s) i j =
      (∫ r in s..t, acquisition G.data (G.input r) (G.pulse r) (G.state r) i j -
        damping G.data (G.input r) (G.state r) i j * mindRelation (G.state r) i j) +
      (G.driver t.toNNReal (.inl (i, j)) - G.driver s.toNNReal (.inl (i, j))) := by
  have he := G.increment (.inl (i, j)) rfl hs hst
  change mindRelation (G.state t) i j - mindRelation (G.state s) i j = _ at he
  simpa only [acquisition_identity] using he

/-- SF1.8 in integrated form. Every value element and horizon retains its
own rate and original innovation; signed weights require no sign premise. -/
theorem value_increment (G : SharpPath N n T Λ) (w : Fin n → T → ℝ) (i : Fin N)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    declaredValue w (G.state t) i - declaredValue w (G.state s) i =
      ∑ z, ∑ b, w b z *
        ((∫ r in s..t, G.data.presence (mindTrace (G.state r) i) * G.data.η b *
          G.data.response (assembledResidual G.data (G.input r) (G.state r) z) b) +
        (G.driver t.toNNReal (.inr (.inr (.inl (i, b, z)))) -
          G.driver s.toNNReal (.inr (.inr (.inl (i, b, z)))))) := by
  have he (b : Fin n) (z : T) := G.increment (.inr (.inr (.inl (i, b, z)))) rfl hs hst
  calc
    _ = ∑ z, ∑ b, w b z *
        (mindValue (G.state t) i b z - mindValue (G.state s) i b z) := by
      simp [declaredValue, mul_sub, Finset.sum_sub_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro b _
      rw [show mindValue (G.state t) i b z - mindValue (G.state s) i b z = _ from he b z]
      rfl

def requiredActivity (bar γ U : ℝ) : ℝ := max ((bar - U) / γ) 0

theorem requiredActivity_branch {bar γ U : ℝ} (hγ : 0 < γ) (hU : U < bar) :
    requiredActivity bar γ U = (bar - U) / γ ∧ 0 < requiredActivity bar γ U := by
  have hp := div_pos (sub_pos.mpr hU) hγ
  exact ⟨max_eq_left hp.le, by simpa only [requiredActivity, max_eq_left hp.le] using hp⟩

theorem zero_requirement {bar γ U : ℝ} (hγ : 0 < γ) (hU : bar ≤ U) :
    requiredActivity bar γ U = 0 := by
  exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hU) hγ.le)

theorem requirement_increment (G : SharpPath N n T Λ) (w : Fin n → T → ℝ)
    (i : Fin N) {bar γ s t : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hUs : declaredValue w (G.state s) i < bar)
    (hUt : declaredValue w (G.state t) i < bar) :
    requiredActivity bar γ (declaredValue w (G.state t) i) -
      requiredActivity bar γ (declaredValue w (G.state s) i) =
      -(∑ z, ∑ b, w b z *
        ((∫ r in s..t, G.data.presence (mindTrace (G.state r) i) * G.data.η b *
          G.data.response (assembledResidual G.data (G.input r) (G.state r) z) b) +
        (G.driver t.toNNReal (.inr (.inr (.inl (i, b, z)))) -
          G.driver s.toNNReal (.inr (.inr (.inl (i, b, z))))))) / γ := by
  rw [(requiredActivity_branch hγ hUt).1, (requiredActivity_branch hγ hUs).1,
    ← value_increment G w i hs hst]
  ring

end
end MindFormal.A630MenuSearch
