import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Run.SupportHistory
set_option linter.style.header false

/-! 25.1, PG1.2–5. PG1.1 and the single-pulse and balance identities are
cited from CoupledRecall. These additions retain the complete state and gain. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype Λ]

/-- PG1.2: two receivers of one instruction, with both writers and actual gain. -/
theorem receiver_contrast (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (R L o : Fin N) :
    assembledDrift d u q s (.inl (R, o)) - assembledDrift d u q s (.inl (L, o)) =
      currentGain d u s * (d.presence (mindTrace s o) *
        ((1 - d.β) * (d.drive (u R) (q R) (mindValue s R) -
            d.drive (u L) (q L) (mindValue s L)) +
          d.β * (mindActivity s R - mindActivity s L) -
          (1 - d.β) * ∑ j, (mindRelation s R j - mindRelation s L j) * mindActivity s j) -
        d.β * (mindActivity s R * mindRelation s R o -
          mindActivity s L * mindRelation s L o)) := by
  simp only [relation_drift_eq, structuralBracket, sub_mul, Finset.sum_sub_distrib]
  ring

omit [Fintype Λ] in
/-- PG1.3: all simultaneous pulse changes, including negative changes at expiry.
The new shares use the sum of every transformed-input change. -/
theorem simultaneous_pulse_shares (d : MindDriftData (Fin N) n T Λ)
    (u q q' : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    let z := assembledInputs d u q s
    let z' := assembledInputs d u q' s
    pool d.activity.σ z' = pool d.activity.σ z + ∑ j, (z' j - z j) ∧
      ∀ j, z' j / pool d.activity.σ z' =
        (z j + (z' j - z j)) / (pool d.activity.σ z + ∑ l, (z' l - z l)) := by
  dsimp only
  have hp : pool d.activity.σ (assembledInputs d u q' s) =
      pool d.activity.σ (assembledInputs d u q s) +
        ∑ j, (assembledInputs d u q' s j - assembledInputs d u q s j) := by
    simp only [pool, Finset.sum_sub_distrib]; ring
  exact ⟨hp, fun j ↦ by rw [hp]; congr 1; ring⟩

/-- PG1.4: input changes act on both gain and the receiver's drive. -/
theorem input_relation_change (d : MindDriftData (Fin N) n T Λ)
    (u u' q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift d u' q s (.inl (i, j)) - assembledDrift d u q s (.inl (i, j)) =
      (currentGain d u' s - currentGain d u s) * structuralBracket d u q s i j +
        (1 - d.β) * currentGain d u' s * d.presence (mindTrace s j) *
          (d.drive (u' i) (q i) (mindValue s i) - d.drive (u i) (q i) (mindValue s i)) := by
  simp only [relation_drift_eq, structuralBracket]
  ring

/-- PG1.4: all residual contributors other than the delivery cancel at one state. -/
theorem input_residual_change (d : MindDriftData (Fin N) n T Λ)
    (u u' : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (a : T) :
    assembledResidual d u' s a =
      fun b ↦ assembledResidual d u s a b + (d.reward u' b - d.reward u b) := by
  funext b
  simp only [assembledResidual]
  ring

/-- PG1.4: the complete vector response may couple all delivered elements. -/
theorem input_value_change (d : MindDriftData (Fin N) n T Λ)
    (u u' q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T) :
    assembledDrift d u' q s (.inr (.inr (.inl (i, b, a)))) -
        assembledDrift d u q s (.inr (.inr (.inl (i, b, a)))) =
      d.presence (mindTrace s i) * d.η b *
        (d.response (fun b' ↦ assembledResidual d u s a b' +
          (d.reward u' b' - d.reward u b')) b - d.response (assembledResidual d u s a) b) := by
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, input_residual_change d u u' s a]
  ring

variable {J : Type*} [Fintype T] [Fintype J]

/-- PG1.5: the active balanced row's derivative at fixed activity and presence. -/
theorem active_balance_derivative {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i j : Fin N)
    (hx : 0 < mindActivity s i) (e : ℝ) :
    HasDerivAt (fun e' : ℝ ↦ ((1 - I.β) * e' + I.β * mindActivity s i) /
      (I.β * mindActivity s i + (1 - I.β) * presenceLoad I.drift s) *
        I.presence (mindTrace s j))
      ((1 - I.β) * I.presence (mindTrace s j) /
        (I.β * mindActivity s i + (1 - I.β) * presenceLoad I.drift s)) e ∧
      0 ≤ (1 - I.β) * I.presence (mindTrace s j) /
        (I.β * mindActivity s i + (1 - I.β) * presenceLoad I.drift s) := by
  have hC : ∀ k, 0 ≤ I.presence (mindTrace s k) :=
    fun k ↦ A.presence_nonnegative _ (hs.2 k)
  have hL : 0 ≤ presenceLoad I.drift s :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hC k) (hs.1 k)
  have hb : 0 ≤ 1 - I.β := sub_nonneg.mpr A.binding_lt_one.le
  have hD : 0 < I.β * mindActivity s i + (1 - I.β) * presenceLoad I.drift s :=
    add_pos_of_pos_of_nonneg (mul_pos A.binding_positive hx) (mul_nonneg hb hL)
  constructor
  · convert ((((hasDerivAt_id e).const_mul (1 - I.β)).add_const
      (I.β * mindActivity s i)).div_const
        (I.β * mindActivity s i + (1 - I.β) * presenceLoad I.drift s)).mul_const
          (I.presence (mindTrace s j)) using 1
    · funext y; simp only [id_eq]
    · ring
  · exact div_nonneg (mul_nonneg hb (hC j)) hD.le

/-- PG1.5: with settled traces, one positive presence and zero set {0},
the value-balance line is precisely the weighted stored forecast at each horizon. -/
theorem value_balance_iff {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hr : ∀ i l, mindTrace s i l = mindActivity s i)
    (hp : ∃ i, 0 < I.presence (mindTrace s i))
    (hk : ∀ v, I.response v = 0 ↔ v = 0) :
    (∀ i b a, assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) = 0) ↔
      ∀ a b, ∑ j, I.presence (mindTrace s j) * mindValue s j b a =
        I.τ a * I.drift.reward u b := by
  have hres (a : T) : assembledResidual I.drift u s a = 0 ↔
      ∀ b, ∑ j, I.presence (mindTrace s j) * mindValue s j b a =
        I.τ a * I.drift.reward u b := by
    rw [funext_iff]
    apply forall_congr'
    intro b
    rw [residual_of_settled_traces I.drift u s hr a b]
    have hsum : (∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b a) =
        (∑ j, I.presence (mindTrace s j) * mindValue s j b a) / I.τ a := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
    change I.drift.reward u b -
      (∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b a) = 0 ↔ _
    rw [hsum, sub_eq_zero, eq_div_iff (A.horizon_positive a).ne']
    constructor <;> intro h <;> nlinarith [h]
  constructor
  · intro h a
    apply (hres a).mp
    apply (hk _).mp
    funext b
    obtain ⟨i, hi⟩ := hp
    have hh := h i b a
    change I.presence (mindTrace s i) * I.η b *
      I.response (assembledResidual I.drift u s a) b = 0 at hh
    exact (mul_eq_zero.mp hh).resolve_left (mul_pos hi (A.learning_positive b)).ne'
  · intro h i b a
    have hz := (hk _).mpr ((hres a).mpr (h a))
    change I.presence (mindTrace s i) * I.η b *
      I.response (assembledResidual I.drift u s a) b = 0
    rw [hz]; simp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- PG1.2 on every admitted own run: the contrast has exactly the difference
of its two actual innovations. No covariance or cancellation is assumed. -/
theorem receiver_contrast_own (E : StateExperiment Ω N n T Λ J) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ, 0 ≤ t → ∀ R L o : Fin N,
      let G := E.supportHistory ω
      (G.W t R o - G.W t L o) - (G.W 0 R o - G.W 0 L o) =
        (∫ a in (0 : ℝ)..t, assembledDrift G.data (G.input a) (G.pulse a) (G.state a)
          (.inl (R, o)) - assembledDrift G.data (G.input a) (G.pulse a) (G.state a)
          (.inl (L, o))) +
        (E.ownPath t.toNNReal ω (.inl (R, o)) - E.ownPath t.toNNReal ω (.inl (L, o))) := by
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω
  intro t ht R L o
  dsimp only
  let G := E.supportHistory ω
  rw [intervalIntegral.integral_sub
    (physicalGlobal_drift_coordinate_integrable G (.inl (R, o)) le_rfl ht)
    (physicalGlobal_drift_coordinate_integrable G (.inl (L, o)) le_rfl ht)]
  have hR := E.support_history_equation ω t ht (.inl (R, o))
  have hL := E.support_history_equation ω t ht (.inl (L, o))
  dsimp only at hR hL
  rw [E.own_driver_eq hω] at hR hL
  change (G.state t (.inl (R, o)) - G.state t (.inl (L, o))) -
    (G.state 0 (.inl (R, o)) - G.state 0 (.inl (L, o))) = _
  linarith

end
end MindFormal.Page
