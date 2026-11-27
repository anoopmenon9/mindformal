import MindTag
import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Run.GroupsWorld.CompleteNative

set_option linter.style.header false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

omit [Fintype J] in
theorem native_retrieval_write_sign {I : EquationInstance N n T Λ J}
    (A : GroupsWorld.DeterministicAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i c : Fin N) :
    let lhs := I.β * mindActivity s i * (I.presence (mindTrace s c) - mindRelation s i c) +
      (1 - I.β) * I.presence (mindTrace s c) * I.drive (u i) (q i) (mindValue s i)
    let rhs := (1 - I.β) * I.presence (mindTrace s c) *
      ∑ l, mindRelation s i l * mindActivity s l
    (0 < assembledDrift I.drift u q s (.inl (i, c)) ↔ rhs < lhs) ∧
    (assembledDrift I.drift u q s (.inl (i, c)) = 0 ↔ lhs = rhs) ∧
    (assembledDrift I.drift u q s (.inl (i, c)) < 0 ↔ lhs < rhs) := by
  intro lhs rhs
  have hM : 0 < currentGain I.drift u s := A.gain_positive _ (fun _ _ ↦ abs_nonneg _)
  have hb : structuralBracket I.drift u q s i c = lhs - rhs := by
    change (1 - I.β) * I.presence (mindTrace s c) * (I.drive (u i) (q i) (mindValue s i) -
      ∑ l, mindRelation s i l * mindActivity s l) +
      I.β * mindActivity s i * (I.presence (mindTrace s c) - mindRelation s i c) = lhs - rhs
    simp only [lhs, rhs]; ring
  rw [relation_drift_eq, hb]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ mul_pos hM (by linarith)⟩, ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩,
    ⟨fun h ↦ ?_, fun h ↦ mul_neg_of_pos_of_neg hM (by linarith)⟩⟩
  · have := (pos_iff_pos_of_mul_pos h).1 hM; linarith
  · rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 hM.ne'
    · linarith
  · have : lhs - rhs < 0 := by
      by_contra hc
      have := mul_nonneg hM.le (not_lt.1 hc)
      linarith
    linarith


omit [Fintype J] in
theorem native_attention_pulse_change {I : EquationInstance N n T Λ J}
    (A : GroupsWorld.DeterministicAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (j : Fin N) (hu : 0 ≤ u j) (hq : q j = 0) :
    let q' := Function.update q j 1
    let J0 := assembledInputs I.drift u q s
    let J1 := assembledInputs I.drift u q' s
    let P := pool I.activity.σ J0
    let Δψ := J1 j - J0 j
    let Δe := I.drive (u j) 1 (mindValue s j) - I.drive (u j) 0 (mindValue s j)
    0 < Δe ∧ 0 ≤ Δψ ∧ (∀ k, k ≠ j → J1 k = J0 k) ∧ pool I.activity.σ J1 = P + Δψ ∧
    J1 j / pool I.activity.σ J1 - J0 j / P = (P - J0 j) * Δψ / (P * (P + Δψ)) ∧
    (∀ i, i ≠ j → J1 i / pool I.activity.σ J1 - J0 i / P = -(J0 i * Δψ) / (P * (P + Δψ))) ∧
    normalizedTarget I.activity.σ I.activity.g J0 j ≤
      normalizedTarget I.activity.σ I.activity.g J1 j ∧
    (∀ i, i ≠ j → normalizedTarget I.activity.σ I.activity.g J1 i ≤
      normalizedTarget I.activity.σ I.activity.g J0 i) ∧
    (∀ h, assembledDrift I.drift u q' s (.inl (j, h)) - assembledDrift I.drift u q s (.inl (j, h)) =
      currentGain I.drift u s * (1 - I.β) * I.presence (mindTrace s h) * Δe) ∧
    (∀ i h, i ≠ j → assembledDrift I.drift u q' s (.inl (i, h)) =
      assembledDrift I.drift u q s (.inl (i, h))) := by
  intro q' J0 J1 P Δψ Δe
  have hq'j : q' j = 1 := Function.update_self j (1 : ℝ) q
  have hq'k : ∀ k, k ≠ j → q' k = q k := fun k hk ↦ Function.update_of_ne hk 1 q
  have hΔe : 0 < Δe := sub_pos.2 (A.drive_attended (u j) hu (mindValue s j))
  have hJ0 : ∀ k, 0 ≤ J0 k := fun k ↦ I.transform.nonneg _
  have hJ1 : ∀ k, 0 ≤ J1 k := fun k ↦ I.transform.nonneg _
  have hk : ∀ k, k ≠ j → J1 k = J0 k := by
    intro k hkj
    simp only [J1, J0, assembledInputs, rawInput, hq'k k hkj]
  have hraw : J1 j = I.transform.ψ (rawInput (fun k ↦ I.drive (u k) (q k) (mindValue s k))
      (fun k ↦ I.residue (mindTrace s k)) (mindRelation s) (mindActivity s) j + Δe) := by
    simp only [J1, assembledInputs, rawInput, hq'j, Δe, hq]
    congr 1
    change I.drive (u j) 1 (mindValue s j) + I.residue (mindTrace s j) + _ = _
    ring
  have hJ0j : J0 j = I.transform.ψ (rawInput (fun k ↦ I.drive (u k) (q k) (mindValue s k))
      (fun k ↦ I.residue (mindTrace s k)) (mindRelation s) (mindActivity s) j) := rfl
  have hΔψ : 0 ≤ Δψ := by
    simp only [Δψ]; rw [hraw, hJ0j]
    exact sub_nonneg.2 (transform_monotone _ (by linarith))
  obtain ⟨hpool, hshare_j, hshare_i⟩ := pool_share_change J0 J1 j I.activity.σ_pos hJ0 hJ1 hk
  have hP0 : 0 < P := pool_pos _ J0 I.activity.σ_pos hJ0
  have hPJ : 0 < P - J0 j := by
    have : J0 j ≤ ∑ k, J0 k := Finset.single_le_sum (fun k _ ↦ hJ0 k) (Finset.mem_univ j)
    simp only [P, pool]; linarith [I.activity.σ_pos]
  have hden : 0 < P * (P + Δψ) := mul_pos hP0 (by linarith)
  refine ⟨hΔe, hΔψ, hk, hpool, hshare_j, hshare_i, ?_, ?_, ?_, ?_⟩
  · simp only [normalizedTarget]
    apply max_le_max_right
    have : 0 ≤ (P - J0 j) * Δψ / (P * (P + Δψ)) := div_nonneg (mul_nonneg hPJ.le hΔψ) hden.le
    linarith
  · intro i hi
    simp only [normalizedTarget]
    apply max_le_max_right
    have : -(J0 i * Δψ) / (P * (P + Δψ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg (hJ0 i) hΔψ)) hden.le
    linarith [hshare_i i hi]
  · intro h
    rw [relation_drift_eq, relation_drift_eq]
    simp only [structuralBracket, hq'j, hq]
    change currentGain I.drift u s * ((1 - I.β) * I.presence (mindTrace s h) *
        (I.drive (u j) 1 (mindValue s j) - _) + _) - currentGain I.drift u s *
        ((1 - I.β) * I.presence (mindTrace s h) * (I.drive (u j) 0 (mindValue s j) - _) + _) = _
    simp only [Δe]
    ring
  · intro i h hi
    rw [relation_drift_eq, relation_drift_eq]
    simp only [structuralBracket, hq'k i hi]


omit [Fintype J] in
/-- Every III coordinate keeps its own learning rate and the entire
horizon residual vector; the report orientations are independent choices. -/
theorem native_value_dependences (I : EquationInstance N n T Λ J)
    (A : DeterministicAdmission I) :
    (∀ u q s i b t,
      assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,t)))) =
        I.presence (mindTrace s i) * I.η b *
          I.response (fun j ↦ assembledResidual I.drift u s t j) b) ∧
    (∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v w,
      (∀ b t, |v b t| ≤ |w b t|) → I.drive u q v ≤ I.drive u q w) ∧
    MonotoneOn I.gain {z | 0 ≤ z} ∧
    ReadValueMonotone I.reads.attention ∧ ReadValueMonotone I.reads.output ∧
    (∀ b j, (∀ v, Monotone (fun r : ℝ ↦ I.response (Function.update v j r) b)) ∨
      (∀ v, Antitone (fun r : ℝ ↦ I.response (Function.update v j r) b))) := by
  exact ⟨fun _ _ _ _ _ _ ↦ rfl, A.drive_magnitude_monotone, A.gain_monotone,
    A.attention_value_monotone, A.output_value_monotone, A.response_monotone⟩

omit [Fintype J] in
/-- Actual native acts have no state jump. Returned input is calculated
from strict-past actual V records on the same original sample space. -/
theorem native_temporal_dependences
    {Ω Actors : Type*} [mΩ : MeasurableSpace Ω] [Fintype Actors]
    {ports axes : Actors → ℕ} {values traces : Actors → Type*}
    [∀ a, Fintype (values a)] [∀ a, Fintype (traces a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := Actors) (N := ports) (n := axes)
      (V := values) (Λ := traces) hB) :
    (∀ a ω c, Continuous (fun t ↦ E.observed.path a t ω c)) ∧
    (∀ t ω, E.observed.input t ω = E.receipts.emit t
      (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω) := by
  exact ⟨fun a ω c ↦ (continuous_apply c).comp (E.observed.continuous a ω),
    E.receipts.actual⟩

/-- 06.17.9, ORDER L696. P: full native drift and finite original-noise
experiments. H: only primitive deterministic admission. Supplied steps:
none. C: the exact signed relation criterion, gain multiplier change,
strict focus-drive increment and complete pool/target/incoming-row changes,
each III coordinate with its own rate and full residual vector, value
magnitude drive monotonicity and independently oriented Y/O and III reads,
and continuity at actual acts with the strict-past causal return identity.
No future response sign is inferred from these instantaneous identities. -/
@[clause "06.17" 9]
theorem result_06_17_9_L696 :
    (type_of% @native_retrieval_write_sign) ∧
    (type_of% @gain_write_change) ∧
    (type_of% @native_attention_pulse_change) ∧
    (type_of% @native_value_dependences) ∧
    (type_of% @native_temporal_dependences) ∧
    (type_of% @pool_share_change) :=
  ⟨@native_retrieval_write_sign, @gain_write_change, @native_attention_pulse_change,
    @native_value_dependences, @native_temporal_dependences, @pool_share_change⟩

end
end MindFormal.A695LogicPaper
