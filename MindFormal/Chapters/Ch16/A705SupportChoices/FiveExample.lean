import MindFormal.Example.A705SupportChoices.FiveFacts
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16 (supporting, ORDER L752) §3/§5: the strict prepared five-mind example built on the
native equations, with gain, value, attention and action all moving. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

/-- 19.16.9; ORDER L752. Section 3's strict prepared five-mind example realizes the
two-sided retention and recruitment margins with all parts moving. Five admitted minds (each
with an old-act and a new-act output content and a primary port), every part moving: two
value kinds with unequal positive rates `221/5000` and `1/10`; a positive bounded gain that
grows with surprise; a drive whose pulse and value-magnitude coefficients are both strictly
positive; every link, activity and value coordinate on its own one of 90 original Brownian
sources at loading `e` (traces none), activity reflected only at zero. For every prepared
profile `S₀` of last free commitments (seeded minds hold new-minus-old value `+4`, the others
`-4`) and every noise size `0 < e ≤ 10⁻¹²`, the complete native experiment exists with the
retained-last-free-act calendar: two blocks of own-action exposure (old, new, old, new), each
requested act's content offered `1` for `100`, the world returning on the primary port the
payoff `Σ_{j≠i} 1[a_i = a_j]` of the mind's own actual recorded act against the retained
commitments, then an equal offer to both acts; the world reads only strictly earlier acts.
On one event of probability at least `1 - 10⁻⁹`, every mind's first four native acts are the
requested acts (V's native race, each within `1/8` of its exposure's start); its new-minus-old
value at the free release is within `1/16` of FM1.3's `ϱ²V(0) + (1-ϱ²)Δ_i(S₀)` with `ϱ = 1/2`,
`b = 1`, two blocks; its fifth act, its free commitment within `1/5` of the release, is the act
that value favours; and from then on the world retains that free commitment. In §3's example
the three-seed profile has receivers at `1/2` and seeds at `1`, every free commitment new
(recruitment with seed retention), and the subsequent forcing is `+4`; the one-seed profile has
the seed at `-2` and the others at `-5/2`, every free commitment old (rejection, the seed not
retained), the old forcing `-4`; with two seeds (`-1/2`, `-1`) every free commitment is old. -/
@[clause "19.16" 9]
theorem result_19_16_9_L708 {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ≥0 mΩ) [ℱ.IsRightContinuous] (B : Fin 90 → ℝ≥0 → Ω → ℝ)
    (hB : BrownianFiltration μ ℱ B) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    (∀ a e, 0 < e → InstanceAdmission (fiveMind a e)) ∧
    (∀ a e, (fiveMind a e).η 0 = 221 / 5000 ∧ (fiveMind a e).η 1 = 1 / 10) ∧
    (∀ a e, (fiveMind a e).gain 0 < (fiveMind a e).gain (fun _ _ ↦ 1) ∧
      ∀ z, 0 ≤ z → 0 < (fiveMind a e).gain z ∧ (fiveMind a e).gain z ≤ 3 / 10 ^ 12) ∧
    (∀ a e u v, (fiveMind a e).drive u 0 v < (fiveMind a e).drive u 1 v) ∧
    (∀ a e u q, 0 < u → (fiveMind a e).drive u q 0 < (fiveMind a e).drive u q (fun _ _ ↦ 1)) ∧
    (∀ a e z c j, (fiveMind a e).amplitude z c j = 0 ∨ (fiveMind a e).amplitude z c j = e) ∧
    (∀ a e z (c : CoordinateIndex (Fin 3) 2 Unit Unit), (∀ i l, c ≠ .inr (.inr (.inr (i, l)))) →
      ∃ j, (fiveMind a e).amplitude z c j = e) ∧
    (∀ a a' e e' z z' c c' j, (fiveMind a e).amplitude z c j ≠ 0 → (fiveMind a' e').amplitude z' c' j ≠ 0 →
      a = a' ∧ c = c') ∧
    (∀ m : ℕ, m = 1 ∨ m = 2 ∨ m = 3 → ∀ a : Fin 5,
      retained (1 / 2) 1 (contrast (fun _ _ ↦ 1) (fun _ ↦ 0) (Finset.univ.filter fun j ↦ seedsOf m j = true) a)
        (if seedsOf m a then 4 else -4) 2 =
      (if m = 3 then (if a.val < 3 then 1 else 1 / 2) else if m = 1 then (if a.val < 1 then -2 else -5 / 2)
        else (if a.val < 2 then -1 / 2 else -1)) ∧
      freeAct (seedsOf m) a = if m = 3 then 1 else 0) ∧
    (∀ a : Fin 5, contrast (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 0) Finset.univ a = 4 ∧
      contrast (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 0) ∅ a = -4) ∧
    ∀ (S0 : Fin 5 → Bool) (e : ℝ), 0 < e → e ≤ 1 / 10 ^ 12 →
      ∃ E : CompleteExperiment (A := Fin 5) (N := fun _ ↦ 3) (n := fun _ ↦ 2) (V := fun _ ↦ Unit)
          (Λ := fun _ ↦ Unit) hB,
        (∀ a, E.observed.member a = fiveMind a e) ∧ A674GeneralNoise.FloorOnly E ∧
        (∀ᵐ ω ∂μ, ∀ a, E.observed.path a 0 ω = fiveStart (S0 a)) ∧
        (∀ a ω c, E.observed.release a ω c = 0) ∧
        (∀ t H : ℝ≥0, t ≤ H → ∀ ω a i, E.observed.input t ω a i =
          fiveInput S0 t (fun b k ↦ ((actionPast t (E.observed.records H ω b false).val).val k).2) a i) ∧
        ∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 10 ^ 9 ≤ μ.real good ∧ ∀ ω ∈ good, ∀ a : Fin 5,
          (∀ x : ℕ, x < 4 → ∃ t ∈ Icc (110 * (x : ℝ)) (110 * x + 1 / 8),
            (E.observed.records fiveH ω a false).val.val x = (t, Sum.inl (exAct x))) ∧
          |(mindValue (E.observed.path a (440 : ℝ).toNNReal ω) 1 0 () -
              mindValue (E.observed.path a (440 : ℝ).toNNReal ω) 0 0 ()) -
            retained (1 / 2) 1 (contrast (fun _ _ ↦ 1) (fun _ ↦ 0) (Finset.univ.filter fun j ↦ S0 j = true) a)
              (if S0 a then 4 else -4) 2| ≤ 1 / 16 ∧
          (∃ t ∈ Icc (440 : ℝ) (440 + 1 / 5),
            (E.observed.records fiveH ω a false).val.val 4 = (t, Sum.inl (freeAct S0 a))) ∧
          ∀ H : ℝ≥0, fiveH ≤ H → ∀ t : ℝ, 440 + 1 / 5 < t →
            retainedOf S0 (fun b k ↦ ((actionPast t (E.observed.records H ω b false).val).val k).2) 1 a =
              decide (freeAct S0 a = 1) := by
  refine ⟨fun a e he ↦ fiveMind_admission a he, fun a e ↦ five_eta a e,
    fun a e ↦ ⟨five_gain_moves, fun z hz ↦ five_gain z hz⟩, fun a e u v ↦ ?_,
    fun a e u q hu ↦ five_drive_value hu q, fun a e z c j ↦ ?_, fun a e z c hc ↦ ?_,
    fun a a' e e' z z' c c' j h h' ↦ ?_, fun m hm a ↦ ⟨example_values m hm a, example_free m hm a⟩,
    fun a ↦ ?_, fun S0 e he heX ↦ ?_⟩
  · change fiveDrive u 0 v < fiveDrive u 1 v
    unfold fiveDrive; linarith [show (0 : ℝ) < 1 / 10 ^ 9 by norm_num]
  · rw [five_amp]
    rcases fiveLoading_binary a c j with h | h <;> rw [h] <;> simp
  · obtain ⟨j, hj⟩ := fiveLoading_own a c hc
    exact ⟨j, by rw [five_amp, hj]; simp⟩
  · rw [five_amp] at h h'
    exact fiveLoading_distinct a a' c c' j (fun h0 ↦ h (by rw [h0]; simp)) (fun h0 ↦ h' (by rw [h0]; simp))
  · have h := regimes (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 0) a (ρ := 1 / 2) (b := 1) one_pos
    have hΓ : totalWeight (fun _ _ ↦ (1 : ℝ)) a = 4 := by
      unfold totalWeight; rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a)]; simp
    rw [hΓ] at h
    exact ⟨by rw [h.1]; norm_num, by rw [h.2.1]; norm_num⟩
  · let X : FiveSetup := ⟨S0, e, he⟩
    obtain ⟨good, hgm, hmass, hgood⟩ := five_outcome (μ := μ) (hB := hB) (hnull := hnull) X heX
    exact ⟨fiveExperiment hB hnull X, five_member hB hnull X, five_floorOnly hB hnull X,
      five_initial hB hnull X, five_release hB hnull X,
      fun t H ht ω a i ↦ five_input_eq hB hnull X ht ω a i, good, hgm, hmass, hgood⟩

end
end MindFormal.A705SupportChoices
