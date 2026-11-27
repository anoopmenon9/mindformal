import MindFormal.Example.A617Settling.NativeWeakLimits
import MindFormal.Example.A617Settling.ResponseCrossing
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Limits of actual native codes are identified on every strict prefix.
The universal cone at the true native hits handles coincident group events
and arbitrarily small entering releases without ordering the toggles. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 800000 in
-- This combines the finite earliest-disagreement proof with all original-clock identifications.
theorem native_codes_identify (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s₀ : A595Continuing.GroupState A) :
    ∀ᵐ ω ∂G.μ, ∀ H : ℕ, ∀ s : ℕ → A595Continuing.GroupState A,
      Tendsto s atTop (𝓝 s₀) → ∀ z : (A × Bool) → Fin (H+1) → ℝ,
      (∀ c, ValidTimes H (clockPause c.2) (z c)) →
      Tendsto (fun n ↦ segmentCodes ε hε G complete H (s n) (residualSources G ω) (H+1))
        atTop (𝓝 z) → ∀ c k,
      min (z c k) (segmentCodes ε hε G complete H s₀ (residualSources G ω) (H+1) c k) < H →
      z c k = segmentCodes ε hε G complete H s₀ (residualSources G ω) (H+1) c k := by
  filter_upwards [Residual.response_crossing_at_native_cut ε hε G complete s₀]
    with ω hx H s hs z hz hl
  let w := residualSources G ω
  let D := residualSegment ε hε G complete H s₀ w
  let e := segmentCodes ε hε G complete H s₀ w (H+1)
  let h := codeHistories H z hz
  let g := fun (c : A × Bool) t ↦ scoreReading c.2
    ((D.memberResponse h c.1).IccExtend (Nat.cast_nonneg H) t)
  let f := fun (c : A × Bool) t ↦ scoreReading c.2
    ((D.memberResponse D.history c.1).IccExtend (Nat.cast_nonneg H) t)
  apply weakNative_strict_prefix_unique (Nat.cast_nonneg H)
    (fun c : A × Bool ↦ clockPause c.2) (fun c ↦ ((s₀.1 c.1).2.2 c.2 : ℝ))
    (fun c ↦ clockPause_pos c.2) z e g f
    (native_codes_weak_limit ε hε G complete H s s₀ hs w z hz hl)
    (segment_codes_strict ε hε G complete H s₀ w (H+1))
  · intro a ha hbefore c
    let t : HorizonTime (H : ℝ) := ⟨a,ha⟩
    have heq : ∀ b, actionPast a (h b).val = actionPast a (D.history b).val := by
      intro b
      rw [← segment_codes_history ε hε G complete H s₀ w (H+1) (integer_codes_long H)]
      exact hbefore b
    have hp := congrFun (residual_group_causal D h D.history t heq t le_rfl) c.1
    change scoreReading c.2 (Set.IccExtend (Nat.cast_nonneg H) (D.memberResponse h c.1) a) =
      scoreReading c.2 (Set.IccExtend (Nat.cast_nonneg H) (D.memberResponse D.history c.1) a)
    rw [Set.IccExtend_val (Nat.cast_nonneg H) (D.memberResponse h c.1) t,
      Set.IccExtend_val (Nat.cast_nonneg H) (D.memberResponse D.history c.1) t]
    exact congrArg (fun z : PhysicalState 1 2 Unit Unit ↦ scoreReading c.2 z.val) hp
  · intro c k hk δ hδ
    cases he : ((D.observe D.path c).search k).event with
    | none =>
      have ha : e c k = (H : ℝ)+1 := by
        simp only [e, segmentCodes, D, nativeTimes, he, NNReal.coe_natCast]
      rw [ha] at hk
      linarith
    | some v =>
      have hv0 : 0 ≤ v.1 := (mul_nonneg (Nat.cast_nonneg k.val)
        (D.observe D.path c).positive_pause.le).trans
          (native_event_time_lower (D.observe D.path c) k v.1 v.2 he)
      let τ : ℝ≥0 := ⟨v.1,hv0⟩
      have hτval : (τ : ℝ) = v.1 := rfl
      have ha : e c k = v.1 := by simp only [e,segmentCodes,D,nativeTimes,he]
      have hcut := Residual.nativeCut_at_hit ε hε G complete s₀ c H k ω τ v.2 he
      have hτ : Residual.nativeCut ε hε G complete s₀ c H k ω < (H : ℝ≥0) := by
        rw [hcut]
        exact_mod_cast (ha ▸ hk)
      obtain ⟨t,ht0,htδ,hts⟩ := hx c H k h hτ δ.toNNReal (Real.toNNReal_pos.mpr hδ)
      refine ⟨t,?_,?_,t.property.2,?_⟩
      · rw [ha]
        rw [hcut, hτval] at ht0
        exact ht0
      · rw [Real.coe_toNNReal δ hδ.le] at htδ
        rw [ha]
        rw [hcut, hτval] at htδ
        exact htδ
      · have htH : v.1 ≤ (H : ℝ) := ((D.observe D.path c).search k).attained _ _ he |>.2.1
        change scoreReading c.2
            (Set.IccExtend (Nat.cast_nonneg H) (D.memberResponse h c.1) (e c k)) <
          scoreReading c.2 (Set.IccExtend (Nat.cast_nonneg H) (D.memberResponse h c.1) t)
        rw [ha,Set.IccExtend_val (Nat.cast_nonneg H) (D.memberResponse h c.1) ⟨v.1,hv0,htH⟩,
          Set.IccExtend_val (Nat.cast_nonneg H) (D.memberResponse h c.1) t]
        simp only [hcut] at hts
        exact sub_lt_sub_right hts _

end
end MindFormal.A617Settling
