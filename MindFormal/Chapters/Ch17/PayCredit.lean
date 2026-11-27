import MindFormal.Chapters.Ch17.ReplayAccounting
import MindFormal.Chapters.Ch17.ReplayCredit
import MindFormal.Run.SupportRecords
set_option linter.style.header false

namespace MindFormal.PayCredit
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- MM1.1 retains every horizon, kind, forecast term and original innovation.
The pointwise equation identifies traced presence as the credit selector. -/
theorem complete_credit (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {H : ℝ} (hH : 0 ≤ H) :
    (∀ a b, G.v H i b a - G.v H j b a =
      G.v 0 i b a - G.v 0 j b a +
      (∫ t in (0 : ℝ)..H, (G.p t i - G.p t j) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b) +
      (G.driver H.toNNReal (.inr (.inr (.inl (i,b,a)))) -
        G.driver H.toNNReal (.inr (.inr (.inl (j,b,a)))))) ∧
    (∀ t a b,
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
          (.inr (.inr (.inl (i,b,a)))) -
        assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
          (.inr (.inr (.inl (j,b,a)))) =
        (G.p t i - G.p t j) * G.data.η b *
          G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b) := by
  constructor
  · intro a b
    have he := actual_pair_contrast G H hH i j b a
    dsimp only [PhysicalGlobalData.v, PhysicalGlobalData.p, PhysicalGlobalData.r]
    linarith
  · intro t a b
    simp only [valueDrift_eq, PhysicalGlobalData.p, PhysicalGlobalData.r]
    ring

/-- Zero trace-weighted credit leaves only the difference innovation;
neither individual bank is held. -/
theorem zero_credit (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {H : ℝ} (hH : 0 ≤ H)
    (zero_contrast : ∀ t ∈ Icc 0 H, ∀ a b,
      (G.p t i - G.p t j) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b = 0) :
    ∀ a b, G.v H i b a - G.v H j b a = G.v 0 i b a - G.v 0 j b a +
      (G.driver H.toNNReal (.inr (.inr (.inl (i,b,a)))) -
        G.driver H.toNNReal (.inr (.inr (.inl (j,b,a))))) := by
  intro a b
  have he := (complete_credit G i j hH).1 a b
  have hz : (∫ t in (0 : ℝ)..H, (G.p t i - G.p t j) * G.data.η b *
      G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b) = 0 := by
    calc
      _ = ∫ _t in (0 : ℝ)..H, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦
          zero_contrast t (by rwa [uIcc_of_le hH] at ht) a b
      _ = 0 := by simp
  simpa only [hz, add_zero] using he

/-- MM1.3 is a matched-state comparison. Both complete target changes remain;
the signed response product is exactly the value part's improvement test. -/
theorem delivery_test (d : MindDriftData (Fin N) n T Λ)
    (s : MindState (Fin N) n T Λ) (u₀ u₁ q : Fin N → ℝ)
    (ell : T → Fin n → ℝ) (i j : Fin N) :
    let credit := fun u ↦ ∑ a, ∑ b, ell a b * d.η b *
      d.response (assembledResidual d u s a) b
    let valueDrift := fun u ↦ ∑ a, ∑ b, ell a b *
      (assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))) -
        assembledDrift d u q s (.inr (.inr (.inl (j,b,a)))) )
    let activityDrift := fun u ↦
      assembledDrift d u q s (.inr (.inl i)) -
        assembledDrift d u q s (.inr (.inl j))
    valueDrift u₁ - valueDrift u₀ =
      (d.presence (mindTrace s i) - d.presence (mindTrace s j)) *
        (credit u₁ - credit u₀) ∧
    (0 < valueDrift u₁ - valueDrift u₀ ↔
      0 < (d.presence (mindTrace s i) - d.presence (mindTrace s j)) *
        (credit u₁ - credit u₀)) ∧
    ((activityDrift u₁ + valueDrift u₁) -
        (activityDrift u₀ + valueDrift u₀) =
      (activityDrift u₁ - activityDrift u₀) +
        (d.presence (mindTrace s i) - d.presence (mindTrace s j)) *
          (credit u₁ - credit u₀)) := by
  dsimp only
  have he (u : Fin N → ℝ) :
      (∑ a, ∑ b, ell a b *
        (assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))) -
          assembledDrift d u q s (.inr (.inr (.inl (j,b,a)))))) =
      (d.presence (mindTrace s i) - d.presence (mindTrace s j)) *
        ∑ a, ∑ b, ell a b * d.η b * d.response (assembledResidual d u s a) b := by
    simp only [valueDrift_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [he u₀, he u₁]
  exact ⟨by ring, by rw [mul_sub], by ring⟩

/-- A native output at release or a later crossing, using the entry's full
coordinate enclosures. No native record, winner or score certificate is given.
This lemma is also used by the numerical and secondary-credit readings. -/
theorem event_from_components {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0) (k : ℕ)
    (ell : T → Fin n → ℝ) (i : Fin N) (R χ : ℝ)
    (affine : ∀ x : PhysicalState N n T Λ, ∀ j,
      (E.supportHistory ω).reads.scores false x j = χ*mindActivity x.val j +
        ∑ a, ∑ b, ell a b * mindValue x.val j b a)
    (output : E.mind.reads.outputs i = true)
    (time_domain : R ∈ Icc (((E.supportHistory ω).native H false).release k) (H : ℝ))
    (early : ∀ t, ((E.supportHistory ω).native H false).release k ≤ t → t < R →
      ∀ j, (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) j < 0)
    (qualifies :
      E.mind.reads.actionBar <
        χ*(E.supportHistory ω).x R i +
          ∑ a, ∑ b, ell a b *
            (E.supportHistory ω).v R i b a)
    (contrast : ∀ j, E.mind.reads.outputs j = true → j ≠ i →
      0 < Replay.score (E.supportHistory ω) χ ell i j
        R) :
    E.supportRecord H false k ω =
      (R, Sum.inl i) := by
  apply (E.support_record_event_iff H false k ω _ i).mpr
  let G := E.supportHistory ω
  have hqual : 0 ≤ G.reads.guards false (G.realPath R) i := by
    have ha := affine (G.realPath R) i
    change G.reads.output (physicalReadState i (G.realPath R)) = _ at ha
    change 0 ≤ (if E.mind.reads.outputs i then
      E.mind.reads.output (physicalReadState i (G.realPath R)) - E.mind.reads.actionBar else -1)
    rw [output, ite_eq_left rfl]
    change 0 ≤ G.reads.output (physicalReadState i (G.realPath R))-G.reads.actionBar
    rw [ha]
    exact sub_nonneg.mpr qualifies.le
  apply (native_event_iff ((G.native H false).search k) i).mpr
  refine ⟨time_domain.1,time_domain.2,hqual,?_,?_,?_⟩
  · intro t ht hlt
    exact early t ht hlt
  · intro j hgj
    have hout : E.mind.reads.outputs j = true := by
      by_contra hn
      have hh : G.reads.outputs j = false := Bool.eq_false_iff.mpr hn
      simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true,
        ite_false, hh] at hgj
      norm_num at hgj
    by_cases hj : j = i
    · subst j; rfl
    · rw [affine, affine]
      have hc := contrast j hout hj
      simp only [Replay.score, Replay.values, mul_sub, Finset.sum_sub_distrib] at hc
      exact (by linarith :
        χ*G.x R j + ∑ a, ∑ b, ell a b * G.v R j b a ≤
          χ*G.x R i + ∑ a, ∑ b, ell a b * G.v R i b a)
  · intro j hgj he
    have hout : E.mind.reads.outputs j = true := by
      by_contra hn
      have hh : G.reads.outputs j = false := Bool.eq_false_iff.mpr hn
      simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true,
        ite_false, hh] at hgj
      norm_num at hgj
    by_cases hj : j = i
    · subst j; rfl
    · exfalso
      rw [affine, affine] at he
      have hc := contrast j hout hj
      simp only [Replay.score, Replay.values, mul_sub, Finset.sum_sub_distrib] at hc
      change χ*G.x R j + (∑ a, ∑ b, ell a b * G.v R j b a) =
        χ*G.x R i + (∑ a, ∑ b, ell a b * G.v R i b a) at he
      linarith

end
end MindFormal.PayCredit
