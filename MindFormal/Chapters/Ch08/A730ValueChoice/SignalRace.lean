import MindFormal.Chapters.Ch08
import MindFormal.Tools.A730ValueChoice.Race
import MindTag

set_option linter.style.header false

/-! 13.15.9: the surprise as a read of the actual state and the actual input,
and the native race order, carried on VH1.8's one finite event. -/
namespace MindFormal.A730ValueChoice
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

section Prediction
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

/-- VH2.1's effective predicted primary rate `𝒬_τ = Π/τ − Σ_j ċ_j v_j`: a read
of the state alone. -/
def effectivePrediction (d : MindDriftData C n T Λ) (s : MindState C n T Λ) (a : T)
    (b : Fin n) : ℝ :=
  ∑ j, (d.presence (mindTrace s j) / d.τ a - assembledPresenceRate d s j) * mindValue s j b a

/-- The exact signal is the delivery minus the effective prediction. -/
theorem residual_eq_delivery_sub (d : MindDriftData C n T Λ) (u : C → ℝ)
    (s : MindState C n T Λ) (a : T) (b : Fin n) :
    assembledResidual d u s a b = d.reward u b - effectivePrediction d s a b := by
  simp only [assembledResidual, effectivePrediction, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Prediction

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 13.15.9 (VH2.4 with VH1.8's (H11)). On the learning application on the
mind's own noise (its truncation containing the corridor, the input known
within its bound), one event of mass at least `1 − ε_H`, on which the run is on
its own noise through `H`, carries both transfers at every time of `[0, H]`,
with `E` the full-state error. Signal: the actual surprise at any actual input
`u` is its delivery minus the effective prediction read from the actual state;
for every enclosure `K` containing the closed `E`-ball about the reference
state on which that prediction is `L`-Lipschitz, it differs from the reference
surprise at the reference input `ū` by at most the delivery mismatch plus `LE`,
so a reference signal beyond that margin keeps its strict sign. Race: for any
finite family of `L`-Lipschitz score reads, if every reference score is below
`ω` by `LE` before `t₋`, the intended one exceeds `ω` by `LE` at `H`, and every
other either trails it by more than `2LE` on `[t₋, H]` or stays below `ω` by
`LE` throughout, then the actual run's first qualification time lies in
`[t₋, H]` and only the intended output qualifies there, whatever V's priority;
and a reference score lead above `2LE` at any time is an actual lead. -/
@[clause "13.15" 9]
theorem result_13_15_9_L730 (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) :
    MeasurableSet S.run.good ∧ 1 - S.run.control.failure ≤ S.run.data.μ.real S.run.good ∧
    (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → S.experiment.OnOwnNoise z S.horizon) ∧
    ∀ z ∈ S.run.good,
      (∀ t ∈ Icc 0 (S.horizon : ℝ), ∀ (u ū : Fin N → ℝ) (a : T) (b : Fin n)
          (K : Set (MindState (Fin N) n T Λ)) (L : ℝ≥0),
          LipschitzOnWith L (fun s ↦ effectivePrediction S.experiment.mind.drift s a b) K →
          Metric.closedBall ((S.reference z).path.IccExtend S.horizon.coe_nonneg t)
            S.run.control.error ⊆ K →
          assembledResidual S.experiment.mind.drift u
              ((S.run.data.toPhysicalNoiseData.globalData z).state t) a b =
            S.experiment.mind.drift.reward u b - effectivePrediction S.experiment.mind.drift
              ((S.run.data.toPhysicalNoiseData.globalData z).state t) a b ∧
          |assembledResidual S.experiment.mind.drift u
              ((S.run.data.toPhysicalNoiseData.globalData z).state t) a b -
            assembledResidual S.experiment.mind.drift ū
              ((S.reference z).path.IccExtend S.horizon.coe_nonneg t) a b| ≤
            |S.experiment.mind.drift.reward u b - S.experiment.mind.drift.reward ū b| +
              L * S.run.control.error ∧
          (|S.experiment.mind.drift.reward u b - S.experiment.mind.drift.reward ū b| +
              L * S.run.control.error <
            assembledResidual S.experiment.mind.drift ū
              ((S.reference z).path.IccExtend S.horizon.coe_nonneg t) a b →
            0 < assembledResidual S.experiment.mind.drift u
              ((S.run.data.toPhysicalNoiseData.globalData z).state t) a b) ∧
          (assembledResidual S.experiment.mind.drift ū
              ((S.reference z).path.IccExtend S.horizon.coe_nonneg t) a b <
            -(|S.experiment.mind.drift.reward u b - S.experiment.mind.drift.reward ū b| +
              L * S.run.control.error) →
            assembledResidual S.experiment.mind.drift u
              ((S.run.data.toPhysicalNoiseData.globalData z).state t) a b < 0)) ∧
      (∀ (ι : Type) [Finite ι] (O : ι → MindState (Fin N) n T Λ → ℝ) (L : ℝ≥0) (w : ι)
          (ω tm H : ℝ), (∀ k, LipschitzWith L (O k)) → 0 < tm → tm ≤ H → H ≤ S.horizon →
          (∀ k, ∀ t ∈ Ico 0 tm,
            O k ((S.reference z).path.IccExtend S.horizon.coe_nonneg t) + L * S.run.control.error
              < ω) →
          ω + L * S.run.control.error ≤
            O w ((S.reference z).path.IccExtend S.horizon.coe_nonneg H) →
          (∀ k, k ≠ w →
            (∀ t ∈ Icc tm H, O k ((S.reference z).path.IccExtend S.horizon.coe_nonneg t) +
              2 * (L * S.run.control.error) <
                O w ((S.reference z).path.IccExtend S.horizon.coe_nonneg t)) ∨
            (∀ t ∈ Icc 0 H, O k ((S.reference z).path.IccExtend S.horizon.coe_nonneg t) +
              L * S.run.control.error < ω)) →
          ∃ ts ∈ Icc tm H, ω ≤ O w ((S.run.data.toPhysicalNoiseData.globalData z).state ts) ∧
            (∀ s ∈ Ico 0 ts, ∀ k, O k ((S.run.data.toPhysicalNoiseData.globalData z).state s) < ω) ∧
            ∀ k, k ≠ w → O k ((S.run.data.toPhysicalNoiseData.globalData z).state ts) < ω) ∧
      (∀ t ∈ Icc 0 (S.horizon : ℝ), ∀ (Oi Oj : MindState (Fin N) n T Λ → ℝ) (L : ℝ≥0),
          LipschitzWith L Oi → LipschitzWith L Oj →
          2 * (L * S.run.control.error) <
            Oi ((S.reference z).path.IccExtend S.horizon.coe_nonneg t) -
              Oj ((S.reference z).path.IccExtend S.horizon.coe_nonneg t) →
          Oj ((S.run.data.toPhysicalNoiseData.globalData z).state t) <
            Oi ((S.run.data.toPhysicalNoiseData.globalData z).state t)) := by
  obtain ⟨hm, hp, hown, rest⟩ := result_13_14_clause_17 S hC hεu
  refine ⟨hm, hp, hown, fun z hz ↦ ⟨?_, ?_, ?_⟩⟩
  · intro t ht u ū a b K L hL hK
    set x := (S.run.data.toPhysicalNoiseData.globalData z).state t
    set y := (S.reference z).path.IccExtend S.horizon.coe_nonneg t
    have htube : ‖x - y‖ ≤ S.run.control.error := (rest z hz t ht).1
    have hE : 0 ≤ S.run.control.error := (norm_nonneg _).trans htube
    have hxK : x ∈ K := hK (by rw [Metric.mem_closedBall, dist_eq_norm]; exact htube)
    have hyK : y ∈ K := hK (Metric.mem_closedBall_self hE)
    have hQ := hL.dist_le_mul x hxK y hyK
    rw [Real.dist_eq, dist_eq_norm] at hQ
    have hQ' : |effectivePrediction S.experiment.mind.drift x a b -
        effectivePrediction S.experiment.mind.drift y a b| ≤ L * S.run.control.error :=
      hQ.trans (mul_le_mul_of_nonneg_left htube L.coe_nonneg)
    have hdiff : |assembledResidual S.experiment.mind.drift u x a b -
        assembledResidual S.experiment.mind.drift ū y a b| ≤
        |S.experiment.mind.drift.reward u b - S.experiment.mind.drift.reward ū b| +
          L * S.run.control.error := by
      rw [residual_eq_delivery_sub, residual_eq_delivery_sub]
      calc _ = |(S.experiment.mind.drift.reward u b - S.experiment.mind.drift.reward ū b) -
            (effectivePrediction S.experiment.mind.drift x a b -
              effectivePrediction S.experiment.mind.drift y a b)| := by ring_nf
        _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl hQ')
    have hab := abs_le.mp hdiff
    exact ⟨residual_eq_delivery_sub _ _ _ _ _, hdiff, fun h ↦ by linarith [hab.1],
      fun h ↦ by linarith [hab.2]⟩
  · intro ι _ O L w ω tm H hO htm htmH hH hearly hdead hrival
    have hH0 : 0 ≤ H := htm.le.trans htmH
    have close : ∀ k, ∀ t ∈ Icc (0 : ℝ) H,
        |O k ((S.run.data.toPhysicalNoiseData.globalData z).state t) -
          O k ((S.reference z).path.IccExtend S.horizon.coe_nonneg t)| ≤
            L * S.run.control.error := by
      intro k t ht
      have htube := (rest z hz t ⟨ht.1, ht.2.trans hH⟩).1
      have h := (hO k).dist_le_mul ((S.run.data.toPhysicalNoiseData.globalData z).state t)
        ((S.reference z).path.IccExtend S.horizon.coe_nonneg t)
      rw [Real.dist_eq, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left htube L.coe_nonneg)
    refine first_crossing htm htmH
      (fun k t ↦ O k ((S.run.data.toPhysicalNoiseData.globalData z).state t)) w
      (fun k ↦ ((hO k).continuous.comp
        (S.run.data.toPhysicalNoiseData.globalData z).state.continuous).continuousOn)
      (fun k t ht ↦ ?_) ?_ (fun k hk ↦ ?_)
    · have := abs_le.mp (close k t ⟨ht.1, ht.2.le.trans htmH⟩)
      linarith [hearly k t ht]
    · have := abs_le.mp (close w H ⟨hH0, le_rfl⟩)
      linarith
    · rcases hrival k hk with h | h
      · left
        intro t ht
        have h1 := abs_le.mp (close k t ⟨htm.le.trans ht.1, ht.2⟩)
        have h2 := abs_le.mp (close w t ⟨htm.le.trans ht.1, ht.2⟩)
        linarith [h t ht]
      · right
        intro t ht
        have h1 := abs_le.mp (close k t ht)
        linarith [h t ht]
  · intro t ht Oi Oj L hi hj hlead
    have htube := (rest z hz t ht).1
    have bound : ∀ (F : MindState (Fin N) n T Λ → ℝ), LipschitzWith L F →
        |F ((S.run.data.toPhysicalNoiseData.globalData z).state t) -
          F ((S.reference z).path.IccExtend S.horizon.coe_nonneg t)| ≤
            L * S.run.control.error := by
      intro F hF
      have h := hF.dist_le_mul ((S.run.data.toPhysicalNoiseData.globalData z).state t)
        ((S.reference z).path.IccExtend S.horizon.coe_nonneg t)
      rw [Real.dist_eq, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left htube L.coe_nonneg)
    have h1 := abs_le.mp (bound Oi hi)
    have h2 := abs_le.mp (bound Oj hj)
    linarith

end
end MindFormal.A730ValueChoice
