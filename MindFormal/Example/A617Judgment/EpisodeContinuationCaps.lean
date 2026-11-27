import MindFormal.Example.A617Judgment.EpisodeActivity
import MindFormal.Example.A617Judgment.EpisodeRelation
import MindFormal.Example.PageReductions.QueryNoise
set_option linter.style.header false

/-! Full II writing continues across the blank and query. Its strict cap
is closed on the same original path using the newly charged increments. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

theorem continuation_caps (T Dq : ℝ≥0) {bx bq bw X Kbar δ K1 : ℝ}
    (hbx : 0 ≤ bx) (hbq : 0 ≤ bq) (hbw : 0 ≤ bw) (hK1 : 0 ≤ K1)
    (hX : 1 - P.activity.g + 2 * (bx + bq) ≤ X) (hquiet : X < 2)
    (G : Fin N → Fin N → ℝ) (hG : ∀ i j, |G i j| ≤ Kbar)
    (hstart : ∀ i j, |mindRelation ((R).state T) i j - G i j| ≤ δ)
    (hpast : ∀ r ∈ Icc (0 : ℝ) T, ∀ i,
      |(R).driver r.toNNReal (.inr (.inl i))| ≤ bx)
    (hnew : ∀ r ∈ Icc (T : ℝ) (T + Dq), ∀ i,
      |(R).driver r.toNNReal (.inr (.inl i)) - (R).driver T (.inr (.inl i))| ≤ bq)
    (hwriter : ∀ r ∈ Icc (T : ℝ) (T + Dq), ∀ i j,
      |(R).driver r.toNNReal (.inl (i, j)) - (R).driver T (.inl (i, j))| ≤ bw)
    (hu : ∀ r ∈ Ioc (T : ℝ) (T + Dq), ∀ i, (R).input r i ≤ P.activity.σ)
    (hclose : Kbar + δ + P.m * Dq * force (flat (N := N) P) P.activity.σ X K1 + bw < K1) :
    (∀ r ∈ Icc (0 : ℝ) (T+Dq), ∀ i,
      (0 ≤ mindActivity ((R).state r) i ∧ mindActivity ((R).state r) i ≤ X) ∧
      (0 ≤ mindTrace ((R).state r) i () ∧ mindTrace ((R).state r) i () ≤ X)) ∧
    (∀ r ∈ Icc (0 : ℝ) (T+Dq), (R).pulse r = 0) ∧
    (∀ r ∈ Icc (T : ℝ) (T+Dq), ∀ i j, |mindRelation ((R).state r) i j| < K1) ∧
    (∀ r ∈ Icc (T : ℝ) (T+Dq), ∀ i j,
      |mindRelation ((R).state r) i j-G i j| ≤
        δ+P.m*Dq*force (flat (N := N) P) P.activity.σ X K1+bw) := by
  have hallnoise (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (T+Dq)) (i : Fin N) :
      |(R).driver r.toNNReal (.inr (.inl i))| ≤ bx+bq := by
    exact PageReductions.Flat.cumulative_bound
      (fun s ↦ (R).driver s.toNNReal (.inr (.inl i))) T.coe_nonneg hbq
      (fun s hs ↦ hpast s hs i) (by simpa using fun s hs ↦ hnew s hs i) r hr
  have hX0 : 0 ≤ X := by
    linarith [P.activity.g_lt_one,add_nonneg hbx hbq]
  have hact := activity_trace_caps P B hB H W ω (add_nonneg hbx hbq) hX hallnoise
  have hpulse := quiet_pulse P B hB H W ω (add_nonneg hbx hbq) hX hquiet hallnoise
  have hsub {r : ℝ} (hr : r ∈ Icc (T : ℝ) (T+Dq)) :
      r ∈ Icc (0 : ℝ) (T+Dq) := ⟨T.coe_nonneg.trans hr.1,hr.2⟩
  have hstartcap (i j : Fin N) : |mindRelation ((R).state T) i j| ≤ Kbar+δ := by
    have hh := abs_sub_le (mindRelation ((R).state T) i j) (G i j) 0
    simp only [sub_zero] at hh
    linarith [hstart i j,hG i j]
  have hcap := native_relation_closed P (R) rfl T Dq
    P.activity.σ_pos.le hX0 hK1 hbw hstartcap
    (fun r hr i ↦ (hact r (hsub hr) i).1.2)
    (fun r hr i ↦ (hact r (hsub hr) i).2.2) hu
    (fun r hr ↦ hpulse r (hsub ⟨hr.1.le,hr.2⟩)) hwriter hclose
  refine ⟨hact,hpulse,hcap,?_⟩
  have hF := force_nonneg (flat (N := N) P) P.activity.σ_pos.le hX0 hK1
  intro r hr i j
  have hm := native_relation_move P (R) rfl T.coe_nonneg hr.1
    (fun s hs k ↦ (hact s (hsub ⟨hs.1,hs.2.trans hr.2⟩) k).1.2)
    (fun s hs k ↦ (hact s (hsub ⟨hs.1,hs.2.trans hr.2⟩) k).2.2)
    (fun s hs k l ↦ (hcap s ⟨hs.1,hs.2.trans hr.2⟩ k l).le)
    (fun s hs ↦ hu s ⟨hs.1,hs.2.trans hr.2⟩)
    (fun s hs ↦ hpulse s (hsub ⟨hs.1.le,hs.2.trans hr.2⟩))
    (by simpa only [Real.toNNReal_coe] using hwriter r hr) i j
  have hdt : r-(T : ℝ) ≤ Dq := by linarith [hr.2]
  have hmono := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdt P.m_pos.le) hF
  have hh := abs_sub_le (mindRelation ((R).state r) i j)
    (mindRelation ((R).state T) i j) (G i j)
  change |mindRelation ((R).state r) i j-mindRelation ((R).state T) i j| ≤
    P.m*(r-T)*force (flat (N := N) P) P.activity.σ X K1+bw at hm
  linarith [hstart i j]

end
end MindFormal.A617Judgment.EpisodeFamily
