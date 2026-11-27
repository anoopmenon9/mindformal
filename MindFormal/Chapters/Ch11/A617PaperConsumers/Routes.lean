import MindFormal.Run.A617PaperConsumers.FirstAction
import MindFormal.Chapters.Ch11.A617PaperConsumers.Writers

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set
open scoped BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem full_pool_target (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N)
    {z : ℝ} (hz : 0 < z) :
    z ≤ G.target i t ↔
      0 ≤ (1 - G.data.activity.g - z) * G.J t i -
        (G.data.activity.g + z) * (G.data.activity.σ + ∑ j ∈ Finset.univ.erase i, G.J t j) := by
  have hp := pool_pos G.data.activity.σ (G.J t) G.data.activity.σ_pos
    (fun j ↦ G.data.transform.nonneg _)
  have hs : pool G.data.activity.σ (G.J t) =
      G.J t i + (G.data.activity.σ + ∑ j ∈ Finset.univ.erase i, G.J t j) := by
    rw [pool, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring
  change z ≤ max (G.J t i / pool G.data.activity.σ (G.J t) - G.data.activity.g) 0 ↔ _
  rw [le_max_iff]
  have hn : ¬ z ≤ 0 := not_le_of_gt hz
  simp only [hn, or_false]
  rw [le_sub_iff_add_le, le_div_iff₀ hp]
  rw [hs]
  constructor <;> intro h <;> nlinarith

theorem aperture_activity (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t lo hi xl xu b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hlh : lo ≤ hi) (hb : 0 ≤ b)
    (hstart : xl ≤ G.x a i ∧ G.x a i ≤ xu)
    (hT : ∀ s ∈ Ioc a t, lo ≤ G.target i s ∧ G.target i s ≤ hi)
    (hnoise : ∀ s ∈ Icc a t, |G.driver s.toNNReal (.inr (.inl i)) -
      G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    xl * Real.exp (-G.data.activity.ν * (t - a)) + lo * (1 - Real.exp (-G.data.activity.ν * (t -
        a))) - 2 * b ≤
      G.x t i ∧
    G.x t i ≤ xu * Real.exp (-G.data.activity.ν * (t - a)) +
      hi * (1 - Real.exp (-G.data.activity.ν * (t - a))) + 4 * b := by
  have h := G.activity_from_bounds i ha hat hlo hhi hlh hb hT hnoise
  dsimp only [referenceActivity] at h
  change lo + (G.x a i - lo) * Real.exp (-G.data.activity.ν * (t - a)) - 2 * b ≤ G.x t i ∧
    G.x t i ≤ hi + (G.x a i - hi) * Real.exp (-G.data.activity.ν * (t - a)) + 2 * b at h
  have he := (Real.exp_pos (-G.data.activity.ν * (t - a))).le
  have h1 := mul_le_mul_of_nonneg_right hstart.1 he
  have h2 := mul_le_mul_of_nonneg_right hstart.2 he
  constructor <;> nlinarith [h.1, h.2]

theorem native_output_member (G : PhysicalGlobalData N n T Λ) (H t : ℝ)
    (k : ℕ) (i : Fin N) (he : ((G.native H false).search k).event = some (t, i)) :
    G.reads.outputs i = true ∧
      G.reads.actionBar ≤ G.reads.output (physicalReadState i (G.realPath t)) := by
  have h := (((G.native H false).search k).attained t i he).2.2
  change 0 ≤ (if G.reads.outputs i then
    G.reads.output (physicalReadState i (G.realPath t)) - G.reads.actionBar else - 1) at h
  cases hi : G.reads.outputs i <;> simp only [hi, Bool.false_eq_true, ite_false, ite_true] at h
  · norm_num at h
  · exact ⟨rfl, by linarith⟩

theorem native_focus_qualification (G : PhysicalGlobalData N n T Λ) (H t : ℝ)
    (k : ℕ) (i : Fin N) (he : ((G.native H true).search k).event = some (t, i)) :
    G.reads.awarenessBar ≤ G.x t i ∧
      G.reads.attentionBar ≤ G.reads.attention (physicalReadState i (G.realPath t)) := by
  have h := (((G.native H true).search k).attained t i he).2.2
  change 0 ≤ min (G.x t i - G.reads.awarenessBar)
    (G.reads.attention (physicalReadState i (G.realPath t)) - G.reads.attentionBar) at h
  rw [le_min_iff] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- 25.2.7. P: any actual admitted native history with both writers, all
values, complete pool, focus and strict-past input still moving. H: the part
5 target, entering-state and original-innovation bounds when the corresponding
conditional estimate is applied. C: CO1.14 with every rival retained, CO1.15
from any actual cut (including a return's actual start), and the native IV/V
membership/qualification requirements. The accompanying first-action theorem
derives the first act on the no-earlier-act branch from all earlier rival
bounds and the actual retained release. These conditions must be paid in
addition to a link threshold; no acquired native winner is supplied. -/
@[clause "25.2" 7]
theorem result_25_2_7_L622 :
    (∀ (G : PhysicalGlobalData N n T Λ) t i z, 0 < z →
      (z ≤ G.target i t ↔ 0 ≤ (1 - G.data.activity.g - z) * G.J t i -
        (G.data.activity.g + z) * (G.data.activity.σ + ∑ j ∈ Finset.univ.erase i, G.J t j))) ∧
    (∀ (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a t lo hi xl xu b : ℝ),
      0 ≤ a → a ≤ t → 0 ≤ lo → 0 ≤ hi → lo ≤ hi → 0 ≤ b →
      (xl ≤ G.x a i ∧ G.x a i ≤ xu) →
      (∀ s ∈ Ioc a t, lo ≤ G.target i s ∧ G.target i s ≤ hi) →
      (∀ s ∈ Icc a t, |G.driver s.toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ b) →
      (xl * Real.exp (-G.data.activity.ν * (t - a)) + lo * (1 - Real.exp (-G.data.activity.ν * (t
          - a))) - 2 * b ≤
        G.x t i ∧ G.x t i ≤ xu * Real.exp (-G.data.activity.ν * (t - a)) +
        hi * (1 - Real.exp (-G.data.activity.ν * (t - a))) + 4 * b)) ∧
    (∀ (G : PhysicalGlobalData N n T Λ) H t k i,
      ((G.native H false).search k).event = some (t, i) → G.reads.outputs i = true ∧
        G.reads.actionBar ≤ G.reads.output (physicalReadState i (G.realPath t))) ∧
    (∀ (G : PhysicalGlobalData N n T Λ) H t k i,
      ((G.native H true).search k).event = some (t, i) → G.reads.awarenessBar ≤ G.x t i ∧
        G.reads.attentionBar ≤ G.reads.attention (physicalReadState i (G.realPath t))) ∧
    (∀ (g f : ℝ → Fin N → ℝ) (H p a d : ℝ) (S : NativeSchedule g f H p) (k : ℕ),
      a ≤ d → d ≤ H → S.release k ≤ d →
      (∀ m < k, ∃ t i, (S.search m).event = some (t, i) ∧ t < a) →
      (∀ t i, (S.search k).event = some (t, i) → a ≤ t) →
      ∀ right, (∀ t ∈ Icc a d,
        (∀ m s i, (S.search m).event = some (s, i) → a ≤ s → t ≤ s) →
        (∀ i, i ≠ right → g t i < 0) ∧ (t = d → 0 ≤ g t right)) →
      ∃ t, t ∈ Icc a d ∧ (S.search k).event = some (t, right) ∧
        ∀ m s i, (S.search m).event = some (s, i) → a ≤ s → t ≤ s) :=
  ⟨fun G t i _ hz ↦ full_pool_target G t i hz,
    aperture_activity, native_output_member, native_focus_qualification,
    fun _ _ _ _ _ _ S k ↦ first_action_from_cut S k⟩

end
end MindFormal.A617PaperConsumers
