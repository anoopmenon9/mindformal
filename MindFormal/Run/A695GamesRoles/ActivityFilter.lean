import MindFormal.Run.A695GamesRoles.PreparedPath
import MindFormal.Tools.A695GamesRoles.UniformFilter
import MindFormal.Tools.A695GamesRoles.AffineFilter
import MindFormal.Tools.A617Judgment.EpisodeCalendarConvolution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory CountableContinuationRepair

/-- A reference target may use the actual pool and actual cue. Only its
literal target discrepancy and the original activity driver are charged;
no quiet-focus path or independent restarted noise is substituted. -/
theorem activity_filter_error {N n : ℕ} {V L : Type*} [Fintype V] [Fintype L]
    (G : SharpPath N n V L) (i : Fin N) {H noise error : ℝ}
    (hn : ∀ t ∈ Icc 0 H, |G.driver t.toNNReal (.inr (.inl i))| ≤ noise)
    (he : 0 ≤ error) (T : ℝ → ℝ)
    (hi : ∀ t ∈ Icc 0 H, IntervalIntegrable T volume 0 t)
    (hT : ∀ t ∈ Icc 0 H, |G.target i t-T t| ≤ error) :
    ∀ t ∈ Icc 0 H,
      |mindActivity (G.state t) i-
        expConv G.data.activity.ν (mindActivity (G.state 0) i) T t| ≤ 2*noise+error := by
  intro t ht
  have hb := G.activity_near_targetConv i hn t ht
  have hc := filter_uniform_error G.data.activity.ν_pos ht.1 he
    (G.target_integrable i ht.1) (hi t ht) (show |mindActivity (G.state 0) i-
      mindActivity (G.state 0) i| ≤ 0 by simp)
    (fun s hs ↦ hT s ⟨hs.1,hs.2.trans ht.2⟩)
  have hh := abs_sub_le (mindActivity (G.state t) i) (G.targetConv i t)
    (expConv G.data.activity.ν (mindActivity (G.state 0) i) T t)
  exact hh.trans (by simpa only [SharpPath.targetConv,zero_add] using add_le_add hb hc)

theorem activity_affine_error {N n : ℕ} {V L : Type*} [Fintype V] [Fintype L]
    (G : SharpPath N n V L) (i j : Fin N) {H noise : ℝ}
    (hn : ∀ t ∈ Icc 0 H, ∀ k, |G.driver t.toNNReal (.inr (.inl k))| ≤ noise)
    (a b c : ℝ) {t : ℝ} (ht : t ∈ Icc 0 H) :
    |(a*mindActivity (G.state t) i+b*mindActivity (G.state t) j+c)-
      expConv G.data.activity.ν
        (a*mindActivity (G.state 0) i+b*mindActivity (G.state 0) j+c)
        (fun s ↦ a*G.target i s+b*G.target j s+c) t| ≤
          (|a|+|b|)*(2*noise) := by
  rw [filter_affine_two G.data.activity.ν_pos _ _ a b c _ _
    (G.target_integrable i ht.1) (G.target_integrable j ht.1)]
  have hi := G.activity_near_targetConv i (fun s hs ↦ hn s hs i) t ht
  have hj := G.activity_near_targetConv j (fun s hs ↦ hn s hs j) t ht
  have hh : |a*(mindActivity (G.state t) i-G.targetConv i t)+
      b*(mindActivity (G.state t) j-G.targetConv j t)| ≤
        |a| * (2*noise)+|b| * (2*noise) := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hi (abs_nonneg a))
      (mul_le_mul_of_nonneg_left hj (abs_nonneg b))
  simp only [SharpPath.targetConv] at hh
  convert hh using 1 <;> congr 1 <;> ring


theorem activity_lower_from_target {N n : ℕ} {V L : Type*} [Fintype V] [Fintype L]
    (G : SharpPath N n V L) (i : Fin N) {H noise m : ℝ}
    (hn : ∀ t ∈ Icc 0 H, |G.driver t.toNNReal (.inr (.inl i))| ≤ noise)
    (hs : m ≤ mindActivity (G.state 0) i)
    (hm : ∀ t ∈ Icc 0 H,m ≤ G.target i t) :
    ∀ t ∈ Icc 0 H,m-2*noise ≤ mindActivity (G.state t) i := by
  intro t ht
  have hc := expConv_mono G.data.activity.ν_pos ht.1 hs
    intervalIntegrable_const (G.target_integrable i ht.1)
    (fun s hs ↦ hm s ⟨hs.1,hs.2.trans ht.2⟩)
  rw [RetellingSeparation.expConv_constant G.data.activity.ν_pos] at hc
  have he := abs_le.mp (G.activity_near_targetConv i hn t ht)
  change m ≤ G.targetConv i t at hc
  linarith [he.1]

theorem activity_pair_upper {N n : ℕ} {V L : Type*} [Fintype V] [Fintype L]
    (G : SharpPath N n V L) (i j : Fin N) {H noise M : ℝ}
    (hn : ∀ t ∈ Icc 0 H, ∀ k, |G.driver t.toNNReal (.inr (.inl k))| ≤ noise)
    (hs : mindActivity (G.state 0) i+mindActivity (G.state 0) j ≤ M)
    (hm : ∀ t ∈ Icc 0 H,G.target i t+G.target j t ≤ M) :
    ∀ t ∈ Icc 0 H,mindActivity (G.state t) i+mindActivity (G.state t) j ≤ M+4*noise := by
  intro t ht
  have hc := expConv_mono G.data.activity.ν_pos ht.1 hs
    ((G.target_integrable i ht.1).add (G.target_integrable j ht.1)) intervalIntegrable_const
    (fun s hs ↦ hm s ⟨hs.1,hs.2.trans ht.2⟩)
  rw [RetellingSeparation.expConv_constant G.data.activity.ν_pos] at hc
  have he := abs_le.mp (activity_affine_error G i j hn 1 1 0 ht)
  norm_num only [one_mul,zero_add,add_zero,abs_one] at he
  linarith [he.2]

theorem activity_pair_gap {N n : ℕ} {V L : Type*} [Fintype V] [Fintype L]
    (G : SharpPath N n V L) (i j : Fin N) {H noise gap : ℝ}
    (hn : ∀ t ∈ Icc 0 H, ∀ k, |G.driver t.toNNReal (.inr (.inl k))| ≤ noise)
    (hs : mindActivity (G.state 0) i=mindActivity (G.state 0) j)
    (hm : ∀ t ∈ Icc 0 H,gap ≤ G.target i t-G.target j t) :
    ∀ t ∈ Icc 0 H,
      gap*(1-Real.exp (-G.data.activity.ν*t))-4*noise ≤
        mindActivity (G.state t) i-mindActivity (G.state t) j := by
  intro t ht
  have hc := expConv_mono G.data.activity.ν_pos ht.1 (le_refl (0 : ℝ))
    intervalIntegrable_const ((G.target_integrable i ht.1).sub (G.target_integrable j ht.1))
    (fun s hs ↦ hm s ⟨hs.1,hs.2.trans ht.2⟩)
  rw [A617Judgment.Episodes.expConv_const G.data.activity.ν_pos] at hc
  simp only [mul_zero,zero_add,A617Judgment.Episodes.firstTail] at hc
  have he := abs_le.mp (activity_affine_error G i j hn 1 (-1) 0 ht)
  simp only [one_mul,neg_one_mul,add_zero,abs_one,abs_neg,hs,add_neg_cancel] at he
  simp only [← sub_eq_add_neg] at he
  linarith [he.1]

end
end MindFormal.A695GamesRoles
