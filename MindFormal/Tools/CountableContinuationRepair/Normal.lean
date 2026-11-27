import MindFormal.Tools.ScalarComparison
import MindFormal.Tools.ForcedCorridor
set_option linter.style.header false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory
open scoped Topology

/-- An inward correction cannot amplify a free-input error by more than
two. This argument uses the actual signed corrections, including two faces. -/
theorem inward_upper {H δ : ℝ} (hH : 0 ≤ H)
    (x y f g : C(HorizonTime H, ℝ))
    (hzero : x ⟨0, le_rfl, hH⟩ - y ⟨0, le_rfl, hH⟩ =
      f ⟨0, le_rfl, hH⟩ - g ⟨0, le_rfl, hH⟩)
    (hin : ∀ s t, s ≤ t → (∀ u ∈ Icc s t, y u < x u) →
      x t - y t - (f t - g t) ≤ x s - y s - (f s - g s))
    (T : HorizonTime H) (hδ : 0 ≤ δ)
    (hfg : ∀ s, s ≤ T → |f s - g s| ≤ δ) : x T - y T ≤ 2 * δ := by
  let k : C(HorizonTime H, ℝ) := x - y - (f - g)
  have hk0 : k ⟨0, le_rfl, hH⟩ ≤ δ := by
    change x _ - y _ - (f _ - g _) ≤ δ
    rw [hzero, sub_self]
    exact hδ
  have hk : k T ≤ δ := by
    by_contra hn
    let c := (δ + k T) / 2
    have hc : δ < c := by dsimp [c]; linarith [lt_of_not_ge hn]
    have ht : c < k T := by dsimp [c]; linarith [lt_of_not_ge hn]
    obtain ⟨s, hs, he, ha⟩ := scalar_last_contact hH k T (hk0.trans hc.le) ht
    have hp : ∀ u ∈ Icc s T, y u < x u := by
      intro u hu
      have hku := ha u hu
      have hfu := (abs_le.mp (hfg u hu.2)).1
      change c ≤ x u - y u - (f u - g u) at hku
      linarith
    have hi := hin s T hs hp
    change k T ≤ k s at hi
    linarith
  have hf := (abs_le.mp (hfg T le_rfl)).2
  change x T - y T - (f T - g T) ≤ δ at hk
  linarith

/-- Literal normal-reflection data on a common product domain. An absent
face contributes zero; present faces need not contain zero. -/
structure NormalPath {H : ℝ} (hH : 0 ≤ H) {I : Type*}
    (lo hi : I → Option ℝ) (x : C(HorizonTime H, I → ℝ)) where
  lower : C(HorizonTime H, I → ℝ)
  upper : C(HorizonTime H, I → ℝ)
  lower_mono : ∀ i, Monotone (fun t : HorizonTime H ↦ lower t i)
  upper_mono : ∀ i, Monotone (fun t : HorizonTime H ↦ upper t i)
  lower_zero : lower ⟨0, le_rfl, hH⟩ = 0
  upper_zero : upper ⟨0, le_rfl, hH⟩ = 0
  lower_range : ∀ i b, lo i = some b → ∀ t, b ≤ x t i
  upper_range : ∀ i b, hi i = some b → ∀ t, x t i ≤ b
  lower_absent : ∀ i, lo i = none → ∀ t, lower t i = 0
  upper_absent : ∀ i, hi i = none → ∀ t, upper t i = 0
  lower_support : ∀ i b, lo i = some b → ∀ s t, s ≤ t →
    (∀ u ∈ Icc s t, b < x u i) → lower s i = lower t i
  upper_support : ∀ i b, hi i = some b → ∀ s t, s ≤ t →
    (∀ u ∈ Icc s t, x u i < b) → upper s i = upper t i

namespace NormalPath
variable {H : ℝ} {hH : 0 ≤ H} {I : Type*} {lo hi : I → Option ℝ}
  {x y : C(HorizonTime H, I → ℝ)}

def correction (p : NormalPath hH lo hi x) : C(HorizonTime H, I → ℝ) :=
  p.lower - p.upper

theorem inward (p : NormalPath hH lo hi x) (q : NormalPath hH lo hi y)
    (i : I) (s t : HorizonTime H) (hst : s ≤ t)
    (hp : ∀ u ∈ Icc s t, y u i < x u i) :
    p.correction t i - q.correction t i ≤ p.correction s i - q.correction s i := by
  have hl : p.lower s i = p.lower t i := by
    cases he : lo i with
    | none => rw [p.lower_absent i he, p.lower_absent i he]
    | some b => exact p.lower_support i b he s t hst fun u hu ↦
        (q.lower_range i b he u).trans_lt (hp u hu)
  have hu : q.upper s i = q.upper t i := by
    cases he : hi i with
    | none => rw [q.upper_absent i he, q.upper_absent i he]
    | some b => exact q.upper_support i b he s t hst fun u hu ↦
        (hp u hu).trans_le (p.upper_range i b he u)
  change p.lower t i - p.upper t i - (q.lower t i - q.upper t i) ≤
    p.lower s i - p.upper s i - (q.lower s i - q.upper s i)
  linarith [p.upper_mono i hst, q.lower_mono i hst]

/-- Causal sup-norm comparison for arbitrary normal product pushes. In
particular a floor and cap together still admit the constant two here. -/
theorem error [Fintype I] (p : NormalPath hH lo hi x) (q : NormalPath hH lo hi y)
    (f g : C(HorizonTime H, I → ℝ))
    (hx : ∀ t, x t = f t + p.correction t)
    (hy : ∀ t, y t = g t + q.correction t)
    (T : HorizonTime H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfg : ∀ s, s ≤ T → ‖f s - g s‖ ≤ δ) : ‖x T - y T‖ ≤ 2 * δ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * δ)).mpr
  intro i
  have hcoord (s) (hs : s ≤ T) : |f s i - g s i| ≤ δ :=
    (norm_le_pi_norm (f s - g s) i).trans (hfg s hs)
  have hz : x ⟨0, le_rfl, hH⟩ i - y ⟨0, le_rfl, hH⟩ i =
      f ⟨0, le_rfl, hH⟩ i - g ⟨0, le_rfl, hH⟩ i := by
    rw [hx, hy]
    simp [correction, p.lower_zero, p.upper_zero, q.lower_zero, q.upper_zero]
  have hin (s t) (hst : s ≤ t) (hp : ∀ u ∈ Icc s t, y u i < x u i) :
      x t i - y t i - (f t i - g t i) ≤
        x s i - y s i - (f s i - g s i) := by
    have hh := p.inward q i s t hst hp
    simp only [hx, hy, Pi.add_apply] at ⊢
    linarith
  have hu := inward_upper hH (pathCoordinate x i) (pathCoordinate y i)
    (pathCoordinate f i) (pathCoordinate g i) hz hin T hδ hcoord
  have hl := inward_upper hH (pathCoordinate y i) (pathCoordinate x i)
    (pathCoordinate g i) (pathCoordinate f i) (by
      change y ⟨0, le_rfl, hH⟩ i - x ⟨0, le_rfl, hH⟩ i =
        g ⟨0, le_rfl, hH⟩ i - f ⟨0, le_rfl, hH⟩ i
      linarith) (by
      intro s t hst hp
      have hh := q.inward p i s t hst hp
      change y t i - x t i - (g t i - f t i) ≤
        y s i - x s i - (g s i - f s i)
      simp only [hx, hy, Pi.add_apply] at ⊢
      linarith) T hδ (fun s hs ↦ by
        change |g s i - f s i| ≤ δ
        simpa only [abs_sub_comm] using hcoord s hs)
  change x T i - y T i ≤ _ at hu
  change y T i - x T i ≤ _ at hl
  change |x T i - y T i| ≤ _
  exact abs_le.mpr ⟨by linarith, hu⟩

end NormalPath
end
end MindFormal.CountableContinuationRepair
