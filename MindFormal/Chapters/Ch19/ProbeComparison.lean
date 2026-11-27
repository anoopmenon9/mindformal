import MindFormal.Chapters.Ch19.Probe
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ProjectedProbe
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def feedback (Lψ σ : ℝ) (R : Finset (Fin N)) (W : Fin N → Fin N → ℝ) : ℝ :=
  (Lψ/σ)*∑ j, ∑ k : R, |W j k|

def offset (Lψ σ Z : ℝ) (K other : Fin N → ℝ) : ℝ :=
  (Lψ/σ)*(Z*∑ j, K j+∑ j, other j)

/-- PV20.1.8–9 on two actual global runs of one instance, over any nonnegative
window. Every receiver innovation increment is matched; the stored matrix need
not be the current matrix. The raw-input bill includes all changes since storage. -/
theorem probe_comparison_ceiling (G G' : PhysicalGlobalData N n T Λ) (hd : G'.data = G.data)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (R : Finset (Fin N))
    (W : Fin N → Fin N → ℝ) (K other : Fin N → ℝ)
    {a H Z d₀ : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (hd₀ : 0 ≤ d₀)
    (z : HorizonTime H → EuclideanSpace ℝ (Fin N))
    (hz : ∀ s, z s ∈ Sᗮ) (hZ : ∀ s, ‖z s‖ ≤ Z)
    (hK : ∀ j, ‖Sᗮ.orthogonalProjectionOnto (WithLp.toLp 2 (W j))‖ ≤ K j)
    (inputs : Set ℝ) (Lψ : ℝ≥0) (hψ : LipschitzOnWith Lψ G.data.transform.ψ inputs)
    (hI : ∀ s : HorizonTime H, ∀ j, raw G (a+s) j ∈ inputs ∧ raw G' (a+s) j ∈ inputs)
    (hbill : ∀ s : HorizonTime H, ∀ j,
      |raw G (a+s) j-raw G' (a+s) j-inner ℝ (WithLp.toLp 2 (W j)) (z s)-
        ∑ k : R, W j k*(G.x (a+s) k-G'.x (a+s) k)| ≤ other j)
    (hdriver : ∀ s : HorizonTime H, ∀ i : R,
      G.driver (a+s).toNNReal (.inr (.inl i))-G.driver a.toNNReal (.inr (.inl i)) =
        G'.driver (a+s).toNNReal (.inr (.inl i))-G'.driver a.toNNReal (.inr (.inl i)))
    (hstart : ‖fun i : R ↦ G.x a i-G'.x a i‖ ≤ d₀)
    {L : ℝ} (hfeedback : feedback Lψ G.data.activity.σ R W ≤ L) :
    ∀ s : HorizonTime H, ‖fun i : R ↦ G.x (a+s) i-G'.x (a+s) i‖ ≤
      d₀*Real.exp (G.data.activity.ν*(L-1)*s) +
        offset Lψ G.data.activity.σ Z K other *
          probeFactor G.data.activity.ν (L) s := by
  have hk0 : ∀ j, 0 ≤ K j := fun j ↦ (norm_nonneg _).trans (hK j)
  have ho0 : ∀ j, 0 ≤ other j := fun j ↦ (abs_nonneg _).trans (hbill ⟨0,le_rfl,hH⟩ j)
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ ⟨0,le_rfl,hH⟩)
  have hl0 : 0 ≤ feedback Lψ G.data.activity.σ R W :=
    mul_nonneg (div_nonneg Lψ.coe_nonneg G.data.activity.σ_pos.le)
      (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
  have hl : 0 ≤ L := hl0.trans hfeedback
  have hΔ : 0 ≤ offset Lψ G.data.activity.σ Z K other :=
    mul_nonneg (div_nonneg Lψ.coe_nonneg G.data.activity.σ_pos.le)
      (add_nonneg (mul_nonneg hZ0 (Finset.sum_nonneg fun j _ ↦ hk0 j))
        (Finset.sum_nonneg fun j _ ↦ ho0 j))
  have hb := paired_reflected_comparison hH G.data.activity.ν_pos hΔ hl hd₀
    (fun i : R ↦ activityWindow G a i) (fun i : R ↦ activityWindow G' a i)
    (fun i : R ↦ noiseWindow G a i) (fun i : R ↦ noiseWindow G' a i)
    (fun i : R ↦ fun s ↦ G.target i (a+s)) (fun i : R ↦ fun s ↦ G'.target i (a+s))
    (fun i ↦ window_dynamics G ha hH i) (fun i ↦ by
      have hh := window_dynamics G' ha hH i
      rw [hd] at hh
      exact hh)
    (by intro i s; simpa only [noiseWindow,ContinuousMap.coe_mk,add_zero] using hdriver s i)
    (by simpa only [activityWindow,ContinuousMap.coe_mk,add_zero] using hstart)
    (by
      intro s i
      apply (target_bound G G' hd S R W K other (z s) (hz s) (hZ s)
        hK inputs Lψ hψ (hI s) (hbill s) i).trans
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hfeedback (norm_nonneg _)))
  intro s
  simpa only [activityWindow,ContinuousMap.coe_mk,probe_gronwall G.data.activity.ν_pos] using hb s

/-- PV20.1.8–9 on two actual global runs of one instance, over any nonnegative
window. Every receiver innovation increment is matched; the stored matrix need
not be the current matrix. The raw-input bill includes all changes since storage. -/
theorem probe_comparison (G G' : PhysicalGlobalData N n T Λ) (hd : G'.data = G.data)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (R : Finset (Fin N))
    (W : Fin N → Fin N → ℝ) (K other : Fin N → ℝ)
    {a H Z d₀ : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (hd₀ : 0 ≤ d₀)
    (z : HorizonTime H → EuclideanSpace ℝ (Fin N))
    (hz : ∀ s, z s ∈ Sᗮ) (hZ : ∀ s, ‖z s‖ ≤ Z)
    (hK : ∀ j, ‖Sᗮ.orthogonalProjectionOnto (WithLp.toLp 2 (W j))‖ ≤ K j)
    (inputs : Set ℝ) (Lψ : ℝ≥0) (hψ : LipschitzOnWith Lψ G.data.transform.ψ inputs)
    (hI : ∀ s : HorizonTime H, ∀ j, raw G (a+s) j ∈ inputs ∧ raw G' (a+s) j ∈ inputs)
    (hbill : ∀ s : HorizonTime H, ∀ j,
      |raw G (a+s) j-raw G' (a+s) j-inner ℝ (WithLp.toLp 2 (W j)) (z s)-
        ∑ k : R, W j k*(G.x (a+s) k-G'.x (a+s) k)| ≤ other j)
    (hdriver : ∀ s : HorizonTime H, ∀ i : R,
      G.driver (a+s).toNNReal (.inr (.inl i))-G.driver a.toNNReal (.inr (.inl i)) =
        G'.driver (a+s).toNNReal (.inr (.inl i))-G'.driver a.toNNReal (.inr (.inl i)))
    (hstart : ‖fun i : R ↦ G.x a i-G'.x a i‖ ≤ d₀) :
    ∀ s : HorizonTime H, ‖fun i : R ↦ G.x (a+s) i-G'.x (a+s) i‖ ≤
      d₀*Real.exp (G.data.activity.ν*(feedback Lψ G.data.activity.σ R W-1)*s) +
        offset Lψ G.data.activity.σ Z K other *
          probeFactor G.data.activity.ν (feedback Lψ G.data.activity.σ R W) s := by
  exact probe_comparison_ceiling G G' hd S R W K other ha hH hd₀ z hz hZ hK
    inputs Lψ hψ hI hbill hdriver hstart le_rfl

/-- A selective aware read with margin μ requires a difference of at least
2μ. This applies separately to every charged candidate meaning carrier. -/
theorem selective_exclusion {x y bound α μ : ℝ} (hb : |x - y| ≤ bound)
    (hmargin : bound < 2 * μ) : ¬ (α+μ ≤ x ∧ y ≤ α-μ) := by
  rintro ⟨hp,hn⟩
  have hh := (le_abs_self (x-y)).trans hb
  linarith

end
end MindFormal.ProjectedProbe
