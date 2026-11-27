import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.Compact
set_option linter.style.header false

/-!
02.20: an exact solution of a time-dependent field stays in a tube around an approximate path.
The field need only be Lipschitz on the tube, so kinks and clips in it are allowed; the tube's
width is a datum and the solution is shown never to leave it. Pure analysis, no mind.
-/

namespace MindFormal
noncomputable section
open Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 02.20: one piece. On [a,b] let x solve x' = v(t,x) from the right and stay in a set P, and let y
be continuous with right derivative y', stay in P, and have defect ‖y'−v(t,y)‖ ≤ ε. If each v(t,·)
is K-Lipschitz on the tube {z : ‖z−y(t)‖ ≤ r} ∩ P, ‖x(a)−y(a)‖ ≤ δ, and the Grönwall bound at the
piece's end is below r, then x stays in the tube and ‖x(t)−y(t)‖ ≤ gronwallBound δ K ε (t−a) on
[a,b]. A first exit would occur at a time where the bound is already below r. -/
theorem tube_enclosure {v : ℝ → E → E} {x y y' : ℝ → E} {P : Set E} {a b δ ε r : ℝ} {K : ℝ≥0}
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hxP : ∀ t ∈ Ico a b, x t ∈ P)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hyP : ∀ t ∈ Ico a b, y t ∈ P)
    (defect : ∀ t ∈ Ico a b, ‖y' t - v t (y t)‖ ≤ ε)
    (lip : ∀ t ∈ Ico a b, LipschitzOnWith K (v t) ({z | ‖z - y t‖ ≤ r} ∩ P))
    (start : ‖x a - y a‖ ≤ δ) (room : gronwallBound δ K ε (b - a) < r) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ gronwallBound δ K ε (t - a) := by
  rcases lt_or_ge a b with hab | hab
  swap
  · intro t ht
    obtain rfl : t = a := le_antisymm (ht.2.trans hab) ht.1
    rwa [sub_self, gronwallBound_x0]
  have hδ : 0 ≤ δ := (norm_nonneg _).trans start
  have hε : 0 ≤ ε := (norm_nonneg _).trans (defect a ⟨le_rfl, hab⟩)
  have hG : ∀ t ∈ Icc a b, gronwallBound δ K ε (t - a) < r := fun t ht ↦
    (gronwallBound_mono hδ hε K.coe_nonneg (by linarith [ht.2])).trans_lt room
  have hr : 0 ≤ r := by
    have h := hG a ⟨le_rfl, hab.le⟩
    rw [sub_self, gronwallBound_x0] at h
    linarith
  -- the Grönwall bound on any initial stretch [a,c] the solution has not left the tube before c
  have hbound : ∀ c ∈ Icc a b, (∀ t ∈ Ico a c, ‖x t - y t‖ ≤ r) →
      ∀ t ∈ Icc a c, ‖x t - y t‖ ≤ gronwallBound δ K ε (t - a) := by
    intro c hc hin
    have hsub : Ico a c ⊆ Ico a b := Ico_subset_Ico le_rfl hc.2
    have h := dist_le_of_approx_trajectories_ODE_of_mem (K := K) (v := v)
      (s := fun t ↦ {z | ‖z - y t‖ ≤ r} ∩ P) (f' := fun t ↦ v t (x t)) (εf := 0) (εg := ε) (δ := δ)
      (fun t ht ↦ lip t (hsub ht)) (hx.mono (Icc_subset_Icc le_rfl hc.2))
      (fun t ht ↦ hx' t (hsub ht)) (fun t _ ↦ by simp) (fun t ht ↦ ⟨hin t ht, hxP t (hsub ht)⟩)
      (hy.mono (Icc_subset_Icc le_rfl hc.2)) (fun t ht ↦ hy' t (hsub ht))
      (fun t ht ↦ by rw [dist_eq_norm]; exact defect t (hsub ht))
      (fun t ht ↦ ⟨by simpa using hr, hyP t (hsub ht)⟩) (by rw [dist_eq_norm]; exact start)
    intro t ht
    simpa only [dist_eq_norm, zero_add] using h t ht
  -- the solution never reaches the tube's edge on [a,b]
  have hinside : ∀ t ∈ Icc a b, ‖x t - y t‖ < r := by
    by_contra hne
    push Not at hne
    set S := Icc a b ∩ (fun t ↦ ‖x t - y t‖) ⁻¹' Ici r
    have hS : IsClosed S :=
      ((hx.sub hy).norm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hne' : S.Nonempty := hne
    have hbdd : BddBelow S := ⟨a, fun t ht ↦ ht.1.1⟩
    have hmem := hS.csInf_mem hne' hbdd
    set t0 := sInf S
    have hbefore : ∀ t ∈ Ico a t0, ‖x t - y t‖ ≤ r := by
      intro t ht
      by_contra hlt
      push Not at hlt
      have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hmem.1.2⟩, hlt.le⟩
      exact absurd (csInf_le hbdd htS) (not_le.mpr ht.2)
    have h0 := hbound t0 hmem.1 hbefore t0 ⟨hmem.1.1, le_rfl⟩
    have h1 := hG t0 hmem.1
    have h2 : r ≤ ‖x t0 - y t0‖ := hmem.2
    linarith
  exact hbound b ⟨hab.le, le_rfl⟩ (fun t ht ↦ (hinside t ⟨ht.1, ht.2.le⟩).le)

/-- 02.20: the pieces glued. Breakpoints τ k ≤ τ (k+1) for k < m. On piece k, x is continuous,
solves x' = v(t,x) from the right and stays in P; the approximate path y k is continuous with right
derivative y' k, stays in P, has defect at most ε k, and v(t,·) is K k-Lipschitz on the tube of
width r k around it. The start is within δ 0; at each break the Grönwall bound at the piece's end
plus the jump ‖y k − y (k+1)‖ there is at most δ (k+1); each piece's end bound is below its width.
Then on each piece ‖x(t) − y k(t)‖ ≤ gronwallBound (δ k) (K k) (ε k) (t − τ k). Any finite number
of pieces. -/
theorem tube_enclosure_pieces {v : ℝ → E → E} {x : ℝ → E} {P : Set E} {m : ℕ} {τ : ℕ → ℝ}
    {y y' : ℕ → ℝ → E} {δ ε r : ℕ → ℝ} {K : ℕ → ℝ≥0}
    (hτ : ∀ k < m, τ k ≤ τ (k + 1))
    (hx : ∀ k < m, ContinuousOn x (Icc (τ k) (τ (k + 1))))
    (hx' : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)), HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hxP : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)), x t ∈ P)
    (hy : ∀ k < m, ContinuousOn (y k) (Icc (τ k) (τ (k + 1))))
    (hy' : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)), HasDerivWithinAt (y k) (y' k t) (Ici t) t)
    (hyP : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)), y k t ∈ P)
    (defect : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)), ‖y' k t - v t (y k t)‖ ≤ ε k)
    (lip : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)),
      LipschitzOnWith (K k) (v t) ({z | ‖z - y k t‖ ≤ r k} ∩ P))
    (start : ‖x (τ 0) - y 0 (τ 0)‖ ≤ δ 0)
    (carry : ∀ k, k + 1 < m → gronwallBound (δ k) (K k) (ε k) (τ (k + 1) - τ k) +
      ‖y k (τ (k + 1)) - y (k + 1) (τ (k + 1))‖ ≤ δ (k + 1))
    (room : ∀ k < m, gronwallBound (δ k) (K k) (ε k) (τ (k + 1) - τ k) < r k) :
    ∀ k < m, ∀ t ∈ Icc (τ k) (τ (k + 1)),
      ‖x t - y k t‖ ≤ gronwallBound (δ k) (K k) (ε k) (t - τ k) := by
  have hone : ∀ k < m, ‖x (τ k) - y k (τ k)‖ ≤ δ k → ∀ t ∈ Icc (τ k) (τ (k + 1)),
      ‖x t - y k t‖ ≤ gronwallBound (δ k) (K k) (ε k) (t - τ k) := fun k hk hs ↦
    tube_enclosure (hx k hk) (hx' k hk) (hxP k hk) (hy k hk) (hy' k hk) (hyP k hk) (defect k hk)
      (lip k hk) hs (room k hk)
  have hstart : ∀ k < m, ‖x (τ k) - y k (τ k)‖ ≤ δ k := by
    intro k
    induction k with
    | zero => exact fun _ ↦ start
    | succ k ih =>
      intro hk
      have he := hone k (by omega) (ih (by omega)) (τ (k + 1)) ⟨hτ k (by omega), le_rfl⟩
      calc ‖x (τ (k + 1)) - y (k + 1) (τ (k + 1))‖
          ≤ ‖x (τ (k + 1)) - y k (τ (k + 1))‖ + ‖y k (τ (k + 1)) - y (k + 1) (τ (k + 1))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := (add_le_add he le_rfl).trans (carry k hk)
  exact fun k hk ↦ hone k hk (hstart k hk)

end
end MindFormal
