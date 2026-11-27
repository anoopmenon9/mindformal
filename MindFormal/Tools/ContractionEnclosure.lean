import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.Compact
set_option linter.style.header false

/-!
02.20: an exact solution of a time-dependent field stays in a tube around an approximate path whose
width follows Grönwall's bound at the field's one-sided Lipschitz constant μ (its logarithmic norm
in a stated norm z ↦ ‖Lz‖) in place of its Lipschitz constant. μ may be zero or negative: the width
then stays within δ + εt, or within the larger of δ and ε/|μ|, where a Lipschitz constant K makes it
grow as e^{Kt}. Glued across pieces. Pure analysis, no mind.
-/

namespace MindFormal
noncomputable section
open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- 02.20: a real affine in a quantity e lying between 1 and E is at most the larger of its values
at 1 and at E. -/
theorem mul_le_max_of_between {A e E : ℝ} (h1 : min 1 E ≤ e) (h2 : e ≤ max 1 E) :
    A * e ≤ max (A * 1) (A * E) := by
  rcases le_total 0 A with hA | hA <;> rcases le_total 1 E with hE | hE
  · rw [max_eq_right hE] at h2; exact le_max_of_le_right (mul_le_mul_of_nonneg_left h2 hA)
  · rw [max_eq_left hE] at h2; exact le_max_of_le_left (mul_le_mul_of_nonneg_left h2 hA)
  · rw [min_eq_left hE] at h1; exact le_max_of_le_left (mul_le_mul_of_nonpos_left h1 hA)
  · rw [min_eq_right hE] at h1; exact le_max_of_le_right (mul_le_mul_of_nonpos_left h1 hA)

/-- 02.20: on [0,h] Grönwall's bound at any rate μ, positive, zero or negative, is at most the
larger of its values at the two ends. -/
theorem gronwallBound_le_max {δ μ ε h s : ℝ} (hε : 0 ≤ ε) (hs : s ∈ Icc 0 h) :
    gronwallBound δ μ ε s ≤ max δ (gronwallBound δ μ ε h) := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [gronwallBound_K0]
    exact le_max_of_le_right (by nlinarith [hs.2])
  · simp only [gronwallBound_of_K_ne_0 hμ]
    set A := δ + ε / μ with hA
    have key : ∀ e : ℝ, δ * e + ε / μ * (e - 1) = A * e - ε / μ := fun e ↦ by rw [hA]; ring
    have hδ : δ = A * 1 - ε / μ := by rw [hA]; ring
    rw [key, key]
    calc A * Real.exp (μ * s) - ε / μ ≤ max (A * 1) (A * Real.exp (μ * h)) - ε / μ :=
          sub_le_sub_right (mul_le_max_of_between ?_ ?_) _
      _ = max δ (A * Real.exp (μ * h) - ε / μ) := by rw [← max_sub_sub_right, ← hδ]
    · rcases le_total 0 μ with h0 | h0
      · exact (min_le_left _ _).trans (Real.one_le_exp (mul_nonneg h0 hs.1))
      · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.2 h0))
    · rcases le_total 0 μ with h0 | h0
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 h0)).trans (le_max_right _ _)
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h0 hs.1)).trans
          (le_max_left _ _)

/-- 02.20: Grönwall's bound at the end of [0,h], from any upper bound E of e^{μh} and any sign of μ:
at most δE + εh·max(1,E), since (e^{μh} − 1)/μ = ∫₀ʰ e^{μs} ds. -/
theorem gronwallBound_le_of_exp_le {δ μ ε h E : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hh : 0 ≤ h)
    (hE : Real.exp (μ * h) ≤ E) :
    gronwallBound δ μ ε h ≤ δ * E + ε * h * max 1 E := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [gronwallBound_K0, zero_mul, Real.exp_zero] at hE ⊢
    nlinarith [le_max_left 1 E, mul_nonneg hε hh]
  · rw [gronwallBound_of_K_ne_0 hμ]
    have hq : (Real.exp (μ * h) - 1) / μ ≤ h * max 1 E := by
      rcases lt_or_gt_of_ne hμ with hneg | hpos
      · rw [div_le_iff_of_neg hneg]
        have h1 := Real.add_one_le_exp (μ * h)
        have h2 : h * max 1 E * μ ≤ h * 1 * μ :=
          mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hh) hneg.le
        linarith
      · rw [div_le_iff₀ hpos]
        have h1 := Real.add_one_le_exp (-(μ * h))
        have h2 : Real.exp (-(μ * h)) * Real.exp (μ * h) = 1 := by
          rw [← Real.exp_add]; simp
        have h3 : Real.exp (μ * h) ≤ max 1 E := hE.trans (le_max_right _ _)
        have h4 : 0 ≤ μ * h := mul_nonneg hpos.le hh
        nlinarith [Real.exp_pos (μ * h), Real.exp_pos (-(μ * h))]
    calc δ * Real.exp (μ * h) + ε / μ * (Real.exp (μ * h) - 1)
        = δ * Real.exp (μ * h) + ε * ((Real.exp (μ * h) - 1) / μ) := by ring
      _ ≤ δ * E + ε * (h * max 1 E) := by gcongr
      _ = _ := by ring

/-- 02.20: THE CONTRACTION ENCLOSURE, one piece. On [a,b] let x solve x' = v(t,x) from the right
and stay in a set P, and let y be continuous with right derivative y'. Distances are measured by
z ↦ ‖Lz‖ for a continuous linear map L (a weighted sup norm when L scales coordinates). Suppose the
path's defect is at most ε, ‖L(y'(t) − v(t,y(t)))‖ ≤ ε; on the tube {z ∈ P : ‖L(z − y(t))‖ ≤ r} the
field's one-sided Lipschitz constant against the path is at most μ, of any sign: for every small
h > 0, ‖L(z − y(t) + h(v(t,z) − v(t,y(t))))‖ ≤ (1 + hμ)‖L(z − y(t))‖; ‖L(x(a) − y(a))‖ ≤ δ; and the
larger of δ and the bound's end value is below r. Then x stays in the tube and
‖L(x(t) − y(t))‖ ≤ gronwallBound δ μ ε (t − a) on [a,b]. -/
theorem contraction_enclosure {v : ℝ → E → E} {x y y' : ℝ → E} {P : Set E} {L : E →L[ℝ] F}
    {a b δ ε r μ : ℝ}
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hxP : ∀ t ∈ Ico a b, x t ∈ P)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (defect : ∀ t ∈ Ico a b, ‖L (y' t - v t (y t))‖ ≤ ε)
    (osl : ∀ t ∈ Ico a b, ∀ z ∈ P, ‖L (z - y t)‖ ≤ r → ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
      ‖L (z - y t + h • (v t z - v t (y t)))‖ ≤ (1 + h * μ) * ‖L (z - y t)‖)
    (start : ‖L (x a - y a)‖ ≤ δ) (room : max δ (gronwallBound δ μ ε (b - a)) < r) :
    ∀ t ∈ Icc a b, ‖L (x t - y t)‖ ≤ gronwallBound δ μ ε (t - a) := by
  rcases lt_or_ge a b with hab | hab
  swap
  · intro t ht
    obtain rfl : t = a := le_antisymm (ht.2.trans hab) ht.1
    rwa [sub_self, gronwallBound_x0]
  have hε : 0 ≤ ε := (norm_nonneg _).trans (defect a ⟨le_rfl, hab⟩)
  have hG : ∀ t ∈ Icc a b, gronwallBound δ μ ε (t - a) < r := fun t ht ↦
    (gronwallBound_le_max hε ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_lt room
  set f : ℝ → ℝ := fun t ↦ ‖L (x t - y t)‖ with hf
  have hfc : ContinuousOn f (Icc a b) := (L.continuous.comp_continuousOn (hx.sub hy)).norm
  -- the bound on any initial stretch [a,c] the solution has not left the tube before c
  have hbound : ∀ c ∈ Icc a b, (∀ t ∈ Ico a c, f t ≤ r) →
      ∀ t ∈ Icc a c, f t ≤ gronwallBound δ μ ε (t - a) := by
    intro c hc hin
    have hsub : Ico a c ⊆ Ico a b := Ico_subset_Ico le_rfl hc.2
    refine le_gronwallBound_of_liminf_deriv_right_le (f' := fun t ↦ μ * f t + ε)
      (hfc.mono (Icc_subset_Icc le_rfl hc.2)) (fun t ht ρ hρ ↦ ?_) start (fun _ _ ↦ le_rfl)
    have htb := hsub ht
    have hd : HasDerivWithinAt (fun s ↦ L (x s - y s)) (L (v t (x t) - y' t)) (Ici t) t :=
      L.hasFDerivAt.comp_hasDerivWithinAt t ((hx' t htb).sub (hy' t htb))
    obtain ⟨h₀, hh₀, hosl⟩ := osl t htb (x t) (hxP t htb) (hin t ht)
    have hη : 0 < (ρ - (μ * f t + ε)) / 2 := by linarith
    have hlo := (hasDerivWithinAt_iff_isLittleO.mp hd).def hη
    have hdef : ‖L (v t (y t) - y' t)‖ ≤ ε := by
      rw [← norm_neg, ← map_neg, neg_sub]; exact defect t htb
    refine Eventually.frequently ?_
    filter_upwards [nhdsWithin_mono t Ioi_subset_Ici_self hlo,
      Ioo_mem_nhdsGT (show t < t + h₀ by linarith), self_mem_nhdsWithin] with s hs hs₀ hs₁
    have hk : 0 < s - t := sub_pos.mpr hs₁
    have h1 := hosl (s - t) ⟨hk, by linarith [hs₀.2]⟩
    rw [Real.norm_eq_abs, abs_of_pos hk] at hs
    have hsplit : L (x s - y s) = L (x t - y t + (s - t) • (v t (x t) - v t (y t))) +
        (s - t) • L (v t (y t) - y' t) +
        (L (x s - y s) - L (x t - y t) - (s - t) • L (v t (x t) - y' t)) := by
      simp only [map_add, map_sub, map_smul, smul_sub]
      abel
    have h2 : f s ≤ (1 + (s - t) * μ) * f t + (s - t) * ε + (ρ - (μ * f t + ε)) / 2 * (s - t) := by
      change ‖L (x s - y s)‖ ≤ _
      rw [hsplit]
      refine (norm_add₃_le).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
      gcongr
    rw [inv_mul_lt_iff₀ hk]
    nlinarith
  -- the solution never reaches the tube's edge on [a,b]
  have hinside : ∀ t ∈ Icc a b, f t < r := by
    by_contra hne
    push Not at hne
    set S := Icc a b ∩ f ⁻¹' Ici r
    have hS : IsClosed S := hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hne' : S.Nonempty := hne
    have hbdd : BddBelow S := ⟨a, fun t ht ↦ ht.1.1⟩
    have hmem := hS.csInf_mem hne' hbdd
    set t0 := sInf S
    have hbefore : ∀ t ∈ Ico a t0, f t ≤ r := by
      intro t ht
      by_contra hlt
      push Not at hlt
      have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hmem.1.2⟩, hlt.le⟩
      exact absurd (csInf_le hbdd htS) (not_le.mpr ht.2)
    have h0 := hbound t0 hmem.1 hbefore t0 ⟨hmem.1.1, le_rfl⟩
    have h1 := hG t0 hmem.1
    have h2 : r ≤ f t0 := hmem.2
    linarith
  exact hbound b ⟨hab.le, le_rfl⟩ (fun t ht ↦ (hinside t ⟨ht.1, ht.2.le⟩).le)

/-- 02.20: THE CONTRACTION ENCLOSURE, the pieces glued. Breakpoints τ k ≤ τ (k+1) for k < m. On
piece k, x is continuous, solves x' = v(t,x) from the right and stays in P; the approximate path
y k is continuous with right derivative y' k and defect at most ε k in the norm z ↦ ‖Lz‖, and the
field's one-sided Lipschitz constant against it on the tube of width r k is at most μ k, of any
sign. The start is within δ 0; at each break the bound's end value plus the jump
‖L(y k − y (k+1))‖ there is at most δ (k+1); on each piece the larger of δ k and the bound's end
value is below r k. Then on each piece
‖L(x(t) − y k(t))‖ ≤ gronwallBound (δ k) (μ k) (ε k) (t − τ k). Any finite number of pieces. -/
theorem contraction_enclosure_pieces {v : ℝ → E → E} {x : ℝ → E} {P : Set E} {L : E →L[ℝ] F}
    {m : ℕ} {τ : ℕ → ℝ} {y y' : ℕ → ℝ → E} {δ ε r μ : ℕ → ℝ}
    (hτ : ∀ k < m, τ k ≤ τ (k + 1))
    (hx : ∀ k < m, ContinuousOn x (Icc (τ k) (τ (k + 1))))
    (hx' : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)), HasDerivWithinAt x (v t (x t)) (Ici t) t)
    (hxP : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)), x t ∈ P)
    (hy : ∀ k < m, ContinuousOn (y k) (Icc (τ k) (τ (k + 1))))
    (hy' : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)), HasDerivWithinAt (y k) (y' k t) (Ici t) t)
    (defect : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)), ‖L (y' k t - v t (y k t))‖ ≤ ε k)
    (osl : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)), ∀ z ∈ P, ‖L (z - y k t)‖ ≤ r k →
      ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
        ‖L (z - y k t + h • (v t z - v t (y k t)))‖ ≤ (1 + h * μ k) * ‖L (z - y k t)‖)
    (start : ‖L (x (τ 0) - y 0 (τ 0))‖ ≤ δ 0)
    (carry : ∀ k, k + 1 < m → gronwallBound (δ k) (μ k) (ε k) (τ (k + 1) - τ k) +
      ‖L (y k (τ (k + 1)) - y (k + 1) (τ (k + 1)))‖ ≤ δ (k + 1))
    (room : ∀ k < m, max (δ k) (gronwallBound (δ k) (μ k) (ε k) (τ (k + 1) - τ k)) < r k) :
    ∀ k < m, ∀ t ∈ Icc (τ k) (τ (k + 1)),
      ‖L (x t - y k t)‖ ≤ gronwallBound (δ k) (μ k) (ε k) (t - τ k) := by
  have hone : ∀ k < m, ‖L (x (τ k) - y k (τ k))‖ ≤ δ k → ∀ t ∈ Icc (τ k) (τ (k + 1)),
      ‖L (x t - y k t)‖ ≤ gronwallBound (δ k) (μ k) (ε k) (t - τ k) := fun k hk hs ↦
    contraction_enclosure (hx k hk) (hx' k hk) (hxP k hk) (hy k hk) (hy' k hk) (defect k hk)
      (osl k hk) hs (room k hk)
  have hstart : ∀ k < m, ‖L (x (τ k) - y k (τ k))‖ ≤ δ k := by
    intro k
    induction k with
    | zero => exact fun _ ↦ start
    | succ k ih =>
      intro hk
      have he := hone k (by omega) (ih (by omega)) (τ (k + 1)) ⟨hτ k (by omega), le_rfl⟩
      calc ‖L (x (τ (k + 1)) - y (k + 1) (τ (k + 1)))‖
          = ‖L (x (τ (k + 1)) - y k (τ (k + 1))) +
              L (y k (τ (k + 1)) - y (k + 1) (τ (k + 1)))‖ := by
            rw [← map_add, sub_add_sub_cancel]
        _ ≤ ‖L (x (τ (k + 1)) - y k (τ (k + 1)))‖ +
              ‖L (y k (τ (k + 1)) - y (k + 1) (τ (k + 1)))‖ := norm_add_le _ _
        _ ≤ _ := (add_le_add he le_rfl).trans (carry k hk)
  exact fun k hk ↦ hone k hk (hstart k hk)

end
end MindFormal
