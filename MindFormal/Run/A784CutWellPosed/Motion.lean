import MindFormal.Run.A784CutWellPosed.Second
import MindFormal.Run.A784CutWellPosed.Calculus
set_option linter.style.header false

/-! A common gap and the delay: the mixed responses and the motion of a best gap.

At the durations `gapPoint t V δ ℓ d` (every gap position of `V` at `ℓ`, the delay position `δ`
at `d`, the others `t`), `J(ℓ, d)` is the sum over gap positions of the product with that gap
factor's generator inserted. Inside a box where the continuation functions of the product and of
its once- and twice-inserted products lie in the generator domains and the twice-inserted
products depend continuously on the durations: `∂_ℓ J` is the sum over pairs of gap positions of
the product with generators inserted at both (twice at one position) (`gap_dJ_dℓ`); `∂_d J` is
the sum over gap positions of the product with the gap generator and also the delay generator
inserted at the delay factor (`gap_dJ_dd`); and on a differentiable branch `ℓ*(d)` of zeros of
`J` with `∂_ℓ J < 0` the best gap moves at `-∂_d J / ∂_ℓ J`, growing, holding or shrinking exactly
as the complete mixed response `∂_d J` is positive, zero or negative (`gap_motion`). -/

namespace MindFormal.A784CutWellPosed.Spacing
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A764RetentionMonotone A775KilledProbe
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {P : Set X}
  {S : ℕ → Flow P} {μ₀ : Measure X} {M : ℕ} {H : X → ℝ}

/-- The durations with every gap position at `ℓ` and the delay at `d`. -/
def gapPoint (t : ℕ → ℝ) (V : Finset ℕ) (δ : ℕ) (ℓ d : ℝ) : ℕ → ℝ :=
  Function.update (shift t V ℓ) δ d

variable (S μ₀ M H) in
/-- `J(ℓ, d)`: the sum over gap positions of the product with that gap factor's generator. -/
def gapJ (t : ℕ → ℝ) (V : Finset ℕ) (δ : ℕ) (ℓ d : ℝ) : ℝ :=
  ∑ k ∈ V, ins1 S μ₀ M H (gapPoint t V δ ℓ d) k

variable (S μ₀ M H) in
/-- The mixed gap response: generators inserted at both gap positions (twice at one). -/
def gapJℓ (t : ℕ → ℝ) (V : Finset ℕ) (δ : ℕ) (ℓ d : ℝ) : ℝ :=
  ∑ k ∈ V, ∑ j ∈ V, ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H) (gapPoint t V δ ℓ d) j k

variable (S μ₀ M H) in
/-- The complete mixed response: the gap generator and the delay generator inserted. -/
def gapJd (t : ℕ → ℝ) (V : Finset ℕ) (δ : ℕ) (ℓ d : ℝ) : ℝ :=
  ∑ k ∈ V, ins2 S μ₀ M H (gapPoint t V δ ℓ d) k δ

theorem gapPoint_shift {t : ℕ → ℝ} {V : Finset ℕ} {δ : ℕ} (hδ : δ ∉ V) (ℓ₀ ℓ d : ℝ) :
    gapPoint t V δ ℓ d = shift (gapPoint t V δ ℓ₀ d) V ℓ := by
  funext i
  simp only [gapPoint, shift, Function.update_apply]
  by_cases hi : i = δ
  · subst hi; simp [hδ]
  · simp only [hi, ite_false]
    split_ifs <;> rfl

theorem gapPoint_update (t : ℕ → ℝ) (V : Finset ℕ) (δ : ℕ) (ℓ d d' : ℝ) :
    gapPoint t V δ ℓ d' = Function.update (gapPoint t V δ ℓ d) δ d' := by
  simp only [gapPoint, Function.update_idem]

theorem gapPoint_gap {t : ℕ → ℝ} {V : Finset ℕ} {δ : ℕ} (hδ : δ ∉ V) {ℓ d : ℝ} {i : ℕ}
    (hi : i ∈ V) : gapPoint t V δ ℓ d i = ℓ := by
  rw [gapPoint, Function.update_of_ne (by rintro rfl; exact hδ hi)]
  simp [shift, hi]

theorem gapPoint_delay (t : ℕ → ℝ) (V : Finset ℕ) (δ : ℕ) (ℓ d : ℝ) :
    gapPoint t V δ ℓ d δ = d := by simp [gapPoint]

/-- **The mixed gap response is `∂_ℓ J`.** -/
theorem gap_dJ_dℓ (hμ : OnP P μ₀) (hH : BoundedRead H) {t : ℕ → ℝ} {V : Finset ℕ} {δ : ℕ}
    (hδ : δ ∉ V) (hWM : ∀ i ∈ insert δ V, i < M) {ℓ₀ d₀ ρ : ℝ} (hρ : 0 < ρ)
    (hpos : ∀ y, InBox (gapPoint t V δ ℓ₀ d₀) (gapPoint t V δ ℓ₀ d₀) (insert δ V) ρ y →
      ∀ i ∈ insert δ V, 0 < y i)
    (hdom : DomBox S M H (gapPoint t V δ ℓ₀ d₀) (gapPoint t V δ ℓ₀ d₀) (insert δ V) ρ)
    (hcont : ContBox S μ₀ M H (gapPoint t V δ ℓ₀ d₀) (gapPoint t V δ ℓ₀ d₀) (insert δ V) ρ) :
    HasDerivAt (fun ℓ ↦ gapJ S μ₀ M H t V δ ℓ d₀) (gapJℓ S μ₀ M H t V δ ℓ₀ d₀) ℓ₀ := by
  unfold gapJ gapJℓ
  refine HasDerivAt.fun_sum fun k hk ↦ ?_
  have h := ins1_shared hμ hH (Finset.subset_insert δ V) hρ hWM hpos hdom hcont
    (fun i hi ↦ gapPoint_gap hδ hi) (Finset.mem_insert_of_mem hk)
  have heq : (fun ℓ ↦ ins1 S μ₀ M H (gapPoint t V δ ℓ d₀) k) =
      fun ℓ ↦ ins1 S μ₀ M H (shift (gapPoint t V δ ℓ₀ d₀) V ℓ) k := by
    funext ℓ; rw [gapPoint_shift hδ ℓ₀]
  rw [heq]
  exact h

/-- **The complete mixed response is `∂_d J`.** -/
theorem gap_dJ_dd (hμ : OnP P μ₀) (hH : BoundedRead H) {t : ℕ → ℝ} {V : Finset ℕ} {δ : ℕ}
    (hδV : ∀ k ∈ V, k < δ) (hWM : ∀ i ∈ insert δ V, i < M) {ℓ₀ d₀ ρ : ℝ}
    (hpos : ∀ y, InBox (gapPoint t V δ ℓ₀ d₀) (gapPoint t V δ ℓ₀ d₀) (insert δ V) ρ y →
      ∀ i ∈ insert δ V, 0 < y i)
    (hdom : DomBox S M H (gapPoint t V δ ℓ₀ d₀) (gapPoint t V δ ℓ₀ d₀) (insert δ V) ρ)
    (hcont : ContBox S μ₀ M H (gapPoint t V δ ℓ₀ d₀) (gapPoint t V δ ℓ₀ d₀) (insert δ V) ρ)
    (hρ : 0 < ρ) :
    HasDerivAt (fun d ↦ gapJ S μ₀ M H t V δ ℓ₀ d) (gapJd S μ₀ M H t V δ ℓ₀ d₀) d₀ := by
  unfold gapJ gapJd
  refine HasDerivAt.fun_sum fun k hk ↦ ?_
  have hc : InBox (gapPoint t V δ ℓ₀ d₀) (gapPoint t V δ ℓ₀ d₀) (insert δ V) ρ
      (gapPoint t V δ ℓ₀ d₀) := ⟨fun i _ ↦ by rw [sub_self, abs_zero]; exact hρ, fun _ _ ↦ rfl⟩
  have h := ins1_deriv_gt hμ hH hWM hpos hdom hcont hc (Finset.mem_insert_self δ V)
    (Finset.mem_insert_of_mem hk) (hδV k hk)
  rw [gapPoint_delay] at h
  have heq : (fun d ↦ ins1 S μ₀ M H (gapPoint t V δ ℓ₀ d) k) =
      fun d ↦ ins1 S μ₀ M H (Function.update (gapPoint t V δ ℓ₀ d₀) δ d) k := by
    funext d; rw [gapPoint_update t V δ ℓ₀ d₀]
  rw [heq]
  exact h

theorem InBox.sub {c c' : ℕ → ℝ} {W : Finset ℕ} {ρ : ℝ} (hc : ∀ i ∈ W, |c' i - c i| ≤ ρ / 2)
    (hoff : ∀ i ∉ W, c' i = c i) {y : ℕ → ℝ} (hy : InBox c' c' W (ρ / 2) y) : InBox c c W ρ y := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ (hy.2 i hi).trans (hoff i hi)⟩
  calc |y i - c i| ≤ |y i - c' i| + |c' i - c i| := by simpa using abs_sub_le (y i) (c' i) (c i)
    _ < ρ / 2 + ρ / 2 := add_lt_add_of_lt_of_le (hy.1 i hi) (hc i hi)
    _ = ρ := by ring

theorem gapPoint_near {t : ℕ → ℝ} {V : Finset ℕ} {δ : ℕ} (hδ : δ ∉ V) {ℓ₀ d₀ ℓ d η : ℝ}
    (hℓ : |ℓ - ℓ₀| ≤ η) (hd : |d - d₀| ≤ η) :
    (∀ i ∈ insert δ V, |gapPoint t V δ ℓ d i - gapPoint t V δ ℓ₀ d₀ i| ≤ η) ∧
      ∀ i ∉ insert δ V, gapPoint t V δ ℓ d i = gapPoint t V δ ℓ₀ d₀ i := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases Finset.mem_insert.mp hi with h | h
    · subst h; rw [gapPoint_delay, gapPoint_delay]; exact hd
    · rw [gapPoint_gap hδ h, gapPoint_gap hδ h]; exact hℓ
  · have hiδ : i ≠ δ := fun h ↦ hi (h ▸ Finset.mem_insert_self _ _)
    have hiV : i ∉ V := fun h ↦ hi (Finset.mem_insert_of_mem h)
    simp [gapPoint, Function.update_of_ne hiδ, shift, hiV]

/-- **The motion of a best gap.** On a differentiable branch `ℓ*(d)` of zeros of `J` with
`∂_ℓ J < 0`, inside a box where the continuation functions lie in the generator domains and the
twice-inserted products are continuous, `dℓ*/dd = -∂_d J / ∂_ℓ J`, with `∂_ℓ J` the mixed gap
response and `∂_d J` the complete mixed response; the best gap grows, holds or shrinks exactly as
`∂_d J` is positive, zero or negative. -/
theorem gap_motion (hμ : OnP P μ₀) (hH : BoundedRead H) {t : ℕ → ℝ} {V : Finset ℕ} {δ : ℕ}
    (hδV : ∀ k ∈ V, k < δ) (hWM : ∀ i ∈ insert δ V, i < M) {ℓb : ℝ → ℝ} {d₀ r ρ : ℝ}
    (hρ : 0 < ρ)
    (hpos : ∀ y, InBox (gapPoint t V δ (ℓb d₀) d₀) (gapPoint t V δ (ℓb d₀) d₀) (insert δ V) ρ y →
      ∀ i ∈ insert δ V, 0 < y i)
    (hdom : DomBox S M H (gapPoint t V δ (ℓb d₀) d₀) (gapPoint t V δ (ℓb d₀) d₀)
      (insert δ V) ρ)
    (hcont : ContBox S μ₀ M H (gapPoint t V δ (ℓb d₀) d₀) (gapPoint t V δ (ℓb d₀) d₀)
      (insert δ V) ρ)
    (hb : HasDerivAt ℓb r d₀) (hz : ∀ᶠ d in 𝓝 d₀, gapJ S μ₀ M H t V δ (ℓb d) d = 0)
    (hneg : gapJℓ S μ₀ M H t V δ (ℓb d₀) d₀ < 0) :
    r = -gapJd S μ₀ M H t V δ (ℓb d₀) d₀ / gapJℓ S μ₀ M H t V δ (ℓb d₀) d₀ ∧
      (0 < r ↔ 0 < gapJd S μ₀ M H t V δ (ℓb d₀) d₀) ∧
      (r = 0 ↔ gapJd S μ₀ M H t V δ (ℓb d₀) d₀ = 0) ∧
      (r < 0 ↔ gapJd S μ₀ M H t V δ (ℓb d₀) d₀ < 0) := by
  have hδ : δ ∉ V := fun h ↦ lt_irrefl δ (hδV δ h)
  set c := gapPoint t V δ (ℓb d₀) d₀ with hcdef
  set W := insert δ V with hW
  -- near the branch point every point carries a half box inside the box
  have hnear : ∀ v : ℝ × ℝ, |v.1 - ℓb d₀| ≤ ρ / 2 → |v.2 - d₀| ≤ ρ / 2 →
      (∀ y, InBox (gapPoint t V δ v.1 v.2) (gapPoint t V δ v.1 v.2) W (ρ / 2) y →
        InBox c c W ρ y) := fun v h1 h2 y hy ↦
    InBox.sub (gapPoint_near hδ h1 h2).1 (gapPoint_near hδ h1 h2).2 hy
  have hsmall : ∀ᶠ v in 𝓝 (ℓb d₀, d₀), |v.1 - ℓb d₀| ≤ ρ / 2 ∧ |v.2 - d₀| ≤ ρ / 2 := by
    filter_upwards [Metric.ball_mem_nhds (ℓb d₀, d₀) (half_pos hρ)] with v hv
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hv
    exact ⟨hv.1.le, hv.2.le⟩
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hsubdom : ∀ v : ℝ × ℝ, |v.1 - ℓb d₀| ≤ ρ / 2 → |v.2 - d₀| ≤ ρ / 2 →
      DomBox S M H (gapPoint t V δ v.1 v.2) (gapPoint t V δ v.1 v.2) W (ρ / 2) :=
    fun v h1 h2 y hy ↦ hdom y (hnear v h1 h2 y hy)
  have hsubcont : ∀ v : ℝ × ℝ, |v.1 - ℓb d₀| ≤ ρ / 2 → |v.2 - d₀| ≤ ρ / 2 →
      ContBox S μ₀ M H (gapPoint t V δ v.1 v.2) (gapPoint t V δ v.1 v.2) W (ρ / 2) := by
    intro v h1 h2 j hj k hk hjk y hy ε hε
    obtain ⟨η, hη, h⟩ := hcont j hj k hk hjk y (hnear v h1 h2 y hy) ε hε
    exact ⟨η, hη, fun y' hy' hc ↦ h y' (hnear v h1 h2 y' hy') hc⟩
  have hsubpos : ∀ v : ℝ × ℝ, |v.1 - ℓb d₀| ≤ ρ / 2 → |v.2 - d₀| ≤ ρ / 2 →
      ∀ y, InBox (gapPoint t V δ v.1 v.2) (gapPoint t V δ v.1 v.2) W (ρ / 2) y →
        ∀ i ∈ W, 0 < y i := fun v h1 h2 y hy ↦ hpos y (hnear v h1 h2 y hy)
  -- continuity of the two responses at the branch point
  have hc0 : InBox c c W ρ c := ⟨fun i _ ↦ by rw [sub_self, abs_zero]; exact hρ, fun _ _ ↦ rfl⟩
  have hpair : ∀ j ∈ W, ∀ k ∈ W, ∀ ε > 0, ∀ᶠ v in 𝓝 (ℓb d₀, d₀),
      |ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H) (gapPoint t V δ v.1 v.2) j k -
        ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H) c j k| ≤ ε := by
    intro j hj k hk ε hε
    have hcl : ∃ η > 0, ∀ y', InBox c c W ρ y' → (∀ i ∈ W, |y' i - c i| < η) →
        |ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H) y' j k -
          ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H) c j k| ≤ ε := by
      unfold ins2s
      split_ifs with hjk
      · exact hcont j hj k hk hjk c hc0 ε hε
      · exact hcont k hk j hj (not_le.mp hjk).le c hc0 ε hε
    obtain ⟨η, hη, h⟩ := hcl
    filter_upwards [Metric.ball_mem_nhds (ℓb d₀, d₀) (lt_min hη hρ2)] with v hv
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hv
    have h1 := hv.1.trans_le (min_le_right _ _)
    have h2 := hv.2.trans_le (min_le_right _ _)
    have hg := gapPoint_near (t := t) hδ h1.le h2.le
    refine h _ (hnear v h1.le h2.le _ ⟨fun i _ ↦ by rw [sub_self, abs_zero]; exact hρ2,
      fun _ _ ↦ rfl⟩) fun i hi ↦ ?_
    rcases Finset.mem_insert.mp hi with hiδ | hiV
    · subst hiδ; rw [gapPoint_delay, hcdef, gapPoint_delay]
      exact hv.2.trans_le (min_le_left _ _)
    · rw [gapPoint_gap hδ hiV, hcdef, gapPoint_gap hδ hiV]
      exact hv.1.trans_le (min_le_left _ _)
  have hcontAt : ∀ f : ℕ → ℕ → ℝ × ℝ → ℝ, (∀ j ∈ W, ∀ k ∈ W, ∀ ε > 0,
      ∀ᶠ v in 𝓝 (ℓb d₀, d₀), |f j k v - f j k (ℓb d₀, d₀)| ≤ ε) → ∀ U : Finset ℕ, U ⊆ W →
      ∀ U' : Finset ℕ, U' ⊆ W →
      ContinuousAt (fun v ↦ ∑ k ∈ U, ∑ j ∈ U', f j k v) (ℓb d₀, d₀) := by
    intro f hf U hU U' hU'
    refine tendsto_finsetSum _ fun k hk ↦ tendsto_finsetSum _ fun j hj ↦ ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hf j (hU' hj) k (hU hk) (ε / 2) (half_pos hε)] with v hv
    rw [Real.dist_eq]
    exact hv.trans_lt (half_lt_self hε)
  have hc₁ : ContinuousAt (fun v : ℝ × ℝ ↦ gapJℓ S μ₀ M H t V δ v.1 v.2) (ℓb d₀, d₀) := by
    have h := hcontAt (fun j k v ↦ ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H)
      (gapPoint t V δ v.1 v.2) j k) (fun j hj k hk ε hε ↦ hpair j hj k hk ε hε) V
      (Finset.subset_insert δ V) V (Finset.subset_insert δ V)
    exact h
  have hc₂ : ContinuousAt (fun v : ℝ × ℝ ↦ gapJd S μ₀ M H t V δ v.1 v.2) (ℓb d₀, d₀) := by
    have h := hcontAt (fun j k v ↦ ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H)
      (gapPoint t V δ v.1 v.2) k δ) (fun j hj k hk ε hε ↦ hpair k hk δ
        (Finset.mem_insert_self δ V) ε hε) V (Finset.subset_insert δ V) {δ}
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self δ V))
    have heq : (fun v : ℝ × ℝ ↦ ∑ k ∈ V, ∑ j ∈ ({δ} : Finset ℕ),
        ins2s (S := S) (μ₀ := μ₀) (M := M) (H := H) (gapPoint t V δ v.1 v.2) k δ) =
        fun v ↦ gapJd S μ₀ M H t V δ v.1 v.2 := by
      funext v
      simp only [Finset.sum_singleton, gapJd, ins2s]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (hδV k hk).le]
    rwa [heq] at h
  have h₁ : ∀ᶠ v in 𝓝 (ℓb d₀, d₀),
      HasDerivAt (fun x ↦ gapJ S μ₀ M H t V δ x v.2) (gapJℓ S μ₀ M H t V δ v.1 v.2) v.1 := by
    filter_upwards [hsmall] with v ⟨h1, h2⟩
    exact gap_dJ_dℓ hμ hH hδ hWM hρ2 (hsubpos v h1 h2) (hsubdom v h1 h2) (hsubcont v h1 h2)
  have h₂ : ∀ᶠ v in 𝓝 (ℓb d₀, d₀),
      HasDerivAt (fun y ↦ gapJ S μ₀ M H t V δ v.1 y) (gapJd S μ₀ M H t V δ v.1 v.2) v.2 := by
    filter_upwards [hsmall] with v ⟨h1, h2⟩
    exact gap_dJ_dd hμ hH hδV hWM (hsubpos v h1 h2) (hsubdom v h1 h2) (hsubcont v h1 h2) hρ2
  obtain ⟨hr, hsign⟩ := branch_rate (G := fun ℓ d ↦ gapJ S μ₀ M H t V δ ℓ d)
    (G₁ := fun ℓ d ↦ gapJℓ S μ₀ M H t V δ ℓ d) (G₂ := fun ℓ d ↦ gapJd S μ₀ M H t V δ ℓ d)
    h₁ h₂ hc₁ hc₂ hb hz hneg.ne
  exact ⟨hr, hsign hneg⟩

end
end MindFormal.A784CutWellPosed.Spacing
