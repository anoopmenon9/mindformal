import MindFormal.Equations.Basic
set_option linter.style.header false

/-! Equation-dependent confidence bounds belong with their Ch05 consumers. -/
namespace MindFormal.OwnNoiseToolkit
noncomputable section
open scoped BigOperators
open Set
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- F1.9: use the opposite bounds for every other member of the pool. -/
def mixedTarget (σ g : ℝ) (own other : C → ℝ) (i : C) : ℝ :=
  max (own i / (σ + own i + ∑ j ∈ Finset.univ.erase i, other j) - g) 0

/-- Complete-pool interval arithmetic, with no missing or unsigned links
hidden in the input vector. The caller bounds the full transformed inputs. -/
theorem full_pool_bounds {σ g : ℝ} (hσ : 0 < σ) (lo input hi : C → ℝ)
    (hlo : ∀ i, 0 ≤ lo i) (hb : ∀ i, lo i ≤ input i ∧ input i ≤ hi i) (i : C) :
    mixedTarget σ g lo hi i ≤ normalizedTarget σ g input i ∧
      normalizedTarget σ g input i ≤ mixedTarget σ g hi lo i := by
  classical
  let sl := ∑ j ∈ Finset.univ.erase i, lo j
  let sx := ∑ j ∈ Finset.univ.erase i, input j
  let sh := ∑ j ∈ Finset.univ.erase i, hi j
  have hsl : 0 ≤ sl := Finset.sum_nonneg fun j _ ↦ hlo j
  have hlx : sl ≤ sx := Finset.sum_le_sum fun j _ ↦ (hb j).1
  have hxh : sx ≤ sh := Finset.sum_le_sum fun j _ ↦ (hb j).2
  have hx : 0 ≤ input i := (hlo i).trans (hb i).1
  have hh : 0 ≤ hi i := hx.trans (hb i).2
  have hp : 0 < σ + input i + sx := by linarith
  have hpl : 0 < σ + lo i + sh := by linarith [hlo i]
  have hph : 0 < σ + hi i + sl := by linarith
  have hsum : pool σ input = σ + input i + sx := by
    dsimp only [pool, sx]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring
  have lower : lo i / (σ + lo i + sh) ≤ input i / (σ + input i + sx) := by
    apply (div_le_div_iff₀ hpl hp).mpr
    nlinarith [mul_nonneg (hlo i) (sub_nonneg.mpr hxh),
      mul_nonneg (sub_nonneg.mpr (hb i).1) (add_nonneg hσ.le (hsl.trans hlx))]
  have upper : input i / (σ + input i + sx) ≤ hi i / (σ + hi i + sl) := by
    apply (div_le_div_iff₀ hp hph).mpr
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hlx),
      mul_nonneg (sub_nonneg.mpr (hb i).2) (add_nonneg hσ.le hsl)]
  simp only [mixedTarget, normalizedTarget, hsum]
  exact ⟨max_le_max (sub_le_sub_right lower _) le_rfl,
    max_le_max (sub_le_sub_right upper _) le_rfl⟩

/-- F1.9's whole-account read; the strongest alternative may change. -/
def accountLead (alternatives : Finset C) (hne : alternatives.Nonempty)
    (x : C → ℝ) (account : C) : ℝ :=
  x account - alternatives.sup' hne x

omit [Fintype C] [DecidableEq C] in
theorem accountLead_bounds (alternatives : Finset C) (hne : alternatives.Nonempty)
    (lo x hi : C → ℝ) (h : ∀ i, lo i ≤ x i ∧ x i ≤ hi i) (account : C) :
    lo account - alternatives.sup' hne hi ≤ accountLead alternatives hne x account ∧
      accountLead alternatives hne x account ≤ hi account - alternatives.sup' hne lo := by
  have hl : alternatives.sup' hne lo ≤ alternatives.sup' hne x := by
    apply Finset.sup'_le
    intro i hi
    exact (h i).1.trans (Finset.le_sup' _ hi)
  have hu : alternatives.sup' hne x ≤ alternatives.sup' hne hi := by
    apply Finset.sup'_le
    intro i hi
    exact (h i).2.trans (Finset.le_sup' _ hi)
  unfold accountLead
  constructor <;> linarith [(h account).1, (h account).2]

/-- The direct I step applies only after an actual transformed-input
increase in a responsive range, with every other transformed input fixed. -/
theorem responsive_share {P J d g : ℝ} (hP : 0 < P) (hPJ : J < P)
    (hd : 0 < d) (hbranch : 0 < J / P - g) :
    max ((J + d) / (P + d) - g) 0 - max (J / P - g) 0 = d * (P - J) / (P * (P + d)) ∧
      0 < max ((J + d) / (P + d) - g) 0 - max (J / P - g) 0 := by
  have hPd : 0 < P + d := add_pos hP hd
  have he : (J + d) / (P + d) - J / P = d * (P - J) / (P * (P + d)) := by
    field_simp
    ring
  have hp : 0 < d * (P - J) / (P * (P + d)) :=
    div_pos (mul_pos hd (sub_pos.mpr hPJ)) (mul_pos hP hPd)
  have hnew : 0 < (J + d) / (P + d) - g := by linarith
  rw [max_eq_left hnew.le,max_eq_left hbranch.le]
  constructor <;> linarith

/-- The source's radius 2 epsilon/s for a one-sided transversal hit.
Earlier times outside this local bracket still need the native before test. -/
theorem transversal_margins {center ε slope : ℝ} (hε : 0 < ε) (hs : 0 < slope)
    (f : ℝ → ℝ)
    (before : ∀ t, t < center - 2 * ε / slope → f t ≤ slope * (t - center))
    (after : slope * ((center + 2 * ε / slope) - center) ≤ f (center + 2 * ε / slope)) :
    (∀ t, t < center - 2 * ε / slope → f t < - ε) ∧
      ε ≤ f (center + 2 * ε / slope) := by
  have he : slope * (2 * ε / slope)=2 * ε := by field_simp
  constructor
  · intro t ht
    have hm := mul_lt_mul_of_pos_left ht hs
    have hb := before t ht
    nlinarith
  · nlinarith

end
end MindFormal.OwnNoiseToolkit
