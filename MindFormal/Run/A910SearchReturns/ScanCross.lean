import MindFormal.Run.A910SearchReturns.ScanQuiet
set_option linter.style.header false
set_option linter.style.longLine false

/-! The cross-block bootstrap of the scan family, up to T₁. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

/-- Every cross-block link within c on [0,t]. -/
def InterSmall (G : PhysicalGlobalData 4 1 Unit Unit) (t c : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) t, ∀ i j, blk2 j ≠ blk2 i → |mindRelation (G.state s) i j| ≤ c

variable {G : PhysicalGlobalData 4 1 Unit Unit} {n K : ℕ} {b T₁ : ℝ}
variable (S : ScanSetup G n K) (hn : ScanNoise G b) (hb : b ≤ 1 / 10 ^ 8)
  (hT : T₁ ∈ Icc (440 : ℝ) 780)
  (hd : ∀ s ∈ Icc (440 : ℝ) T₁, G.input s = dOnly)
include S hn hb hT hd

/-- One pass over a quiet window [s₀,t']: activity bound X for the block on (s₀,t') and the
block's convolutions at most m₀ at s₀ give convolutions at most max(m₀, 4(4/10⁷ + X/1000)). -/
theorem ScanSetup.quiet_pass {t s₀ t' m₀ X : ℝ} (hI : InterSmall G t (4 / 10 ^ 7)) (hs₀ : 0 ≤ s₀)
    (ht' : t' ≤ t) (htT : t ≤ T₁) (blk : Bool)
    (hwin : ∀ w ∈ Ioo s₀ t', ∀ i, blk2 i = blk → quietAt w i)
    (hX : ∀ w ∈ Ioo s₀ t', ∀ i, blk2 i = blk → mindActivity (G.state w) i ≤ X)
    (hm : ∀ i, blk2 i = blk → scanM G i s₀ ≤ m₀) :
    ∀ s ∈ Icc s₀ t', ∀ i, blk2 i = blk → scanM G i s ≤ max m₀ (4 * (4 / 10 ^ 7 + 1 / 1000 * X)) := by
  intro s hs i hi
  have := expConv_restart_max (x₀ := 0) (a := s₀) (t := s) (U := 4 * (4 / 10 ^ 7 + 1 / 1000 * X))
    hs₀ hs.1 (G.target_integrable i (by linarith [hs.1])) (fun w _ ↦ scan_tgt_nonneg i w)
    (fun w hw ↦ by
      have hw' : w ∈ Ioo s₀ t' := ⟨hw.1, lt_of_lt_of_le hw.2 hs.2⟩
      exact (S.quiet_target hn hb hT hd (s := w) ⟨by linarith [hw.1], by linarith [hw.2, hs.2]⟩
        (hwin w hw' i hi)
        (fun j hj ↦ hI w ⟨by linarith [hw.1], by linarith [hw.2, hs.2]⟩ i j hj)
        (fun j hj ↦ hX w hw' j (hj.trans hi))).1)
  exact this.trans (max_le_max (hm i hi) le_rfl)

/-- The zero pass: once the block's activity is at most X with 4(4/10⁷ + X/1000) < g, the
convolutions only decay. -/
theorem ScanSetup.quiet_zero {t s₀ t' X : ℝ} (hI : InterSmall G t (4 / 10 ^ 7)) (hs₀ : 0 ≤ s₀)
    (ht' : t' ≤ t) (htT : t ≤ T₁) (blk : Bool)
    (hwin : ∀ w ∈ Ioo s₀ t', ∀ i, blk2 i = blk → quietAt w i)
    (hX : ∀ w ∈ Ioo s₀ t', ∀ i, blk2 i = blk → mindActivity (G.state w) i ≤ X)
    (hsmall : 4 * (4 / 10 ^ 7 + 1 / 1000 * X) < 1 / 500000) :
    ∀ s ∈ Icc s₀ t', ∀ i, blk2 i = blk → scanM G i s ≤ scanM G i s₀ := by
  intro s hs i hi
  have h := (expConv_restart (x₀ := 0) (a := s₀) (t := s) (L := 0) (U := 0) hs₀ hs.1
    (G.target_integrable i (by linarith [hs.1]))
    (fun w hw ↦ by
      have hw' : w ∈ Ioo s₀ t' := ⟨hw.1, lt_of_lt_of_le hw.2 hs.2⟩
      have hz := (S.quiet_target hn hb hT hd (s := w) ⟨by linarith [hw.1], by linarith [hw.2, hs.2]⟩
        (hwin w hw' i hi)
        (fun j hj ↦ hI w ⟨by linarith [hw.1], by linarith [hw.2, hs.2]⟩ i j hj)
        (fun j hj ↦ hX w hw' j (hj.trans hi))).2 hsmall
      exact ⟨hz.ge, hz.le⟩)).2
  have hm := scan_M_nonneg (G := G) i hs₀
  have he : Real.exp (-(s - s₀)) ≤ 1 := exp_nonpos_le_one (by linarith [hs.1])
  have hp := Real.exp_pos (-(s - s₀))
  simp only [zero_mul, add_zero] at h
  have h' : scanM G i s ≤ Real.exp (-(s - s₀)) * scanM G i s₀ := h
  nlinarith

omit hb hT hd in
/-- Activity from the convolution, on [0,780]. -/
theorem ScanSetup.x_of_M {s m : ℝ} (hs : s ∈ Icc (0 : ℝ) 780) (i : Fin 4) (hm : scanM G i s ≤ m) :
    mindActivity (G.state s) i ≤ m + 2 * b := by
  have := abs_le.mp (S.near hn i hs)
  linarith

/-- A quiet window with entering convolutions at most m₀ ≤ 10⁻¹²: three passes clear it,
and the block's activity stays within m₀ + 2b. -/
theorem ScanSetup.quiet_window {t s₀ t' m₀ : ℝ} (hI : InterSmall G t (4 / 10 ^ 7)) (hs₀ : 0 ≤ s₀)
    (ht' : t' ≤ t) (htT : t ≤ T₁) (blk : Bool) (hm₀ : m₀ ≤ 1 / 10 ^ 12)
    (hwin : ∀ w ∈ Ioo s₀ t', ∀ i, blk2 i = blk → quietAt w i)
    (hm : ∀ i, blk2 i = blk → scanM G i s₀ ≤ m₀) :
    ∀ s ∈ Icc s₀ t', ∀ i, blk2 i = blk → mindActivity (G.state s) i ≤ m₀ + 2 * b := by
  have hb0 := scan_b_nonneg hn
  have hT780 : t' ≤ 780 := by linarith [hT.2]
  have hxs (s : ℝ) (hs : s ∈ Icc s₀ t') : s ∈ Icc (0 : ℝ) 780 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- pass 1: X = 1
  have p1 := S.quiet_pass hn hb hT hd hI hs₀ ht' htT blk hwin (X := 1)
    (fun w hw i _ ↦ ((S.box_at hn hb ⟨by linarith [hw.1], by linarith [hw.2]⟩).2.1 i).2.le) hm
  have x1 : ∀ w ∈ Ioo s₀ t', ∀ i, blk2 i = blk → mindActivity (G.state w) i ≤ 42 / 10000 := by
    intro w hw i hi
    have := S.x_of_M hn (hxs w ⟨hw.1.le, hw.2.le⟩) i (p1 w ⟨hw.1.le, hw.2.le⟩ i hi)
    have : max m₀ (4 * (4 / 10 ^ 7 + 1 / 1000 * 1)) ≤ 41 / 10000 := max_le (by linarith) (by norm_num)
    linarith
  have p2 := S.quiet_pass hn hb hT hd hI hs₀ ht' htT blk hwin x1 hm
  have x2 : ∀ w ∈ Ioo s₀ t', ∀ i, blk2 i = blk → mindActivity (G.state w) i ≤ 186 / 10000000 := by
    intro w hw i hi
    have := S.x_of_M hn (hxs w ⟨hw.1.le, hw.2.le⟩) i (p2 w ⟨hw.1.le, hw.2.le⟩ i hi)
    have : max m₀ (4 * (4 / 10 ^ 7 + 1 / 1000 * (42 / 10000))) ≤ 184 / 10000000 :=
      max_le (by linarith) (by norm_num)
    linarith
  have pz := S.quiet_zero hn hb hT hd hI hs₀ ht' htT blk hwin x2 (by norm_num)
  intro s hs i hi
  exact S.x_of_M hn (hxs s hs) i ((pz s hs i hi).trans (hm i hi))

end
end MindFormal.A910SearchReturns
