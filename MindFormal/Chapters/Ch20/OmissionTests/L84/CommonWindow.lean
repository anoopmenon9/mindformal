import MindFormal.Chapters.Ch20.OmissionTests.L84.QuenchRows

set_option linter.style.header false

/-! The common quench is applied at time three on the original carried
run. This is a finite chapter-local estimate from the increment equation;
no restarted solution, changed noise, or chosen focus schedule is used. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem common_window_closed (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (B : Fin 6 → Fin 6 → ℝ) (hB : ∀ i j, |B i j| ≤ 10000)
    (hstart : ∀ i j, |mindRelation (G.state 3) i j - B i j| ≤ 1 / 100)
    {b : ℝ} (hb : b ≤ 1 / 10 ^ 60)
    (hphys : ∀ t ∈ Icc (3 : ℝ) (3 + instructionWindow),
      (∀ i, 0 ≤ G.x t i ∧ G.x t i ≤ 2) ∧
      (∀ i, 0 ≤ mindTrace (G.state t) i () ∧ mindTrace (G.state t) i () ≤ 2))
    (hinput : ∀ t ∈ Icc (3 : ℝ) (3 + instructionWindow),
      G.input t = instructionOnly (t - 3))
    (hnoise : ∀ t ∈ Icc (0 : ℝ) (3 + instructionWindow), ∀ j,
      |G.driver t.toNNReal j| ≤ b) :
    ∀ t ∈ Icc (3 : ℝ) (3 + instructionWindow), ∀ i j,
      |mindRelation (G.state t) i j - B i j| ≤ 1/50 := by
  classical
  let y : C(HorizonTime instructionWindow, (Fin 6 × Fin 6) → ℝ) :=
    ⟨fun s ij ↦ mindRelation (G.state (s+3)) ij.1 ij.2-B ij.1 ij.2,by
      have hc := G.state.continuous
      apply continuous_pi
      intro ij
      unfold mindRelation
      fun_prop⟩
  have hzero : ‖y ⟨0,le_rfl,instruction_window_positive.le⟩‖ < 1 := by
    apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
    intro ij
    change |mindRelation (G.state (0+3)) ij.1 ij.2-B ij.1 ij.2| < 1
    rw [zero_add]
    exact (hstart ij.1 ij.2).trans_lt (by norm_num)
  have bound (r : HorizonTime instructionWindow) (hr : ∀ s, s ≤ r → ‖y s‖ ≤ 1)
      (i j : Fin 6) :
      |mindRelation (G.state (r+3)) i j - B i j| ≤
        (10^15 : ℝ)*instructionWindow+2*b+1 / 100 := by
    have hW (u : ℝ) (hu : u ∈ Icc (3 : ℝ) (r+3)) (k l : Fin 6) :
        |mindRelation (G.state u) k l| ≤ 10001 := by
      let s : HorizonTime instructionWindow :=
        ⟨u-3,by linarith [hu.1],by linarith [hu.2,r.property.2]⟩
      have hs : s ≤ r := by change u-3 ≤ (r : ℝ); linarith [hu.2]
      have hd := (norm_le_pi_norm (y s) (k,l)).trans (hr s hs)
      have hd' : |mindRelation (G.state u) k l-B k l| ≤ 1 := by
        simpa [y,s,Real.norm_eq_abs] using hd
      have ha := abs_add_le (mindRelation (G.state u) k l-B k l) (B k l)
      rw [sub_add_cancel] at ha
      linarith [hB k l]
    have hm := G.coord_bound_from (.inl (i,j)) rfl (by norm_num : (0 : ℝ) ≤ 3)
      (show (3 : ℝ) ≤ r+3 by linarith [r.property.1])
      (K := 10^15) (fun u hu ↦ by
        have huH : u ∈ Icc (3 : ℝ) (3 + instructionWindow) :=
          ⟨hu.1.le,by linarith [hu.2,r.property.2]⟩
        rw [hdata,hinput u huH]
        exact quench_writer_bound hν hlam noise _ (hW u ⟨hu.1.le,hu.2.le⟩)
          (hphys u huH).1 (hphys u huH).2 _ _
          (instruction_only_bounds (by linarith [hu.1] : 0 ≤ u-3)) (G.pulse_mem u) i j)
    have hnr := hnoise (r+3) ⟨by linarith [r.property.1],by linarith [r.property.2]⟩
      (.inl (i,j))
    have hn3 := hnoise 3 ⟨by norm_num,by linarith [instruction_window_positive]⟩
      (.inl (i,j))
    have hnd : |G.driver ((r : ℝ)+3).toNNReal (.inl (i,j))-
        G.driver (3 : ℝ).toNNReal (.inl (i,j))| ≤ 2*b := by
      linarith [abs_sub (G.driver ((r : ℝ)+3).toNNReal (.inl (i,j)))
        (G.driver (3 : ℝ).toNNReal (.inl (i,j)))]
    change |mindRelation (G.state (r+3)) i j-mindRelation (G.state 3) i j| ≤ _ at hm
    have ha := abs_add_le
      (mindRelation (G.state (r+3)) i j-mindRelation (G.state 3) i j)
      (mindRelation (G.state 3) i j - B i j)
    rw [sub_add_sub_cancel] at ha
    nlinarith [hstart i j,r.property.2]
  have hall (r : HorizonTime instructionWindow) : ‖y r‖ < 1 := by
    by_contra hn
    obtain ⟨r0,_,he,hbefore⟩ := continuousPath_first_exit instruction_window_positive.le
      y hzero ⟨r,not_lt.mp hn⟩
    have hs : ‖y r0‖ < 1 := by
      apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
      intro ij
      have hbnd := bound r0 hbefore ij.1 ij.2
      change |mindRelation (G.state (r0+3)) ij.1 ij.2-B ij.1 ij.2| < 1
      norm_num [instructionWindow,maskRate] at hbnd hb ⊢
      linarith
    linarith
  intro t ht i j
  let r : HorizonTime instructionWindow :=
    ⟨t-3,by linarith [ht.1],by linarith [ht.2]⟩
  have hd := bound r (fun s _ ↦ (hall s).le) i j
  have he : (r : ℝ)+3 = t := by dsimp [r]; ring
  rw [he] at hd
  norm_num [instructionWindow,maskRate] at hd hb ⊢
  linarith

/-- Both branches enter the remainder of the common rest with all
noninstruction activities small, despite the continued cue's large
entering activity. This conclusion follows from the original native pool. -/
theorem common_window_targets (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (B : Fin 6 → Fin 6 → ℝ) (hB : ∀ i j, |B i j| ≤ 10000)
    (hstart : ∀ i j, |mindRelation (G.state 3) i j - B i j| ≤ 1 / 100)
    {b : ℝ} (hb : b ≤ 1 / 10 ^ 60)
    (hphys : ∀ t ∈ Icc (3 : ℝ) (3 + instructionWindow),
      (∀ i, 0 ≤ G.x t i ∧ G.x t i ≤ 2) ∧
      (∀ i, 0 ≤ mindTrace (G.state t) i () ∧ mindTrace (G.state t) i () ≤ 2))
    (hinput : ∀ t ∈ Icc (3 : ℝ) (3 + instructionWindow),
      G.input t = instructionOnly (t - 3))
    (hnoise : ∀ t ∈ Icc (0 : ℝ) (3 + instructionWindow), ∀ j,
      |G.driver t.toNNReal j| ≤ b) :
    ∀ t ∈ Icc (3 : ℝ) (3 + instructionWindow), ∀ i : Fin 6,
      i ≠ 4 → G.target i t = 0 := by
  have hclose := common_window_closed hν hlam noise G hdata B hB hstart hb hphys hinput hnoise
  intro t ht i hi
  have hW (k l : Fin 6) : |mindRelation (G.state t) k l| ≤ 10001 := by
    have ha := abs_add_le (mindRelation (G.state t) k l-B k l) (B k l)
    rw [sub_add_cancel] at ha
    linarith [hclose t ht k l,hB k l]
  unfold PhysicalGlobalData.target
  rw [hdata,hinput t ht]
  exact quench_initial_target hν hlam noise _ hW (hphys t ht).1 (hphys t ht).2 _
    (G.pulse_mem t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ i hi

end
end MindFormal.OmissionTests.L84
