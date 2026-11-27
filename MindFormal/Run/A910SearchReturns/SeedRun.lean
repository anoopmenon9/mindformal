import MindFormal.Run.A910SearchReturns.SeedBox
set_option linter.style.header false
set_option linter.style.longLine false

/-! The seed run's box and phases, with every innovation within b ≤ 2·10⁻⁷
of its drive. One bootstrap closes links within 1/200 and activity at most
9/10 on [0,224]. During the seed the thought's own target stays at most 1/100
while its activity is at least 71/100 (a raw crossing carried by its noise),
and every link into the thought is written to at least 53/100000 by 200 and
keeps it through 224. The blank clears both activities below the awareness
bar by 218, and the cue alone then brings the thought above it by 224. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

variable {G : PhysicalGlobalData 2 1 Unit Unit} {H b : ℝ}
variable (S : SeedSetup G) (hn : SeedNoise G H b) (hb : b ≤ 2 / 10 ^ 7) (hH : H ∈ Icc (200 : ℝ) 224)
include S hn hb hH

/-- The seed run's box on [0,H]: links within 1/200 and activity at most 9/10. -/
theorem SeedSetup.box :
    ∀ t ∈ Icc (0 : ℝ) H, (∀ i j, |mindRelation (G.state t) i j| < 1 / 200) ∧
      ∀ i, mindActivity (G.state t) i < 9 / 10 := by
  have hb0 := seed_b_nonneg hn (by linarith [hH.1])
  let f : ℝ → ℝ := fun t ↦ max (max (max (200 * |mindRelation (G.state t) 0 0|)
    (200 * |mindRelation (G.state t) 0 1|)) (max (200 * |mindRelation (G.state t) 1 0|)
      (200 * |mindRelation (G.state t) 1 1|)))
    (max (10 / 9 * mindActivity (G.state t) 0) (10 / 9 * mindActivity (G.state t) 1))
  have hf : Continuous f := by
    have hc (c : CoordinateIndex (Fin 2) 1 Unit Unit) : Continuous (fun t ↦ G.state t c) :=
      (continuous_apply _).comp G.state.continuous
    dsimp only [f, mindRelation, mindActivity]
    fun_prop
  have hW_le (t : ℝ) (i j : Fin 2) : 200 * |mindRelation (G.state t) i j| ≤ f t := by
    fin_cases i <;> fin_cases j
    · exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
    · exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
    · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
    · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hx_le (t : ℝ) (i : Fin 2) : 10 / 9 * mindActivity (G.state t) i ≤ f t := by
    fin_cases i
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  have hz (c : CoordinateIndex (Fin 2) 1 Unit Unit) : G.state 0 c = 0 := by rw [S.start]; rfl
  have h0 : f 0 < 1 := by
    dsimp only [f, mindRelation, mindActivity]
    rw [hz, hz, hz, hz, hz, hz]
    norm_num
  have key : ∀ t ∈ Icc (0 : ℝ) H, (∀ s ∈ Icc (0 : ℝ) t, f s ≤ 1) →
      (∀ i j, |mindRelation (G.state t) i j| < 1 / 200) ∧
        ∀ i, mindActivity (G.state t) i < 9 / 10 := by
    intro t ht hprev
    have hW (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) (i j : Fin 2) :
        |mindRelation (G.state s) i j| ≤ 1 / 200 := by
      have := (hW_le s i j).trans (hprev s hs); linarith
    have hx (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) (i : Fin 2) : mindActivity (G.state s) i ≤ 9 / 10 := by
      have := (hx_le s i).trans (hprev s hs); linarith
    have hq := S.pulse_zero t.toNNReal (fun s hs i ↦ hx s
      ⟨hs.1, by simpa [Real.coe_toNNReal t ht.1] using hs.2⟩ i)
    have hq' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : G.pulse s = 0 :=
      hq s ⟨hs.1, by simpa [Real.coe_toNNReal t ht.1] using hs.2⟩
    have hsmall (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) := S.target_small hs.1 (hq' s hs) (hW s hs) (hx s hs)
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [S.link i j ht.1]
      have hdrift : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖assembledDrift G.data (G.input s) (G.pulse s)
          (G.state s) (.inl (i, j))‖ ≤ 1 / 50000 * (1.0075 : ℝ) := by
        intro s hs
        rw [uIoc_of_le ht.1] at hs
        have hs' : s ∈ Icc (0 : ℝ) t := ⟨hs.1.le, hs.2⟩
        have hx0 (c : Fin 2) : 0 ≤ mindActivity (G.state s) c := (G.realPath s).property.1 c
        have hr : 0 ≤ mindTrace (G.state s) j () ∧ mindTrace (G.state s) j () ≤ 1 := by
          rw [S.trace j hs'.1]
          have hc : Continuous (fun u ↦ mindActivity (G.state u) j) :=
            (continuous_apply _).comp G.state.continuous
          have h := expConv_bounds (ν := 1) (x₀ := 0) (M := 1) one_pos hs'.1 le_rfl
            (hc.intervalIntegrable _ _) (fun w _ ↦ (G.realPath w).property.1 j)
            (fun w hw ↦ (hx w ⟨hw.1, hw.2.trans hs'.2⟩ j).trans (by norm_num))
          exact ⟨h.1, h.2.trans (max_le (by norm_num) le_rfl)⟩
        rw [S.data, S.input s hs'.1, hq' s hs', cue_link_drift]
        have hp := abs_le.mp (pred_abs_le (hW s hs' i) hx0)
        have hu := seedSched_bounds s i
        have hxi := hx s hs' i
        have hWij := abs_le.mp (hW s hs' i j)
        have hxs := hx s hs' 0
        have hxs1 := hx s hs' 1
        have e1 : |seedSched s i + (0 : Fin 2 → ℝ) i - cuePred (G.state s) i| ≤ 101 / 100 := by
          simp only [Pi.zero_apply, add_zero]
          rw [abs_le]; constructor <;> nlinarith [hx0 0, hx0 1]
        have e2 : |mindTrace (G.state s) j () - mindRelation (G.state s) i j| ≤ 201 / 200 := by
          rw [abs_le]; constructor <;> linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 50000)]
        have t1 : |1 / 2 * mindTrace (G.state s) j () * (seedSched s i + (0 : Fin 2 → ℝ) i -
            cuePred (G.state s) i)| ≤ 1 / 2 * (101 / 100) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hr.1]
          have := mul_le_mul hr.2 e1 (abs_nonneg _) (by norm_num)
          nlinarith
        have t2 : |1 / 2 * mindActivity (G.state s) i * (mindTrace (G.state s) j () -
            mindRelation (G.state s) i j)| ≤ 1 / 2 * (201 / 200) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (hx0 i)]
          have := mul_le_mul (hxi.trans (by norm_num : (9 : ℝ) / 10 ≤ 1)) e2 (abs_nonneg _)
            (by norm_num)
          nlinarith
        have := abs_add_le (1 / 2 * mindTrace (G.state s) j () * (seedSched s i +
          (0 : Fin 2 → ℝ) i - cuePred (G.state s) i)) (1 / 2 * mindActivity (G.state s) i *
            (mindTrace (G.state s) j () - mindRelation (G.state s) i j))
        have : (1 : ℝ) / 2 * (101 / 100) + 1 / 2 * (201 / 200) = 1.0075 := by norm_num
        nlinarith
      have hI := intervalIntegral.norm_integral_le_of_norm_le_const hdrift
      rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at hI
      have hξ := hn t ht (.inl (i, j))
      simp only [seedK, reduceCtorEq, ite_false, sub_zero] at hξ
      have hξ' := abs_le.mp hξ
      have hI' := abs_le.mp hI
      rw [abs_lt]
      constructor <;> nlinarith [ht.2, hH.2]
    · have hnear := abs_le.mp (S.near hn i ht)
      have hU : ∀ w ∈ Icc (0 : ℝ) t, G.target i w + seedAdd i w ≤ 19 / 25 := by
        intro w hw
        have := hsmall w hw
        have ha := seedAdd_le i w
        fin_cases i
        · have h0 : seedAdd 0 w = 0 := by simp [seedAdd]
          simp only [Fin.zero_eta, Fin.isValue] at *
          rw [h0]; linarith [this.1]
        · simp only [Fin.mk_one, Fin.isValue] at *
          linarith [this.2]
      have hm := expConv_bounds (ν := 1) (x₀ := 0) (M := 19 / 25) one_pos ht.1 le_rfl
        ((G.target_integrable i ht.1).add (seedAdd_integrable i 0 t))
        (fun w _ ↦ add_nonneg (G.target_bounds i w).1 (seedAdd_nonneg i w)) hU
      have : max (0 : ℝ) (19 / 25) = 19 / 25 := by norm_num
      rw [this] at hm
      have hm2 : seedM G i t ≤ 19 / 25 := hm.2
      linarith [hnear.2]
  have hboot := strict_bootstrap f hf.continuousOn h0 (fun t ht hprev ↦ by
    have hk := key t ht hprev
    dsimp only [f]
    refine max_lt (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)) (max_lt ?_ ?_)
    · linarith [hk.1 0 0]
    · linarith [hk.1 0 1]
    · linarith [hk.1 1 0]
    · linarith [hk.1 1 1]
    · linarith [hk.2 0]
    · linarith [hk.2 1])
  intro t ht
  exact key t ht (fun s hs ↦ (hboot s ⟨hs.1, hs.2.trans ht.2⟩).le)

end
end MindFormal.A910SearchReturns
