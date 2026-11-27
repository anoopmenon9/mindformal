import MindFormal.Example.A705SupportPrograms.SharedFormStrongEnd
import MindFormal.Run.A705SupportPrograms.RestartedConv
import MindFormal.Tools.A617PaperConsumers.FormationBarrier

set_option linter.style.header false
set_option linter.style.longLine false

/-! Tools for the quiet phases: two-cell noise windows, open-window coordinate faces, and the
decaying activity face `ψ(s) = ψ₀ e^{-1.3(s-a)} + 10⁻⁶` with its strict step and its dose. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- A coordinate face whose drift bound is needed on the open window only. -/
theorem open_upper_face (G : PhysicalGlobalData 6 2 Unit Unit)
    (c : CoordinateIndex (Fin 6) 2 Unit Unit) (hc : mindFloor c = false)
    {a t u b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hstart : G.state a c ≤ u)
    (hnoise : ∀ s ∈ Icc a t, |G.driver s.toNNReal c| ≤ b)
    (B : ℝ → ℝ) (hB : IntervalIntegrable B volume a t)
    (hB0 : ∀ s ∈ Icc a t, 0 ≤ B s)
    (hd : ∀ s ∈ Ioo a t, u < G.state s c →
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c ≤ B s) :
    G.state t c ≤ u + (∫ s in a..t, B s) + 2 * b := by
  have he := A617PaperConsumers.barrier_upper_open_le hat (fun s ↦ G.state s c - u)
    (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c)
    B (fun s ↦ G.driver s.toNNReal c) (by fun_prop)
    (physicalGlobal_drift_coordinate_integrable G c ha hat) hB hB0 hnoise
    (fun s hs _ ↦ by
      have hh := physicalGlobal_increment G c hc (ha.trans hs.1) hs.2
      linarith)
    (fun s hs hp ↦ hd s hs (by linarith)) (by linarith)
  linarith only [he]

theorem open_lower_face (G : PhysicalGlobalData 6 2 Unit Unit)
    (c : CoordinateIndex (Fin 6) 2 Unit Unit) (hc : mindFloor c = false)
    {a t u b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hstart : u ≤ G.state a c)
    (hnoise : ∀ s ∈ Icc a t, |G.driver s.toNNReal c| ≤ b)
    (B : ℝ → ℝ) (hB : IntervalIntegrable B volume a t)
    (hB0 : ∀ s ∈ Icc a t, 0 ≤ B s)
    (hd : ∀ s ∈ Ioo a t, G.state s c < u →
      -B s ≤ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c) :
    u - (∫ s in a..t, B s) - 2 * b ≤ G.state t c := by
  have he := A617PaperConsumers.barrier_upper_open_le hat (fun s ↦ u - G.state s c)
    (fun s ↦ -assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c)
    B (fun s ↦ -G.driver s.toNNReal c) (by fun_prop)
    (physicalGlobal_drift_coordinate_integrable G c ha hat).neg hB hB0
    (fun s hs ↦ by simpa only [abs_neg] using hnoise s hs)
    (fun s hs _ ↦ by
      have hh := physicalGlobal_increment G c hc (ha.trans hs.1) hs.2
      rw [intervalIntegral.integral_neg]
      linarith)
    (fun s hs hp ↦ by linarith only [hd s hs (by linarith)]) (by linarith)
  linarith only [he]

/-- The decaying activity face. -/
def psi (a ψ₀ s : ℝ) : ℝ := ψ₀ * Real.exp (-(13 / 10) * (s - a)) + 1 / 10 ^ 6

theorem psi_anti {a ψ₀ : ℝ} (hψ : 0 ≤ ψ₀) {s s' : ℝ} (h : s ≤ s') : psi a ψ₀ s' ≤ psi a ψ₀ s := by
  unfold psi
  have := Real.exp_le_exp.mpr (show -(13 / 10) * (s' - a) ≤ -(13 / 10) * (s - a) by linarith)
  nlinarith

theorem psi_continuous (a ψ₀ : ℝ) : Continuous (psi a ψ₀) := by unfold psi; fun_prop

/-- The face's integral. -/
theorem psi_integral {a ψ₀ t : ℝ} (hψ : 0 ≤ ψ₀) :
    ∫ s in a..t, psi a ψ₀ s ≤ ψ₀ * (10 / 13) + (t - a) / 10 ^ 6 := by
  have hd (s : ℝ) : HasDerivAt (fun s ↦ -(10 / 13) * ψ₀ * Real.exp (-(13 / 10) * (s - a)) + s / 10 ^ 6)
      (psi a ψ₀ s) s := by
    have h1 := ((((hasDerivAt_id s).sub_const a).const_mul (-(13 / 10))).exp).const_mul (-(10 / 13) * ψ₀)
    have h2 := (hasDerivAt_id s).div_const (10 ^ 6 : ℝ)
    convert h1.add h2 using 1
    · funext y; simp only [Pi.add_apply, id]
    · unfold psi; simp only [id]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((psi_continuous a ψ₀).intervalIntegrable a t)]
  have he := Real.exp_pos (-(13 / 10) * (t - a))
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  nlinarith [mul_nonneg hψ he.le]

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hcell : ∀ k < cellCount, ∀ r ∈ Icc ((k : ℝ) / 100) ((k + 1 : ℝ) / 100), ∀ i : Fin 6,
    |G.driver r.toNNReal (actRow i) - G.driver ((k : ℝ) / 100).toNNReal (actRow i)| ≤ 5 / 10 ^ 8)

include hcell in
/-- Two consecutive cells' increments. -/
theorem two_cell_noise (n : ℕ) (hn : n + 2 ≤ cellCount) {r : ℝ}
    (hr : r ∈ Icc ((n : ℝ) / 100) ((n + 2 : ℝ) / 100)) (i : Fin 6) :
    |G.driver r.toNNReal (.inr (.inl i)) - G.driver ((n : ℝ) / 100).toNNReal (.inr (.inl i))| ≤ 1 / 10 ^ 7 := by
  by_cases h1 : r ≤ (n + 1 : ℝ) / 100
  · exact (hcell n (by omega) r ⟨hr.1, h1⟩ i).trans (by norm_num)
  · have hA := hcell (n + 1) (by omega) r ⟨by push_cast; linarith, by push_cast; linarith [hr.2]⟩ i
    have hB := hcell n (by omega) ((n + 1 : ℕ) / 100 : ℝ) ⟨by push_cast; linarith, by push_cast; linarith⟩ i
    push_cast at hA hB
    calc _ ≤ |G.driver r.toNNReal (actRow i) - G.driver (((n : ℝ) + 1) / 100).toNNReal (actRow i)| +
          |G.driver (((n : ℝ) + 1) / 100).toNNReal (actRow i) - G.driver ((n : ℝ) / 100).toNNReal (actRow i)| :=
          abs_sub_le _ _ _
      _ ≤ _ := by linarith

include hcell in
/-- The window from the cell boundary one to two cells back. -/
theorem window_noise {t : ℝ} (ht : 2 / 100 ≤ t) (htH : t ≤ 140183 / 10) :
    t - 2 / 100 ≤ ((⌈100 * t⌉₊ - 2 : ℕ) : ℝ) / 100 ∧ ((⌈100 * t⌉₊ - 2 : ℕ) : ℝ) / 100 ≤ t - 1 / 100 ∧
      ∀ r ∈ Icc (((⌈100 * t⌉₊ - 2 : ℕ) : ℝ) / 100) t, ∀ i : Fin 6,
        |G.driver r.toNNReal (.inr (.inl i)) -
          G.driver ((((⌈100 * t⌉₊ - 2 : ℕ) : ℝ) / 100)).toNNReal (.inr (.inl i))| ≤ 1 / 10 ^ 7 := by
  have hm1 : 100 * t ≤ ⌈100 * t⌉₊ := Nat.le_ceil _
  have hm2 : (⌈100 * t⌉₊ : ℝ) < 100 * t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm0 : 2 ≤ ⌈100 * t⌉₊ := by
    have : (2 : ℝ) ≤ ⌈100 * t⌉₊ := by linarith
    exact_mod_cast this
  have hmc : ⌈100 * t⌉₊ ≤ cellCount := by
    apply Nat.ceil_le.mpr; unfold cellCount; push_cast; linarith
  have hcast : (((⌈100 * t⌉₊ - 2 : ℕ) : ℝ)) = (⌈100 * t⌉₊ : ℝ) - 2 := by
    rw [Nat.cast_sub hm0]; norm_num
  refine ⟨by rw [hcast]; linarith, by rw [hcast]; linarith, fun r hr i ↦ ?_⟩
  apply two_cell_noise G hcell (⌈100 * t⌉₊ - 2) (by omega) ⟨hr.1, ?_⟩ i
  rw [hcast]; linarith [hr.2]

include hcell in
/-- The decaying face's strict step for one `A`/`B` activity. On the prefix the activity stays
under `ψ`; the target is under `.95 ψ` and vanishes once `2ψ ≤ .077`. -/
theorem decay_step (n₀ : ℕ) (i : Fin 6) {ψ₀ t : ℝ} (hψ : 1 / 100 ≤ ψ₀)
    (ht : (n₀ : ℝ) / 100 ≤ t) (htH : t ≤ 140183 / 10) (hn₀ : n₀ + 2 ≤ cellCount)
    (hν : G.data.activity.ν = 100)
    (h0 : G.x ((n₀ : ℝ) / 100) i + 2 / 10 ^ 7 < (987 / 1000) * ψ₀)
    (hx : ∀ r ∈ Icc ((n₀ : ℝ) / 100) t, G.x r i ≤ psi ((n₀ : ℝ) / 100) ψ₀ r)
    (hT : ∀ r ∈ Ioo ((n₀ : ℝ) / 100) t, G.target i r ≤ (95 / 100) * psi ((n₀ : ℝ) / 100) ψ₀ r ∧
      (2 * psi ((n₀ : ℝ) / 100) ψ₀ r ≤ 77 / 1000 → G.target i r = 0)) :
    G.x t i < psi ((n₀ : ℝ) / 100) ψ₀ t := by
  set a : ℝ := (n₀ : ℝ) / 100 with ha_def
  have ha : 0 ≤ a := by positivity
  have hψ0 : 0 ≤ ψ₀ := by linarith
  have hlow (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 2 / 100) : 974 / 1000 ≤ Real.exp (-(13 / 10) * y) := by
    have := Real.add_one_le_exp (-(13 / 10) * y); linarith
  have he1 := exp_neg_one_le
  -- the actual activity is `G.x`
  have hxdef (s : ℝ) : mindActivity (G.state s) i = G.x s i := rfl
  by_cases hfirst : t ≤ a + 2 / 100
  · -- the first window, from `a`
    have hξ (r : ℝ) (hr : r ∈ Icc a t) := two_cell_noise G hcell n₀ hn₀
      (r := r) ⟨hr.1, by rw [ha_def] at hfirst; linarith [hr.2]⟩ i
    have hb := restarted_level G i (h := (95 / 100) * psi a ψ₀ a) ha ht hξ
      (fun r hr ↦ (hT r hr).1.trans (by nlinarith [psi_anti (a := a) hψ0 hr.1.le]))
    rw [hν, hxdef, hxdef] at hb
    have hu0 : 0 ≤ t - a := by linarith
    have hE := Real.exp_pos (-100 * (t - a))
    have hE1 : Real.exp (-100 * (t - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpt : 974 / 1000 * ψ₀ + 1 / 10 ^ 6 ≤ psi a ψ₀ t := by
      unfold psi; nlinarith [hlow (t - a) hu0 (by linarith)]
    have hpa : psi a ψ₀ a = ψ₀ + 1 / 10 ^ 6 := by unfold psi; simp
    rw [hpa] at hb
    have hx0 : 0 ≤ G.x a i := (G.realPath a).property.1 i
    by_cases hu1 : t - a ≤ 1 / 100
    · -- the convex combination stays below `.987 ψ₀`
      have hpt' : 987 / 1000 * ψ₀ + 1 / 10 ^ 6 ≤ psi a ψ₀ t := by
        unfold psi
        have := Real.add_one_le_exp (-(13 / 10) * (t - a))
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hE1 (show (0 : ℝ) ≤ ψ₀ by linarith)]
    · push Not at hu1
      have hEe : Real.exp (-100 * (t - a)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      by_cases hc : G.x a i ≤ (95 / 100) * (ψ₀ + 1 / 10 ^ 6)
      · nlinarith [mul_le_mul_of_nonneg_left hE.le (show (0 : ℝ) ≤ 95 / 100 * (ψ₀ + 1 / 10 ^ 6) - G.x a i by linarith)]
      · push Not at hc
        nlinarith [mul_le_mul hEe (show G.x a i - 95 / 100 * (ψ₀ + 1 / 10 ^ 6) ≤ (987 / 1000 - 95 / 100) * ψ₀ by linarith)
          (by linarith) (Real.exp_pos _).le]
  · push Not at hfirst
    obtain ⟨hc1, hc2, hξ⟩ := window_noise G hcell (t := t) (by linarith) htH
    set c : ℝ := ((⌈100 * t⌉₊ - 2 : ℕ) : ℝ) / 100 with hc_def
    have hac : a ≤ c := by linarith
    have hc0 : 0 ≤ c := ha.trans hac
    have hct : c ≤ t := by linarith
    have hxc := hx c ⟨hac, hct⟩
    have hx0 : 0 ≤ G.x c i := (G.realPath c).property.1 i
    have hpc : psi a ψ₀ c = ψ₀ * Real.exp (-(13 / 10) * (c - a)) + 1 / 10 ^ 6 := rfl
    have hpt : psi a ψ₀ t = ψ₀ * Real.exp (-(13 / 10) * (c - a)) * Real.exp (-(13 / 10) * (t - c)) + 1 / 10 ^ 6 := by
      unfold psi; rw [mul_assoc, ← Real.exp_add]; congr 3; ring
    have hA := Real.exp_pos (-(13 / 10) * (c - a))
    have hl := hlow (t - c) (by linarith) (by linarith)
    have hEe : Real.exp (-100 * (t - c)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hE := Real.exp_pos (-100 * (t - c))
    by_cases hz : 2 * psi a ψ₀ c ≤ 77 / 1000
    · -- targets vanish on the window
      have hb := restarted_level G i (h := 0) hc0 hct (fun r hr ↦ hξ r hr i)
        (fun r hr ↦ ((hT r ⟨hac.trans_lt hr.1, hr.2⟩).2
          ((mul_le_mul_of_nonneg_left (psi_anti hψ0 hr.1.le) (by norm_num)).trans hz)).le)
      rw [hν, hxdef, hxdef] at hb
      rw [hpt]
      nlinarith [mul_le_mul hEe hxc hx0 (Real.exp_pos _).le, mul_nonneg (mul_nonneg hψ0 hA.le) (Real.exp_pos (-(13 / 10) * (t - c))).le,
        mul_le_mul_of_nonneg_left hl (mul_nonneg hψ0 hA.le)]
    · push Not at hz
      have hb := restarted_level G i (h := (95 / 100) * psi a ψ₀ c) hc0 hct (fun r hr ↦ hξ r hr i)
        (fun r hr ↦ (hT r ⟨hac.trans_lt hr.1, hr.2⟩).1.trans (by nlinarith [psi_anti (a := a) hψ0 hr.1.le]))
      rw [hν, hxdef, hxdef] at hb
      rw [hpt]
      rw [hpc] at hz hxc hb
      have hAc : 3 / 100 ≤ ψ₀ * Real.exp (-(13 / 10) * (c - a)) := by linarith
      by_cases hcc : G.x c i ≤ (95 / 100) * (ψ₀ * Real.exp (-(13 / 10) * (c - a)) + 1 / 10 ^ 6)
      · nlinarith [mul_le_mul_of_nonneg_left hE.le (show (0 : ℝ) ≤ 95 / 100 * (ψ₀ * Real.exp (-(13 / 10) * (c - a)) + 1 / 10 ^ 6) - G.x c i by linarith),
          mul_le_mul_of_nonneg_left hl (mul_nonneg hψ0 hA.le)]
      · push Not at hcc
        have hE' : Real.exp (-100 * (t - c)) ≤ 3679 / 10000 := hEe.trans he1
        generalize ψ₀ * Real.exp (-(13 / 10) * (c - a)) = A at hAc hcc hxc hb ⊢
        have hp1 := mul_le_mul hE' (show G.x c i - 95 / 100 * (A + 1 / 10 ^ 6) ≤ (5 / 100) * (A + 1 / 10 ^ 6) by linarith)
          (by linarith) (by norm_num)
        have hp2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ A by linarith)
        generalize Real.exp (-100 * (t - c)) = E at hp1 hb hE'
        generalize Real.exp (-(13 / 10) * (t - c)) = K at hp2 ⊢
        linarith

end
end MindFormal.A705SupportPrograms.Shared
