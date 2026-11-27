import MindFormal.Chapters.Ch06.A761WidthSharpness.BranchRace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Section 6's informative state and the controlled paths from it. The member enters with
activities `(1, 1, 1/10)`, values `v_j = (0, 1)`, `v_ℓ = (1, 0)`, `v_i = (0, 0)`, relations and
traces zero, both clocks released at zero: `j` wins at once and is attended for `ρ = 2`. The
controlled path holds every activity, lets each trace follow D4 exactly, lowers both cue
scores below the attention threshold by time one (so no later focus event), drives the sought
content's link from `j` linearly to `M` by the deadline `t` and every cue row to `-1`; its
control is what the complete drift leaves of the path. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Section 6's informative state. -/
def infoState : State
  | .inl _ => 0
  | .inr (.inl k) => if k = 2 then 1 / 10 else 1
  | .inr (.inr (.inl (k, b, _))) => if (k = 0 ∧ b = 1) ∨ (k = 1 ∧ b = 0) then 1 else 0
  | .inr (.inr (.inr _)) => 0

theorem infoState_physical : PhysicalMindState infoState := by
  refine ⟨fun k ↦ ?_, fun k l ↦ le_rfl⟩
  change (0 : ℝ) ≤ if k = 2 then 1 / 10 else 1
  split_ifs <;> norm_num

/-- Section 6's complete entering condition: no entering pulse, both clocks released. -/
def infoEntry : Entry := ⟨⟨infoState, infoState_physical⟩, 0, 0⟩

/-- The held activity of each content. -/
def xbar (k : Fin 3) : ℝ := if k = 2 then 1 / 10 else 1

theorem xbar_pos (k : Fin 3) : 1 / 10 ≤ xbar k ∧ xbar k ≤ 1 := by
  unfold xbar; split_ifs <;> norm_num

def ramp (t s : ℝ) : ℝ := max 0 (min (s / t) 1)
def ramp1 (s : ℝ) : ℝ := max 0 (min s 1)

theorem ramp_mem (t s : ℝ) : 0 ≤ ramp t s ∧ ramp t s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
theorem ramp1_mem (s : ℝ) : 0 ≤ ramp1 s ∧ ramp1 s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The controlled path. -/
def skel (M t s : ℝ) : State
  | .inl (i, j) => if i = 2 then (if j = 0 then M * ramp t s else 0) else -ramp t s
  | .inr (.inl k) => xbar k
  | .inr (.inr (.inl (k, b, _))) =>
      if k = 0 ∧ b = 1 then 1 - 3 * ramp1 s
      else if k = 1 ∧ b = 0 then 1
      else if k = 1 ∧ b = 1 then -3 * ramp1 s else 0
  | .inr (.inr (.inr (k, _))) => xbar k * (1 - Real.exp (-max s 0))

theorem skel_zero (M t : ℝ) : skel M t 0 = infoState := by
  funext c
  rcases c with ⟨i, j⟩ | (k | (⟨k, b, _⟩ | ⟨k, _⟩))
  · simp [skel, infoState, ramp]
  · simp [skel, infoState, xbar]
  · fin_cases k <;> fin_cases b <;> simp [skel, infoState, ramp1]
  · simp [skel, infoState]

theorem skel_continuous (M t : ℝ) : Continuous (skel M t) := by
  have hr : Continuous (ramp t) := by unfold ramp; fun_prop
  have hr1 : Continuous ramp1 := by unfold ramp1; fun_prop
  refine continuous_pi fun c ↦ ?_
  rcases c with ⟨i, j⟩ | (k | (⟨k, b, _⟩ | ⟨k, _⟩))
  · simp only [skel]; split_ifs <;> fun_prop
  · exact continuous_const
  · simp only [skel]; split_ifs <;> fun_prop
  · simp only [skel]; fun_prop

theorem skel_bound (M t s : ℝ) : ‖skel M t s‖ ≤ |M| + 3 := by
  have hM := abs_nonneg M
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun c ↦ ?_
  rw [Real.norm_eq_abs]
  have hr := ramp_mem t s
  have hr1 := ramp1_mem s
  rcases c with ⟨i, j⟩ | (k | (⟨k, b, _⟩ | ⟨k, _⟩))
  · simp only [skel]
    split_ifs
    · rw [abs_mul, abs_of_nonneg hr.1]; nlinarith
    · rw [abs_zero]; positivity
    · rw [abs_neg, abs_of_nonneg hr.1]; linarith
  · simp only [skel]; have := xbar_pos k; rw [abs_of_pos (by linarith)]; linarith
  · simp only [skel]
    split_ifs <;> (rw [abs_le]; constructor <;> linarith)
  · simp only [skel]
    have := xbar_pos k
    have he := Real.exp_pos (-max s 0)
    have he1 : Real.exp (-max s 0) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := le_max_right s 0; linarith)
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith

theorem skel_trace_nonneg (M t s : ℝ) (k : Fin 3) (l : Unit) :
    0 ≤ mindTrace (skel M t s) k l := by
  change 0 ≤ xbar k * (1 - Real.exp (-max s 0))
  have := xbar_pos k
  have he1 : Real.exp (-max s 0) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := le_max_right s 0; linarith)
  nlinarith

/-- The controlled mode: `j`'s pulse from its win at zero, for `ρ = 2`. -/
def qbar (s : ℝ) (k : Fin 3) : ℝ := if k = 0 ∧ s < 2 then 1 else 0

theorem qbar_binary (s : ℝ) (k : Fin 3) : qbar s k ∈ ({0, 1} : Set ℝ) := by
  unfold qbar; split_ifs <;> simp

theorem qbar_measurable (k : Fin 3) : Measurable fun s ↦ qbar s k := by
  unfold qbar
  by_cases hk : k = 0
  · simp only [hk, true_and]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  · simp [hk]

variable {m χ ς : ℝ}

/-- The complete drift along the controlled path, with the controlled mode. -/
def skelDrift (m χ ς M t : ℝ) (c : Coord) (s : ℝ) : ℝ :=
  assembledDrift (mind m χ ς).drift input (qbar s) (skel M t s) c

theorem skel_mem (M t s : ℝ) : skel M t s ∈
    {z : State | ‖z‖ ≤ |M| + 3 ∧ ∀ i, 0 ≤ mindTrace z i} :=
  ⟨skel_bound M t s, fun i ↦ by
    intro l; exact skel_trace_nonneg M t s i l⟩

theorem skelDrift_branch_continuous (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) (M t : ℝ)
    (q : Fin 3 → ℝ) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (c : Coord) :
    Continuous fun s ↦ assembledDrift (mind m χ ς).drift input q (skel M t s) c := by
  have hl := physicalDrift_box_lipschitz (mind m χ ς).drift (mind_regular hm hχ hς)
    (R := |M| + 3) input q (by exact_mod_cast input_norm) input_nonneg hq
  have hc := hl.continuousOn.comp_continuous (skel_continuous M t) (skel_mem M t)
  exact (continuous_apply c).comp hc

theorem skelDrift_bound (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) (M t : ℝ) (c : Coord)
    (s : ℝ) : |skelDrift m χ ς M t c s| ≤
      fullBoxDriftBound (mind m χ ς).drift (mind_regular hm hχ hς) 1 (|M| + 3) := by
  have hqn : ‖qbar s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    rcases qbar_binary s i with h | h <;> simp_all
  have hb := physicalDrift_box_bound (mind m χ ς).drift (mind_regular hm hχ hς)
    zero_le_one (by positivity) input (qbar s) (skel M t s) (by exact_mod_cast input_norm) hqn
    (skel_bound M t s) input_nonneg (qbar_binary s) (fun i l ↦ skel_trace_nonneg M t s i l)
  exact (norm_le_pi_norm _ c).trans hb

theorem skelDrift_measurable (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) (M t : ℝ) (c : Coord) :
    Measurable (skelDrift m χ ς M t c) := by
  have h0 := (skelDrift_branch_continuous hm hχ hς M t (fun k ↦ if k = 0 then 1 else 0)
    (fun k ↦ by split_ifs <;> simp) c).measurable
  have h1 := (skelDrift_branch_continuous hm hχ hς M t 0 (fun k ↦ by simp) c).measurable
  have he : skelDrift m χ ς M t c = fun s ↦ if s < 2 then
      assembledDrift (mind m χ ς).drift input (fun k ↦ if k = 0 then 1 else 0) (skel M t s) c
      else assembledDrift (mind m χ ς).drift input 0 (skel M t s) c := by
    funext s
    unfold skelDrift
    by_cases hs : s < 2
    · simp only [hs, ↓reduceIte]; congr 2; funext k; simp [qbar, hs]
    · simp only [hs, ↓reduceIte]; congr 2; funext k; simp [qbar, hs]
  rw [he]
  exact Measurable.ite measurableSet_Iio h0 h1

theorem skelDrift_integrable (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) (M t : ℝ) (c : Coord)
    (a b : ℝ) : IntervalIntegrable (skelDrift m χ ς M t c) volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (by simp)
    (skelDrift_measurable hm hχ hς M t c).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs]; exact skelDrift_bound hm hχ hς M t c s)

/-- The control: what the complete drift leaves of the controlled path. -/
def ctrl (m χ ς M t s : ℝ) (c : Coord) : ℝ :=
  skel M t s c - skel M t 0 c - ∫ u in (0 : ℝ)..s, skelDrift m χ ς M t c u

theorem ctrl_continuous (hm : 0 < m) (hχ : 0 < χ) (hς : 0 < ς) (M t : ℝ) (c : Coord) :
    Continuous fun s ↦ ctrl m χ ς M t s c :=
  (((continuous_apply c).comp (skel_continuous M t)).sub continuous_const).sub
    (intervalIntegral.continuous_primitive (skelDrift_integrable hm hχ hς M t c) 0)

theorem ctrl_zero (M t : ℝ) (c : Coord) : ctrl m χ ς M t 0 c = 0 := by
  simp [ctrl]

/-- The traces follow D4 exactly: no control on them. -/
theorem ctrl_trace (M t : ℝ) {s : ℝ} (hs : 0 ≤ s) (k : Fin 3) (l : Unit) :
    ctrl m χ ς M t s (.inr (.inr (.inr (k, l)))) = 0 := by
  have hint : (∫ u in (0 : ℝ)..s, skelDrift m χ ς M t (.inr (.inr (.inr (k, l)))) u) =
      ∫ u in (0 : ℝ)..s, xbar k * Real.exp (-u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs] at hu
    simp only [skelDrift, assembledDrift, Sum.elim_inr]
    change ((1 : ℚ) : ℝ) * (xbar k - xbar k * (1 - Real.exp (-max u 0))) = _
    rw [max_eq_left hu.1]
    push_cast
    ring
  have hexp : (∫ u in (0 : ℝ)..s, Real.exp (-u)) = 1 - Real.exp (-s) := by
    rw [intervalIntegral.integral_comp_neg (fun u ↦ Real.exp u), integral_exp]
    simp
  unfold ctrl
  rw [hint, intervalIntegral.integral_const_mul, hexp]
  change xbar k * (1 - Real.exp (-max s 0)) - xbar k * (1 - Real.exp (-max 0 0)) - _ = 0
  rw [max_eq_left hs]
  simp

end
end MindFormal.A761WidthSharpness
