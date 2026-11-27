import MindFormal.Run.A705SupportChoices.Enclosure
import MindFormal.Tools.ActivityConvolution
import MindFormal.Tools.JudgmentMargins.Calculus

set_option linter.style.header false

/-! 19.16 FM1.1--FM1.2 on the native run. Each mind keeps its own pool and bar:
the signed support surplus is the exact instantaneous target test, and on the
DW4.3 event a box-wide lower (upper) enclosure of an actual target gives the
activity's lower (upper) envelope with the reflected innovation paid, hence the
maintenance, recruitment and release times. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- FM1.1's signed support surplus `(1-ϑ)ψ(I_b) - ϑℋ_b`. -/
def surplus (θ z H : ℝ) : ℝ := (1 - θ) * z - θ * H

/-- FM1.1: with `ϑ = g + x^need`, the target exceeds the requirement exactly when
the surplus is positive, every other port of the own pool retained in `ℋ`. -/
theorem surplus_iff {C : Type*} [Fintype C] {σ g need : ℝ} (z : C → ℝ) (hz : ∀ j, 0 ≤ z j)
    (hσ : 0 < σ) (hneed : 0 < need) (b : C) :
    need < normalizedTarget σ g z b ↔
      0 < surplus (g + need) (z b) (σ + ∑ d ∈ Finset.univ.erase b, z d) := by
  have hP : 0 < pool σ z := pool_pos σ z hσ hz
  have hsplit : pool σ z = z b + (σ + ∑ d ∈ Finset.univ.erase b, z d) := by
    unfold pool
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    ring
  unfold normalizedTarget surplus
  constructor
  · intro h
    have h1 : need < z b / pool σ z - g := by
      rcases le_or_gt (z b / pool σ z - g) 0 with h0 | h0
      · rw [max_eq_right h0] at h; linarith
      · rwa [max_eq_left h0.le] at h
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hP] at h1
    rw [hsplit] at h1
    nlinarith
  · intro h
    have h1 : need < z b / pool σ z - g := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hP, hsplit]
      nlinarith
    exact h1.trans_le (le_max_left _ _)

theorem expConv_const {ν : ℝ} (hν : 0 < ν) (x0 c t : ℝ) :
    expConv ν x0 (fun _ ↦ c) t = c + (x0 - c) * Real.exp (-ν * t) := by
  rw [expConv_eq]
  have hk := expKernel_integral hν t
  rw [intervalIntegral.integral_mul_const, ← mul_assoc, hk]
  ring

/-- The deterministic lower and upper comparisons of the convolution. -/
theorem expConv_lower {ν x0 c t : ℝ} {T : ℝ → ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (hle : ∀ w ∈ Icc 0 t, c ≤ T w) :
    c + (x0 - c) * Real.exp (-ν * t) ≤ expConv ν x0 T t := by
  rw [← expConv_const hν]
  exact expConv_mono hν ht le_rfl intervalIntegrable_const hT hle

theorem expConv_upper {ν x0 c t : ℝ} {T : ℝ → ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (hle : ∀ w ∈ Icc 0 t, T w ≤ c) :
    expConv ν x0 T t ≤ c + (x0 - c) * Real.exp (-ν * t) := by
  rw [← expConv_const hν]
  exact expConv_mono hν ht le_rfl hT intervalIntegrable_const hle

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

namespace Box
variable {D : Box E a H}

/-- A box-wide lower target enclosure holds along the actual run on the event. -/
theorem target_lower {ω : Ω} (h : D.Closed ω) {i : Fin (N a)} {c : ℝ}
    (hc : ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 D.X D.Xr D.W D.v s →
      ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ D.inputs → (∀ j, q j ∈ ({0, 1} : Set ℝ)) →
      c ≤ normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g
        (assembledInputs (E.observed.member a).drift u q s) i)
    {s : ℝ} (hs : s ∈ Icc 0 (H : ℝ)) : c ≤ actualTarget E a ω i s := by
  have hsH := Real.toNNReal_le_iff_le_coe.mpr hs.2
  exact hc _ (h.box _ hsH) _ _ (E.observed.input_nonnegative _ ω a) (D.input ω h.stream.1 _ hsH)
    (E.observed.rawMode_binary s.toNNReal ω a)

theorem target_upper {ω : Ω} (h : D.Closed ω) {i : Fin (N a)} {c : ℝ}
    (hc : ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a), InCorridorBox 0 D.X D.Xr D.W D.v s →
      ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ D.inputs → (∀ j, q j ∈ ({0, 1} : Set ℝ)) →
      normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g
        (assembledInputs (E.observed.member a).drift u q s) i ≤ c)
    {s : ℝ} (hs : s ∈ Icc 0 (H : ℝ)) : actualTarget E a ω i s ≤ c := by
  have hsH := Real.toNNReal_le_iff_le_coe.mpr hs.2
  exact hc _ (h.box _ hsH) _ _ (E.observed.input_nonnegative _ ω a) (D.input ω h.stream.1 _ hsH)
    (E.observed.rawMode_binary s.toNNReal ω a)

/-- FM1.1's variation of constants on the native run, paying the reflected
innovation: a lower target `c` on `[0,t]` gives `c + (x(0)-c)e^{-νt} - 2b`. -/
theorem activity_lower {ω : Ω} (h : D.Closed ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin (N a)) {c : ℝ} (hle : ∀ s ∈ Icc 0 t, c ≤ actualTarget E a ω i s) :
    c + (mindActivity (E.observed.path a 0 ω) i - c) *
        Real.exp (-(E.observed.member a).activity.ν * t) - 2 * D.allowance (.inr (.inl i)) ≤
      mindActivity (E.observed.path a t.toNNReal ω) i := by
  have hm := abs_le.mp (h.activity i t ht).1
  have hint := (Supports.target_integrable h i).mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le H.coe_nonneg]; exact Icc_subset_Icc le_rfl ht.2)
  have hl := expConv_lower (x0 := mindActivity (E.observed.path a 0 ω) i)
    (E.observed.member a).activity.ν_pos ht.1 hint hle
  change _ ≤ unforced E a ω i t at hl
  linarith

theorem activity_upper {ω : Ω} (h : D.Closed ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin (N a)) {c : ℝ} (hle : ∀ s ∈ Icc 0 t, actualTarget E a ω i s ≤ c) :
    mindActivity (E.observed.path a t.toNNReal ω) i ≤
      c + (mindActivity (E.observed.path a 0 ω) i - c) *
        Real.exp (-(E.observed.member a).activity.ν * t) + 2 * D.allowance (.inr (.inl i)) := by
  have hm := abs_le.mp (h.activity i t ht).1
  have hint := (Supports.target_integrable h i).mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le H.coe_nonneg]; exact Icc_subset_Icc le_rfl ht.2)
  have hl := expConv_upper (x0 := mindActivity (E.observed.path a 0 ω) i)
    (E.observed.member a).activity.ν_pos ht.1 hint hle
  change unforced E a ω i t ≤ _ at hl
  linarith

/-- FM1.2's recruitment time with the innovation reserve: starting below the
lower target, the requirement is crossed by `ν⁻¹log((T_low-x(0))/(T_low-x^need-2b))`. -/
theorem recruit {ω : Ω} (h : D.Closed ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin (N a)) {low need : ℝ} (hle : ∀ s ∈ Icc 0 t, low ≤ actualTarget E a ω i s)
    (hgap : need + 2 * D.allowance (.inr (.inl i)) < low)
    (hx0 : mindActivity (E.observed.path a 0 ω) i < low)
    (hlong : Real.log ((low - mindActivity (E.observed.path a 0 ω) i) /
      (low - need - 2 * D.allowance (.inr (.inl i)))) / (E.observed.member a).activity.ν ≤ t) :
    need ≤ mindActivity (E.observed.path a t.toNNReal ω) i := by
  have hl := activity_lower h ht i hle
  set ν := (E.observed.member a).activity.ν
  have hν : 0 < ν := (E.observed.member a).activity.ν_pos
  set x0 := mindActivity (E.observed.path a 0 ω) i
  set r := low - need - 2 * D.allowance (.inr (.inl i))
  have hr : 0 < r := by simp only [r]; linarith
  have hq : 0 < (low - x0) / r := div_pos (by linarith) hr
  have h1 : Real.log ((low - x0) / r) ≤ ν * t := by
    rwa [div_le_iff₀ hν, mul_comm] at hlong
  have h2 : Real.exp (-(ν * t)) ≤ r / (low - x0) := by
    calc Real.exp (-(ν * t)) ≤ Real.exp (-Real.log ((low - x0) / r)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = r / (low - x0) := by rw [Real.exp_neg, Real.exp_log hq, inv_div]
  have h3 : (low - x0) * Real.exp (-ν * t) ≤ r := by
    rw [neg_mul]
    have hne : low - x0 ≠ 0 := (sub_pos.mpr hx0).ne'
    calc (low - x0) * Real.exp (-(ν * t)) ≤ (low - x0) * (r / (low - x0)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = r * ((low - x0) / (low - x0)) := by ring
      _ = r := by rw [div_self hne, mul_one]
  simp only [r] at h3
  nlinarith

/-- FM1.2's downward analogue: an upper target strictly below the requirement
releases it by `ν⁻¹log((x(0)-T_up)/(x^need-2b-T_up))`. -/
theorem release {ω : Ω} (h : D.Closed ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin (N a)) {up need : ℝ} (hle : ∀ s ∈ Icc 0 t, actualTarget E a ω i s ≤ up)
    (hgap : up < need - 2 * D.allowance (.inr (.inl i)))
    (hx0 : up < mindActivity (E.observed.path a 0 ω) i)
    (hlong : Real.log ((mindActivity (E.observed.path a 0 ω) i - up) /
      (need - 2 * D.allowance (.inr (.inl i)) - up)) / (E.observed.member a).activity.ν ≤ t) :
    mindActivity (E.observed.path a t.toNNReal ω) i ≤ need := by
  have hl := activity_upper h ht i hle
  set ν := (E.observed.member a).activity.ν
  have hν : 0 < ν := (E.observed.member a).activity.ν_pos
  set x0 := mindActivity (E.observed.path a 0 ω) i
  set r := need - 2 * D.allowance (.inr (.inl i)) - up
  have hr : 0 < r := by simp only [r]; linarith
  have hq : 0 < (x0 - up) / r := div_pos (by linarith) hr
  have h1 : Real.log ((x0 - up) / r) ≤ ν * t := by
    rwa [div_le_iff₀ hν, mul_comm] at hlong
  have h2 : Real.exp (-(ν * t)) ≤ r / (x0 - up) := by
    calc Real.exp (-(ν * t)) ≤ Real.exp (-Real.log ((x0 - up) / r)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = r / (x0 - up) := by rw [Real.exp_neg, Real.exp_log hq, inv_div]
  have h3 : (x0 - up) * Real.exp (-ν * t) ≤ r := by
    rw [neg_mul]
    have hne : x0 - up ≠ 0 := (sub_pos.mpr hx0).ne'
    calc (x0 - up) * Real.exp (-(ν * t)) ≤ (x0 - up) * (r / (x0 - up)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = r * ((x0 - up) / (x0 - up)) := by ring
      _ = r := by rw [div_self hne, mul_one]
  simp only [r] at h3
  nlinarith

/-- A seeded content kept above its requirement: entering at least `x^need + 2b`
with a lower target at least `x^need + 2b` on the window. -/
theorem maintain {ω : Ω} (h : D.Closed ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin (N a)) {low need : ℝ} (hle : ∀ s ∈ Icc 0 t, low ≤ actualTarget E a ω i s)
    (hgap : need + 2 * D.allowance (.inr (.inl i)) ≤ low)
    (hx0 : need + 2 * D.allowance (.inr (.inl i)) ≤ mindActivity (E.observed.path a 0 ω) i) :
    need ≤ mindActivity (E.observed.path a t.toNNReal ω) i := by
  have hl := activity_lower h ht i hle
  have he0 : 0 ≤ Real.exp (-(E.observed.member a).activity.ν * t) := (Real.exp_pos _).le
  have he1 : Real.exp (-(E.observed.member a).activity.ν * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [(E.observed.member a).activity.ν_pos, ht.1])
  nlinarith

/-- A content kept below its requirement: entering at most `x^need - 2b` with an
upper target at most `x^need - 2b`. -/
theorem hold_below {ω : Ω} (h : D.Closed ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin (N a)) {up need : ℝ} (hle : ∀ s ∈ Icc 0 t, actualTarget E a ω i s ≤ up)
    (hgap : up ≤ need - 2 * D.allowance (.inr (.inl i)))
    (hx0 : mindActivity (E.observed.path a 0 ω) i ≤ need - 2 * D.allowance (.inr (.inl i))) :
    mindActivity (E.observed.path a t.toNNReal ω) i ≤ need := by
  have hl := activity_upper h ht i hle
  have he0 : 0 ≤ Real.exp (-(E.observed.member a).activity.ν * t) := (Real.exp_pos _).le
  have he1 : Real.exp (-(E.observed.member a).activity.ν * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [(E.observed.member a).activity.ν_pos, ht.1])
  nlinarith

end Box

/-- Finitely many minds' DW4.3 events hold together, the bills summed. -/
theorem group_closed [Finite J] (D : (a : A) → Box E a H)
    (cap : (a : A) → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (hcap : ∀ a c, 0 ≤ cap a c)
    (hbracket : ∀ a, ∀ ω ∈ (D a).received ∩ (D a).prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H (D a).parameters.stop ω ≤
        ENNReal.ofReal (cap a c)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ a, (D a).bill (cap a)) ≤ μ.real good ∧ ∀ ω ∈ good, ∀ a, (D a).Closed ω := by
  choose g hm _ hp he using fun a ↦ (D a).closed_event (cap a) (hcap a) (hbracket a)
  obtain ⟨hmeas, hmass⟩ := JudgmentMargins.intersection_mass μ g (fun a ↦ (D a).bill (cap a)) hm hp
  exact ⟨⋂ a, g a, hmeas, hmass, fun ω hω a ↦ he a ω ((mem_iInter.mp hω) a)⟩

end
end MindFormal.A705SupportChoices
