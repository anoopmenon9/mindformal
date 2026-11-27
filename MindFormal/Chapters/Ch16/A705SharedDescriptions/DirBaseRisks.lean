import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirGRisk
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirNoiseWorse

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: the base pair's risks under fair bits. At loadings at most `10⁻⁹` the read at `19/2`
with bar `10⁻⁵` is `PQ` up to `1/128`; bar `3/20000` reads zero and bar `0` reads one; the read at
`13/2`, and at `23/2` after the input ends at `19/2`, misses `PQ = 1`; copies that both receive `P`
read `P`. At loading `1` the answer content is aware except with probability below `1/25000`. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal

theorem base_adm5 (k : Bool) : (baseData (1 / 100000) k).Admissible := by cases k <;> decide +kernel
theorem base_adm15 (k : Bool) : (baseData (3 / 20000) k).Admissible := by cases k <;> decide +kernel
theorem base_adm0 (k : Bool) : (baseData 0 k).Admissible := by cases k <;> decide +kernel

/-- The read of mind `a` at time `13/2`. -/
def t13 : ℝ≥0 := ⟨13 / 2, by norm_num⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}

/-- The same pair with every original loading `e`. -/
def PairSetup.withE (X : PairSetup ℱ) (e : ℝ) (he : 0 < e) : PairSetup ℱ :=
  ⟨e, he, X.P, X.Q, X.P_known, X.Q_known, X.P_binary, X.Q_binary⟩

/-- Copies: both minds receive `P`. -/
def PairSetup.copyP (X : PairSetup ℱ) : PairSetup ℱ :=
  ⟨X.e, X.e_pos, X.P, X.P, X.P_known, X.P_known, X.P_binary, X.P_binary⟩

theorem base_read_eq (c : ℚ) (κ : Bool → Bool) (hα : ∀ a, (baseData c (κ a)).Admissible) (endq : Bool)
    (X : PairSetup ℱ) (Hr : ℝ≥0) (a : Bool) (ω : Ω) :
    famRead hB hnull (baseFam (fun _ ↦ c) κ hα endq) X Hr a ω =
      if (c : ℝ) ≤ mindActivity ((famExperiment hB hnull (baseFam (fun _ ↦ c) κ hα endq) X).observed.path a Hr ω) 2
        then 1 else 0 := rfl

/-- The base pair's risks for mind `a` at loadings at most `10⁻⁹`. -/
theorem base_risks (X : PairSetup ℱ) (hX : FairBits μ X.P X.Q) (heX : X.e ≤ 1 / 10 ^ 9) (κ : Bool → Bool)
    (a : Bool) :
    pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a) ≤ 1 / 128 ∧
    pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) true) X pairH a) ≤ 1 / 128 ∧
    1 / 4 - 1 / 128 ≤ pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 3 / 20000) κ (fun a ↦ base_adm15 (κ a)) false) X pairH a) ∧
    3 / 4 - 1 / 128 ≤ pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 0) κ (fun a ↦ base_adm0 (κ a)) false) X pairH a) ∧
    1 / 4 - 1 / 128 ≤ pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) true) X t13 a) ∧
    1 / 4 - 1 / 128 ≤ pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) true) X baseH a) ∧
    1 / 4 - 1 / 128 ≤ pairRisk μ X.P
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a) := by
  have hPQm : Measurable fun ω ↦ X.P ω * X.Q ω := hX.P_meas.mul hX.Q_meas
  obtain ⟨m1, m0, m10, m01⟩ := fair_masses hX
  have hS1 : MeasurableSet {ω | X.P ω * X.Q ω = 1} := hPQm (measurableSet_singleton 1)
  have hS0 : MeasurableSet {ω | X.P ω * X.Q ω = 0} := hPQm (measurableSet_singleton 0)
  have hpq (ω : Ω) : X.P ω * X.Q ω = X.bit a ω * X.bit (!a) ω := by
    cases a <;> simp [PairSetup.bit, mul_comm]
  have hboth (ω : Ω) : X.bit a ω = 1 ∧ X.bit (!a) ω = 1 ↔ X.P ω * X.Q ω = 1 := by
    constructor
    · rintro ⟨h1, h2⟩; rw [hpq, h1, h2]; norm_num
    · exact bits_one a
  -- the event at each bar and input end
  have ev (c : ℚ) (hc : ∀ k, (baseData c k).Admissible) (endq : Bool) :=
    base_event (hB := hB) (hnull := hnull) (α := fun _ ↦ c) (κ := κ) (hα := fun a ↦ hc (κ a)) (endq := endq) X heX
  have hRm (c : ℚ) (hc : ∀ k, (baseData c k).Admissible) (endq : Bool) (Hr : ℝ≥0) :=
    famRead_measurable (hB := hB) (hnull := hnull) (baseFam (fun _ ↦ c) κ (fun a ↦ hc (κ a)) endq) X Hr a
  have hR01 (c : ℚ) (hc : ∀ k, (baseData c k).Admissible) (endq : Bool) (Hr : ℝ≥0) :=
    famRead_01 (hB := hB) (hnull := hnull) (baseFam (fun _ ↦ c) κ (fun a ↦ hc (κ a)) endq) X Hr a
  -- bar `10⁻⁵`: right on the event, with or without the input end
  have hright (endq : Bool) : pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
      (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) endq) X pairH a) ≤ 1 / 128 := by
    obtain ⟨good, hgm, hmass, hgood⟩ := ev (1 / 100000) base_adm5 endq
    apply risk_le_of_event (hRm _ base_adm5 endq pairH) hPQm (hR01 _ base_adm5 endq pairH) hX.PQ01 hgm hmass
    intro ω hω
    obtain ⟨-, -, hb, hnb⟩ := hgood ω hω a
    rw [base_read_eq]
    by_cases h : X.bit a ω = 1 ∧ X.bit (!a) ω = 1
    · rw [(hboth ω).mp h, ite_eq_left (by push_cast; exact (hb h).1)]
    · have hz : X.P ω * X.Q ω = 0 := (hX.PQ01 ω).resolve_right (fun h1 ↦ h ((hboth ω).mpr h1))
      rw [hz, ite_eq_right (not_le.mpr (by push_cast; exact hnb h))]
  refine ⟨hright false, hright true, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨good, hgm, hmass, hgood⟩ := ev (3 / 20000) base_adm15 false
    have := risk_ge_of_event (hRm _ base_adm15 false pairH) hPQm (hR01 _ base_adm15 false pairH) hX.PQ01 hgm hS1 hmass (by
      rintro ω ⟨hω, hs⟩
      obtain ⟨-, -, hb, -⟩ := hgood ω hω a
      have h := (hboth ω).mpr hs
      rw [base_read_eq, show X.P ω * X.Q ω = 1 from hs, ite_eq_right (not_le.mpr (by push_cast; exact (hb h).2.1))]
      norm_num)
    linarith
  · obtain ⟨good, hgm, hmass, hgood⟩ := ev 0 base_adm0 false
    have := risk_ge_of_event (hRm _ base_adm0 false pairH) hPQm (hR01 _ base_adm0 false pairH) hX.PQ01 hgm hS0 hmass (by
      rintro ω ⟨hω, hs⟩
      obtain ⟨h0, -⟩ := hgood ω hω a
      rw [base_read_eq, show X.P ω * X.Q ω = 0 from hs, ite_eq_left (by push_cast; exact h0)]
      norm_num)
    linarith
  · obtain ⟨good, hgm, hmass, hgood⟩ := ev (1 / 100000) base_adm5 true
    have := risk_ge_of_event (hRm _ base_adm5 true t13) hPQm (hR01 _ base_adm5 true t13) hX.PQ01 hgm hS1 hmass (by
      rintro ω ⟨hω, hs⟩
      obtain ⟨-, h13, -, -⟩ := hgood ω hω a
      rw [base_read_eq, show X.P ω * X.Q ω = 1 from hs, ite_eq_right (not_le.mpr (by push_cast; exact h13))]
      norm_num)
    linarith
  · obtain ⟨good, hgm, hmass, hgood⟩ := ev (1 / 100000) base_adm5 true
    have := risk_ge_of_event (hRm _ base_adm5 true baseH) hPQm (hR01 _ base_adm5 true baseH) hX.PQ01 hgm hS1 hmass (by
      rintro ω ⟨hω, hs⟩
      obtain ⟨-, -, hb, -⟩ := hgood ω hω a
      have h := (hboth ω).mpr hs
      rw [base_read_eq, show X.P ω * X.Q ω = 1 from hs,
        ite_eq_right (not_le.mpr (by push_cast; exact (hb h).2.2 rfl))]
      norm_num)
    linarith
  · obtain ⟨good, hgm, hmass, hgood⟩ := ev (1 / 100000) base_adm5 false
    have hS : MeasurableSet {ω | X.P ω = 1 ∧ X.Q ω = 0} := hX.meas_pattern 1 0
    have := risk_ge_of_event (hRm _ base_adm5 false pairH) hX.P_meas (hR01 _ base_adm5 false pairH) hX.P01 hgm hS hmass (by
      rintro ω ⟨hω, hp, hq⟩
      obtain ⟨-, -, -, hnb⟩ := hgood ω hω a
      have h : ¬ (X.bit a ω = 1 ∧ X.bit (!a) ω = 1) := fun h ↦ by
        have := (hboth ω).mp h; rw [hp, hq] at this; norm_num at this
      rw [base_read_eq, hp, ite_eq_right (not_le.mpr (by push_cast; exact hnb h))]
      norm_num)
    linarith

/-- Copies that both receive `P` at loadings at most `10⁻⁹`: mind `a` reads `P` up to `1/128`, so
it misses `PQ` on `P = 1, Q = 0`. -/
theorem copy_risks (X : PairSetup ℱ) (hX : FairBits μ X.P X.Q) (heX : X.e ≤ 1 / 10 ^ 9) (κ : Bool → Bool)
    (a : Bool) :
    pairRisk μ X.P
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X.copyP pairH a) ≤ 1 / 128 ∧
    1 / 4 - 1 / 128 ≤ pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X.copyP pairH a) := by
  obtain ⟨good, hgm, hmass, hgood⟩ := base_event (hB := hB) (hnull := hnull) (α := fun _ ↦ 1 / 100000) (κ := κ)
    (hα := fun a ↦ base_adm5 (κ a)) (endq := false) X.copyP heX
  have hRm := famRead_measurable (hB := hB) (hnull := hnull)
    (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X.copyP pairH a
  have hR01 := famRead_01 (hB := hB) (hnull := hnull)
    (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X.copyP pairH a
  have hbit (ω : Ω) (b : Bool) : X.copyP.bit b ω = X.P ω := by cases b <;> rfl
  have hread : ∀ ω ∈ good, famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false)
      X.copyP pairH a ω = X.P ω := by
    intro ω hω
    obtain ⟨-, -, hb, hnb⟩ := hgood ω hω a
    rw [base_read_eq]
    rcases X.P_binary ω with hp | hp
    · have h : ¬ (X.copyP.bit a ω = 1 ∧ X.copyP.bit (!a) ω = 1) := by rw [hbit, hbit, hp]; norm_num
      rw [hp, ite_eq_right (not_le.mpr (by push_cast; exact hnb h))]
    · have h : X.copyP.bit a ω = 1 ∧ X.copyP.bit (!a) ω = 1 := by rw [hbit, hbit, hp]; exact ⟨rfl, rfl⟩
      rw [hp, ite_eq_left (by push_cast; exact (hb h).1)]
  have hPQm : Measurable fun ω ↦ X.P ω * X.Q ω := hX.P_meas.mul hX.Q_meas
  obtain ⟨-, -, m10, -⟩ := fair_masses hX
  refine ⟨risk_le_of_event hRm hX.P_meas hR01 hX.P01 hgm hmass hread, ?_⟩
  have := risk_ge_of_event hRm hPQm hR01 hX.PQ01 hgm (hX.meas_pattern 1 0) hmass (by
    rintro ω ⟨hω, hp, hq⟩
    rw [hread ω hω, hp, hq]; norm_num)
  linarith

/-- At loading `1` the base pair's answer content is aware except with probability below
`1/25000`: mind `a`'s risk is at least `3/4 − 1/25000`. -/
theorem base_risk_loud (X : PairSetup ℱ) (hX : FairBits μ X.P X.Q) (he1 : X.e = 1) (κ : Bool → Bool)
    (a : Bool) :
    3 / 4 - 1 / 25000 ≤ pairRisk μ (fun ω ↦ X.P ω * X.Q ω)
        (famRead hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a) := by
  set E := famExperiment hB hnull (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X
  have hfl := base_answer_floor (hB := hB) (hnull := hnull) (α := fun _ ↦ 1 / 100000) (κ := κ)
    (hα := fun a ↦ base_adm5 (κ a)) (endq := false) X a (H := pairH) (by rw [← NNReal.coe_pos, pairH_coe]; norm_num)
    (c := 1 / 100000) (by norm_num)
  have hchi : 1 / 4 ≤ ReflectedOU.chi 4 X.e pairH := by
    rw [he1, pairH_coe]
    unfold ReflectedOU.chi
    rw [one_mul]
    apply Real.le_sqrt_of_sq_le
    have h1 : Real.exp (-2 * 4 * (19 / 2)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
    have h2 := Real.exp_neg_one_lt_half
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hpi : (5 / 2 : ℝ) ≤ √(2 * Real.pi) := by
    apply Real.le_sqrt_of_sq_le; nlinarith [Real.pi_gt_d2]
  have hden : 5 / 8 ≤ ReflectedOU.chi 4 X.e pairH * √(2 * Real.pi) := by nlinarith
  have hsmall : μ.real {ω | mindActivity (E.observed.path a pairH ω) 2 < 1 / 100000} ≤ 1 / 25000 := by
    refine hfl.trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hxm : Measurable fun ω ↦ mindActivity (E.observed.path a pairH ω) 2 :=
    (measurable_pi_apply _).comp ((E.observed.adapted a pairH).mono (ℱ.le pairH)).measurable
  have hPQm : Measurable fun ω ↦ X.P ω * X.Q ω := hX.P_meas.mul hX.Q_meas
  have hS0 : MeasurableSet {ω | X.P ω * X.Q ω = 0} := hPQm (measurableSet_singleton 0)
  have hA : MeasurableSet {ω | (1 / 100000 : ℝ) ≤ mindActivity (E.observed.path a pairH ω) 2} :=
    measurableSet_le measurable_const hxm
  have hr := risk_ge_of_bad (μ := μ) (famRead_measurable (hB := hB) (hnull := hnull)
    (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false) X pairH a) hPQm
    (famRead_01 (hB := hB) (hnull := hnull) (baseFam (fun _ ↦ 1 / 100000) κ (fun a ↦ base_adm5 (κ a)) false)
      X pairH a) hX.PQ01 (hS0.inter hA) (by
      rintro ω ⟨hs, hx⟩
      rw [base_read_eq, show X.P ω * X.Q ω = 0 from hs, ite_eq_left (by push_cast; exact hx)]
      norm_num)
  have hsub : {ω | X.P ω * X.Q ω = 0} ⊆ ({ω | X.P ω * X.Q ω = 0} ∩
      {ω | (1 / 100000 : ℝ) ≤ mindActivity (E.observed.path a pairH ω) 2}) ∪
      {ω | mindActivity (E.observed.path a pairH ω) 2 < 1 / 100000} := by
    intro ω hω
    by_cases hx : (1 / 100000 : ℝ) ≤ mindActivity (E.observed.path a pairH ω) 2
    · exact Or.inl ⟨hω, hx⟩
    · exact Or.inr (not_le.mp hx)
  have h1 := measureReal_mono hsub (μ := μ)
  have h2 := measureReal_union_le (μ := μ) ({ω | X.P ω * X.Q ω = 0} ∩
      {ω | (1 / 100000 : ℝ) ≤ mindActivity (E.observed.path a pairH ω) 2})
      {ω | mindActivity (E.observed.path a pairH ω) 2 < 1 / 100000}
  rw [hX.zero_mass] at h1
  unfold pairRisk; linarith

end
end MindFormal.A705SharedDescriptions
