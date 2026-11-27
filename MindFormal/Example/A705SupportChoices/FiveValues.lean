import MindFormal.Example.A705SupportChoices.FiveSound

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9: soundness of a checked phase for the compared values. III's drift of content
`i`'s compared value splits into `η r_i (κ + Σ_{j≠i}(Ċ_j - r_j)v_j - r_i v_i)`, bounded by the
phase's Euler band, and the trace-derivative part `η r_i ṙ_i v_i`, integrated exactly as
`η v_c (r(σ)² - r(a)²)/2` plus a remainder; on a relaxation phase it is `-α ṽ + g` with
`α, g` in their bands and the barrier applies. A continuous induction keeps every value in
its box. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory CountableContinuationRepair FiveBands
open scoped NNReal BigOperators

variable {G : SharpPath 3 2 Unit Unit} {H : ℝ} {S S' : Bands} {P : Phase}

/-- Another content's surprise contribution, and the sum over the others. -/
def termR (G : SharpPath 3 2 Unit Unit) (j : Fin 3) (s : ℝ) : ℝ :=
  (20 * (xA G j s - rT G j s) - rT G j s) * vV G j s
def crossR (G : SharpPath 3 2 Unit Unit) (i : Fin 3) (s : ℝ) : ℝ :=
  (if i.val = 0 then 0 else termR G 0 s) + (if i.val = 1 then 0 else termR G 1 s) +
    (if i.val = 2 then 0 else termR G 2 s)

/-- The value coordinate and its drift. -/
abbrev vc3 (i : Fin 3) : CoordinateIndex (Fin 3) 2 Unit Unit := .inr (.inr (.inl (i, 0, ())))

def vDrift (G : SharpPath 3 2 Unit Unit) (i : Fin 3) (s : ℝ) : ℝ :=
  assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (vc3 i)

/-- The Euler part and the trace-derivative part. -/
def vPart1 (G : SharpPath 3 2 Unit Unit) (i : Fin 3) (s : ℝ) : ℝ :=
  (eta0 : ℝ) * rT G i s * (4000 * G.input s 2 + crossR G i s + (-rT G i s) * vV G i s)
def vPart2 (G : SharpPath 3 2 Unit Unit) (i : Fin 3) (s : ℝ) : ℝ :=
  (eta0 : ℝ) * (rT G i s * (20 * (xA G i s - rT G i s))) * vV G i s

theorem vDrift_eq (hg : Good G H) (i : Fin 3) (s : ℝ) :
    vDrift G i s = vPart1 G i s + vPart2 G i s := by
  unfold vDrift vPart1 vPart2
  rw [hg.data, five_value_drift _ _ _ (fun k ↦ (G.physical s).2 k ())]
  unfold crossR termR xA rT vV
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

theorem vT_increment (i : Fin 3) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    vT G i t - vT G i s = ∫ w in s..t, vDrift G i w := by
  have := G.increment (vc3 i) rfl hs hst
  unfold vT vDrift
  change G.state t (vc3 i) - _ - (G.state s (vc3 i) - _) = _
  linarith

theorem vDrift_integrable (i : Fin 3) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (vDrift G i) volume s t := G.drift_integrable (vc3 i) hs hst

theorem vPart2_continuous (i : Fin 3) : Continuous (vPart2 G i) := by
  unfold vPart2 rT xA vV
  have h : ∀ c, Continuous fun w ↦ G.state w c := fun c ↦ (continuous_apply c).comp G.state.continuous
  exact (continuous_const.mul ((h _).mul (continuous_const.mul ((h _).sub (h _))))).mul (h _)

/-- The box facts at one time. -/
structure BoxAt (G : SharpPath 3 2 Unit Unit) (S : Bands) (P : Phase) (s : ℝ) : Prop where
  x : ∀ i, ((P.X0 S i : ℚ) : ℝ) ≤ xA G i s ∧ xA G i s ≤ P.XH S i
  r : ∀ i, ((P.RL S i : ℚ) : ℝ) ≤ rT G i s ∧ rT G i s ≤ P.RH S i
  v : ∀ i, ((P.VL i : ℚ) : ℝ) < vV G i s ∧ vV G i s < P.VH i
  u : G.input s 2 = P.u 2

theorem cd_mem (hB : BoxAt G S P s) (j : Fin 3) :
    ((P.CDL S j : ℚ) : ℝ) ≤ 20 * (xA G j s - rT G j s) ∧ 20 * (xA G j s - rT G j s) ≤ P.CDH S j := by
  simp only [Phase.CDL, Phase.CDH, laQ]; push_cast
  constructor <;> nlinarith [(hB.x j).1, (hB.x j).2, (hB.r j).1, (hB.r j).2]

theorem term_mem (hB : BoxAt G S P s) (j : Fin 3) :
    ((P.termLo S j : ℚ) : ℝ) ≤ termR G j s ∧ termR G j s ≤ P.termHi S j := by
  have hcd := cd_mem hB j
  have hk : ((P.CDL S j - P.RH S j : ℚ) : ℝ) ≤ 20 * (xA G j s - rT G j s) - rT G j s ∧
      20 * (xA G j s - rT G j s) - rT G j s ≤ ((P.CDH S j - P.RL S j : ℚ) : ℝ) := by
    push_cast; constructor <;> linarith [hcd.1, hcd.2, (hB.r j).1, (hB.r j).2]
  exact prod_mem hk ⟨(hB.v j).1.le, (hB.v j).2.le⟩

theorem cross_mem (hB : BoxAt G S P s) (i : Fin 3) :
    ((P.crossLo S i : ℚ) : ℝ) ≤ crossR G i s ∧ crossR G i s ≤ P.crossHi S i := by
  have h0 := term_mem hB 0
  have h1 := term_mem hB 1
  have h2 := term_mem hB 2
  unfold Phase.crossLo Phase.crossHi crossR
  fin_cases i <;> simp <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem part1_mem (hB : BoxAt G S P s) (i : Fin 3) :
    ((P.FL S i : ℚ) : ℝ) ≤ vPart1 G i s ∧ vPart1 G i s ≤ P.FH S i := by
  have hc := cross_mem hB i
  have hsd : ((P.sdLo S i : ℚ) : ℝ) ≤ (-rT G i s) * vV G i s ∧ (-rT G i s) * vV G i s ≤ P.sdHi S i := by
    unfold Phase.sdLo Phase.sdHi
    exact prod_mem (by push_cast; constructor <;> linarith [(hB.r i).1, (hB.r i).2])
      ⟨(hB.v i).1.le, (hB.v i).2.le⟩
  have hk : ((P.ka + P.crossLo S i + P.sdLo S i : ℚ) : ℝ) ≤ 4000 * G.input s 2 + crossR G i s + (-rT G i s) * vV G i s ∧
      4000 * G.input s 2 + crossR G i s + (-rT G i s) * vV G i s ≤ ((P.ka + P.crossHi S i + P.sdHi S i : ℚ) : ℝ) := by
    simp only [Phase.ka, kaQ]; push_cast; rw [hB.u]
    constructor <;> linarith [hc.1, hc.2, hsd.1, hsd.2]
  have he : ((etaQ * P.RL S i : ℚ) : ℝ) ≤ (eta0 : ℝ) * rT G i s ∧ (eta0 : ℝ) * rT G i s ≤ ((etaQ * P.RH S i : ℚ) : ℝ) := by
    have h0 : (0 : ℝ) < eta0 := by norm_num [eta0]
    have hq : (etaQ : ℝ) = eta0 := by norm_num [etaQ, eta0]
    push_cast; rw [hq]
    constructor <;> nlinarith [(hB.r i).1, (hB.r i).2]
  unfold Phase.FL Phase.FH vPart1
  exact prod_mem he hk

/-- The relaxation form of the drift. -/
def vAlpha (G : SharpPath 3 2 Unit Unit) (i : Fin 3) (s : ℝ) : ℝ :=
  (eta0 : ℝ) * rT G i s * (rT G i s - 20 * (xA G i s - rT G i s))
def vForce (G : SharpPath 3 2 Unit Unit) (i : Fin 3) (s : ℝ) : ℝ :=
  (eta0 : ℝ) * rT G i s * (4000 * G.input s 2 + crossR G i s) -
    vAlpha G i s * G.driver s.toNNReal (vc3 i)

theorem vDrift_relax (hg : Good G H) (i : Fin 3) (s : ℝ) :
    vDrift G i s = -vAlpha G i s * vT G i s + vForce G i s := by
  rw [vDrift_eq hg]
  unfold vPart1 vPart2 vForce vAlpha vT vV
  ring

theorem RL_nonneg (hc : P.Check S S') (i : Fin 3) : (0 : ℝ) ≤ ((P.RL S i : ℚ) : ℝ) := by
  have : (0 : ℚ) ≤ P.RL S i := le_min (hc.2.2.2.1 i) (le_max_right _ _)
  exact_mod_cast this

theorem eta_cast : ((etaQ : ℚ) : ℝ) = (eta0 : ℝ) := by norm_num [etaQ, eta0]

theorem alpha_mem (hc : P.Check S S') (hB : BoxAt G S P s) (i : Fin 3) (hpos : 0 < P.RL S i - P.CDH S i) :
    ((P.al S i : ℚ) : ℝ) ≤ vAlpha G i s ∧ vAlpha G i s ≤ P.ah S i := by
  have hcd := cd_mem hB i
  have hRL0 := RL_nonneg hc i
  have hpos' : (0 : ℝ) < ((P.RL S i : ℚ) : ℝ) - ((P.CDH S i : ℚ) : ℝ) := by exact_mod_cast hpos
  have h0 : (0 : ℝ) < eta0 := by norm_num [eta0]
  have hr := hB.r i
  have hd1 : ((P.RL S i : ℚ) : ℝ) - P.CDH S i ≤ rT G i s - 20 * (xA G i s - rT G i s) := by linarith [hcd.2]
  have hd2 : rT G i s - 20 * (xA G i s - rT G i s) ≤ ((P.RH S i : ℚ) : ℝ) - P.CDL S i := by linarith [hcd.1]
  have hp1 : ((P.RL S i : ℚ) : ℝ) * (((P.RL S i : ℚ) : ℝ) - P.CDH S i) ≤
      rT G i s * (rT G i s - 20 * (xA G i s - rT G i s)) :=
    mul_le_mul hr.1 hd1 hpos'.le (hRL0.trans hr.1)
  have hp2 : rT G i s * (rT G i s - 20 * (xA G i s - rT G i s)) ≤
      ((P.RH S i : ℚ) : ℝ) * (((P.RH S i : ℚ) : ℝ) - P.CDL S i) :=
    mul_le_mul hr.2 hd2 (hpos'.le.trans hd1) (hRL0.trans (hr.1.trans hr.2))
  unfold Phase.al Phase.ah vAlpha
  push_cast
  rw [eta_cast]
  constructor <;> nlinarith

theorem force_mem (hg : Good G H) (hc : P.Check S S') (hB : BoxAt G S P s)
    (hs : s ∈ Icc 0 H) (i : Fin 3) (hpos : 0 < P.RL S i - P.CDH S i) :
    ((P.gl S i : ℚ) : ℝ) ≤ vForce G i s ∧ vForce G i s ≤ P.gh S i := by
  have hc' := cross_mem hB i
  have ha := alpha_mem hc hB i hpos
  have hRL0 := RL_nonneg hc i
  have hpos' : (0 : ℝ) < ((P.RL S i : ℚ) : ℝ) - ((P.CDH S i : ℚ) : ℝ) := by exact_mod_cast hpos
  have hal0 : (0 : ℝ) ≤ ((P.al S i : ℚ) : ℝ) := by
    unfold Phase.al; push_cast; rw [eta_cast]
    exact mul_nonneg (mul_nonneg (by norm_num [eta0]) hRL0) hpos'.le
  have hk : ((P.ka + P.crossLo S i : ℚ) : ℝ) ≤ 4000 * G.input s 2 + crossR G i s ∧
      4000 * G.input s 2 + crossR G i s ≤ ((P.ka + P.crossHi S i : ℚ) : ℝ) := by
    simp only [Phase.ka, kaQ]; push_cast; rw [hB.u]
    constructor <;> linarith [hc'.1, hc'.2]
  have he : ((etaQ * P.RL S i : ℚ) : ℝ) ≤ (eta0 : ℝ) * rT G i s ∧ (eta0 : ℝ) * rT G i s ≤ ((etaQ * P.RH S i : ℚ) : ℝ) := by
    have h0 : (0 : ℝ) < eta0 := by norm_num [eta0]
    push_cast; rw [eta_cast]
    constructor <;> nlinarith [(hB.r i).1, (hB.r i).2]
  have hm := prod_mem he hk
  have hξ := abs_le.mp (hg.noise s hs (vc3 i))
  have hαξ : |vAlpha G i s * G.driver s.toNNReal (vc3 i)| ≤ ((P.ah S i : ℚ) : ℝ) * pw := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith [ha.1], ha.2⟩) (hg.noise s hs (vc3 i)) (abs_nonneg _)
      (hal0.trans (ha.1.trans ha.2))
  have := abs_le.mp hαξ
  unfold Phase.gl Phase.gh vForce
  push_cast
  rw [mul_assoc] at hm
  constructor <;> linarith [hm.1, hm.2]

/-- The box facts at every time before `σ` of the phase, from the activity, trace and
value boxes. -/
theorem boxAt_of (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) (hS : BandsAt G S P.a)
    {s : ℝ} (hs : s ∈ Ico (P.a : ℝ) P.b)
    (hv : ∀ j, ((P.VL j : ℚ) : ℝ) < vV G j s ∧ vV G j s < P.VH j) : BoxAt G S P s :=
  ⟨phase_act hg hc hbH hu hS s ⟨hs.1, hs.2.le⟩, phase_trace_box hg hc hbH hu hS s ⟨hs.1, hs.2.le⟩, hv,
    hu s hs 2⟩

theorem vT_continuousOn (i : Fin 3) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ContinuousOn (vT G i) (Icc a b) := by
  have hint := vDrift_integrable (G := G) i ha hab
  have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint |>.mono_set (by rw [uIcc_of_le hab]))
  rw [uIcc_of_le hab] at hp
  refine ((continuousOn_const (c := vT G i a)).add hp).congr fun t ht ↦ ?_
  have := vT_increment (G := G) i ha ht.1
  change vT G i t = vT G i a + ∫ w in a..t, vDrift G i w
  linarith

/-- The Euler carrying of a value up to a time `σ` of the phase. -/
theorem value_euler (hg : Good G H) (hc : P.Check S S') (hbH : (P.b : ℝ) ≤ H)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i) (hS : BandsAt G S P.a)
    (i : Fin 3) {σ : ℝ} (hσ : σ ∈ Icc (P.a : ℝ) P.b)
    (hQ : ∀ s ∈ Ico (P.a : ℝ) σ, ∀ j, ((P.VL j : ℚ) : ℝ) < vV G j s ∧ vV G j s < P.VH j) :
    (S.wl i : ℝ) + ((P.FL S i : ℚ) - P.err S i : ℚ) * (σ - P.a) +
        (etaQ : ℝ) * ((P.vc i : ℝ) * ((rT G i σ ^ 2 - rT G i P.a ^ 2) / 2)) ≤ vT G i σ ∧
      vT G i σ ≤ (S.wh i : ℝ) + ((P.FH S i : ℚ) + P.err S i : ℚ) * (σ - P.a) +
        (etaQ : ℝ) * ((P.vc i : ℝ) * ((rT G i σ ^ 2 - rT G i P.a ^ 2) / 2)) := by
  have ha0 := check_a hc
  have hσ0 : 0 ≤ σ := ha0.trans hσ.1
  have hboxes : ∀ s ∈ Ioo (P.a : ℝ) σ, BoxAt G S P s := fun s hs ↦
    boxAt_of hg hc hbH hu hS ⟨hs.1.le, hs.2.trans_le hσ.2⟩ (hQ s ⟨hs.1.le, hs.2⟩)
  have hinc := vT_increment (G := G) i ha0 hσ.1
  have hDi := vDrift_integrable (G := G) i ha0 hσ.1
  have h2i : IntervalIntegrable (vPart2 G i) volume P.a σ := (vPart2_continuous i).intervalIntegrable _ _
  have h1i : IntervalIntegrable (vPart1 G i) volume P.a σ := by
    have : vPart1 G i = fun s ↦ vDrift G i s - vPart2 G i s := by
      funext s; rw [vDrift_eq hg]; ring
    rw [this]; exact hDi.sub h2i
  have hsplit : ∫ w in (P.a : ℝ)..σ, vDrift G i w =
      (∫ w in (P.a : ℝ)..σ, vPart1 G i w) + ∫ w in (P.a : ℝ)..σ, vPart2 G i w := by
    rw [← intervalIntegral.integral_add h1i h2i]
    apply intervalIntegral.integral_congr; intro w _; exact vDrift_eq hg i w
  -- the Euler part
  have hp1lo : ((P.FL S i : ℚ) : ℝ) * (σ - P.a) ≤ ∫ w in (P.a : ℝ)..σ, vPart1 G i w := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 intervalIntegrable_const h1i
      (fun s hs ↦ (part1_mem (hboxes s hs) i).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
  have hp1hi : ∫ w in (P.a : ℝ)..σ, vPart1 G i w ≤ ((P.FH S i : ℚ) : ℝ) * (σ - P.a) := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 h1i intervalIntegrable_const
      (fun s hs ↦ (part1_mem (hboxes s hs) i).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
  -- the trace-derivative part
  have hrate : G.data.rate () = 20 := by rw [hg.data]; exact five_rate ()
  set rr : ℝ → ℝ := fun w ↦ rT G i w * (20 * (xA G i w - rT G i w))
  have hrrc : Continuous rr := by
    unfold rr rT xA
    have h : ∀ c, Continuous fun w ↦ G.state w c := fun c ↦ (continuous_apply c).comp G.state.continuous
    exact (h _).mul (continuous_const.mul ((h _).sub (h _)))
  have hftc : ∫ w in (P.a : ℝ)..σ, rr w = rT G i σ ^ 2 / 2 - rT G i P.a ^ 2 / 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hσ.1
    · exact (((continuous_apply _).comp G.state.continuous).pow 2 |>.div_const 2).continuousOn
    · intro w hw
      have hd := trace_hasDerivAt G i () (lt_of_le_of_lt ha0 hw.1)
      rw [hrate] at hd
      exact ((hd.pow 2).div_const 2).congr_deriv (by unfold rr rT xA; push_cast; ring)
    · exact hrrc.intervalIntegrable _ _
  have hvcc : Continuous fun w ↦ rr w * (vV G i w - P.vc i) := by
    unfold vV
    exact hrrc.mul (((continuous_apply _).comp G.state.continuous).sub continuous_const)
  have hp2 : ∫ w in (P.a : ℝ)..σ, vPart2 G i w = (eta0 : ℝ) * ((P.vc i : ℝ) * ∫ w in (P.a : ℝ)..σ, rr w) +
      (eta0 : ℝ) * ∫ w in (P.a : ℝ)..σ, rr w * (vV G i w - P.vc i) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr; intro w _
      unfold vPart2 rr; ring
    · exact (continuous_const.mul (continuous_const.mul hrrc)).intervalIntegrable _ _
    · exact (continuous_const.mul hvcc).intervalIntegrable _ _
  set C := ((P.RH S i : ℚ) : ℝ) * P.CDM S i * P.hw i
  have hpt : ∀ s ∈ Ioo (P.a : ℝ) σ, |rr s * (vV G i s - P.vc i)| ≤ C := by
    intro s hs
    have hB := hboxes s hs
    have hcd := cd_mem hB i
    have hr0 : 0 ≤ rT G i s := (G.physical s).2 i ()
    have hrr : |rr s| ≤ ((P.RH S i : ℚ) : ℝ) * P.CDM S i := by
      unfold rr
      rw [abs_mul, abs_of_nonneg hr0]
      have hcdm : |20 * (xA G i s - rT G i s)| ≤ ((P.CDM S i : ℚ) : ℝ) := by
        simp only [Phase.CDM]; push_cast
        rw [abs_le]; constructor
        · have := neg_abs_le ((P.CDL S i : ℚ) : ℝ)
          linarith [hcd.1, le_max_left |((P.CDL S i : ℚ) : ℝ)| |((P.CDH S i : ℚ) : ℝ)|]
        · have := le_abs_self ((P.CDH S i : ℚ) : ℝ)
          linarith [hcd.2, le_max_right |((P.CDL S i : ℚ) : ℝ)| |((P.CDH S i : ℚ) : ℝ)|]
      exact mul_le_mul (hB.r i).2 hcdm (abs_nonneg _) (hr0.trans (hB.r i).2)
    have hv : |vV G i s - P.vc i| ≤ ((P.hw i : ℚ) : ℝ) := by
      have := hB.v i
      simp only [Phase.VL, Phase.VH, Phase.hw, Phase.vc] at this ⊢
      push_cast at this ⊢
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    rw [abs_mul]
    exact mul_le_mul hrr hv (abs_nonneg _) ((abs_nonneg _).trans hrr)
  have hrem : |∫ w in (P.a : ℝ)..σ, rr w * (vV G i w - P.vc i)| ≤ C * (σ - P.a) := by
    rw [abs_le]; constructor
    · have := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ -C) volume (P.a : ℝ) σ)
        (hvcc.intervalIntegrable _ _) (fun s hs ↦ (abs_le.mp (hpt s hs)).1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
    · have := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 (hvcc.intervalIntegrable _ _)
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ C) volume (P.a : ℝ) σ)
        (fun s hs ↦ (abs_le.mp (hpt s hs)).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
  have herr : ((P.err S i : ℚ) : ℝ) = (eta0 : ℝ) * C := by
    simp only [Phase.err, C]; push_cast; rw [eta_cast]; ring
  have hη0 : (0 : ℝ) < eta0 := by norm_num [eta0]
  have hS0 := (hS i).2.2
  have hrem' := abs_le.mp hrem
  have hd : 0 ≤ σ - P.a := sub_nonneg.mpr hσ.1
  rw [eta_cast]
  push_cast
  rw [herr]
  rw [hsplit, hp2, hftc] at hinc
  constructor
  · nlinarith [hrem'.1]
  · nlinarith [hrem'.2]

end
end MindFormal.A705SupportChoices
