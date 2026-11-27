import MindFormal.Run.A908NativePairs.DepartureState
import MindFormal.Run.CompanionNoisePilot.OneSetup
import MindFormal.Equations.CompanionNoisePilot.Calendar
import MindFormal.Tools.CompanionNoisePilot.Bootstrap
import MindFormal.Tools.Corridor
set_option linter.style.header false

/-! 04.12 (9)–(10) on one actual native realization of the completed
identity-response subclass. From the stopped original equations with the
actual zero-only reflection, both writers, both value limbs and the
native focus pulse, the actual state stays within ζ/8 of the comparison
curve z*+ζe^{μt}e through H=log 2/μ whenever every original innovation
stays below b; no box exit occurs, the endpoint is at least 15ζ/8 from
the equilibrium, and the IV and V calendars release at their own pauses. -/

namespace MindFormal.A908NativePairs
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

/-- The comparison curve z̄(t)=z*+ζe^{μt}e. -/
def depBar (e : DepVecState) (μ ζ t : ℝ) : DepVecState := depStar + (ζ * Real.exp (μ * t)) • e

/-- The completed subclass on one global native realization: (D) at (7),
zero world input, Y=O=x+v₊-v₋, α=1/10, ι=ω=1/5, ρ=2/5, θ=7/10. -/
structure DepartureSetup (G : PhysicalGlobalData 1 2 Unit Unit) (m : ℝ) : Prop where
  m_pos : 0 < m
  m_le : m ≤ 1
  data : G.data = depData m
  input : ∀ t, G.input t = 0
  reads : G.reads = pilotReads 1 (1 / 10) (1 / 5) (1 / 5)
  focus_pause : G.pause true = 2 / 5
  action_pause : G.pause false = 7 / 10

/-- The certificate's constants: a positive real eigenvalue μ of the full
derivative J with a real eigenvector e of sup norm one, H=log 2/μ, and
ζ, b as in (9) with L=5, K₂=16, R=1/200. -/
structure DepartureBudget (m μ : ℝ) (e : DepVecState) (ζ b H : ℝ) : Prop where
  μ_pos : 0 < μ
  eigen : depLin m e = μ • e
  unit : ‖e‖ = 1
  horizon : H = Real.log 2 / μ
  ζ_pos : 0 < ζ
  ζ_box : ζ ≤ 1 / 200 / 4
  ζ_tube : ζ ≤ Real.exp (-(5 * H)) / (64 * 16 * H)
  b_nonneg : 0 ≤ b
  b_tube : b ≤ ζ * Real.exp (-(5 * H)) / 16

variable {G : PhysicalGlobalData 1 2 Unit Unit} {m μ ζ b H : ℝ} {e : DepVecState}

theorem DepartureBudget.H_pos (Bd : DepartureBudget m μ e ζ b H) : 0 < H := by
  rw [Bd.horizon]; exact div_pos (Real.log_pos (by norm_num)) Bd.μ_pos

theorem DepartureBudget.exp_H (Bd : DepartureBudget m μ e ζ b H) : Real.exp (μ * H) = 2 := by
  rw [Bd.horizon, mul_div_cancel₀ _ Bd.μ_pos.ne', Real.exp_log (by norm_num)]

theorem DepartureBudget.exp_le (Bd : DepartureBudget m μ e ζ b H) {t : ℝ} (ht : t ≤ H) :
    Real.exp (μ * t) ≤ 2 := by
  rw [← Bd.exp_H]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht Bd.μ_pos.le)

theorem depBar_sub (e : DepVecState) (μ ζ t : ℝ) :
    depBar e μ ζ t - depStar = (ζ * Real.exp (μ * t)) • e := by
  simp [depBar]

theorem depBar_continuous (e : DepVecState) (μ ζ : ℝ) : Continuous (depBar e μ ζ) := by
  unfold depBar; fun_prop

theorem depBar_dist (Bd : DepartureBudget m μ e ζ b H) (t : ℝ) :
    ‖depBar e μ ζ t - depStar‖ = ζ * Real.exp (μ * t) := by
  rw [depBar_sub, norm_smul, Bd.unit, mul_one, Real.norm_eq_abs,
    abs_of_pos (mul_pos Bd.ζ_pos (Real.exp_pos _))]

theorem depBar_near (Bd : DepartureBudget m μ e ζ b H) {t : ℝ} (ht : t ≤ H) :
    ‖depBar e μ ζ t - depStar‖ ≤ 2 * ζ := by
  rw [depBar_dist Bd]
  nlinarith [Bd.exp_le ht, Bd.ζ_pos]

/-- The comparison curve solves the linearized drift: its increment is
the integral of J applied to its displacement, every coordinate. -/
theorem depBar_increment (Bd : DepartureBudget m μ e ζ b H) (c : DepIndex) (t : ℝ) :
    depBar e μ ζ t c - depBar e μ ζ 0 c =
      ∫ s in (0 : ℝ)..t, depLin m (depBar e μ ζ s - depStar) c := by
  have hl (s : ℝ) : depLin m (depBar e μ ζ s - depStar) c =
      ζ * Real.exp (μ * s) * μ * e c := by
    rw [depBar_sub, depLin_smul, Bd.eigen]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hl]
  have hd (s : ℝ) : HasDerivAt (fun s ↦ ζ * Real.exp (μ * s) * e c)
      (ζ * Real.exp (μ * s) * μ * e c) s := by
    have h1 : HasDerivAt (fun s ↦ μ * s) μ s := by
      simpa using (hasDerivAt_id s).const_mul μ
    have h3 := (h1.exp.const_mul ζ).mul_const (e c)
    convert h3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [depBar]

theorem DepartureSetup.focus_guard (S : DepartureSetup G m) (t : ℝ) :
    G.reads.guards true (G.realPath t) 0 =
      min (mindActivity (G.state t) 0 - 1 / 10) (oneScore G t - 1 / 5) := by
  rw [S.reads]; rfl

theorem DepartureSetup.action_guard (S : DepartureSetup G m) (t : ℝ) :
    G.reads.guards false (G.realPath t) 0 = oneScore G t - 1 / 5 := by
  rw [S.reads]; rfl

theorem dep_box_guards {s : DepVecState} (B : DepState s) :
    0 ≤ min (mindActivity s 0 - 1 / 10)
      (mindActivity s 0 + mindValue s 0 0 () - mindValue s 0 1 () - 1 / 5) ∧
    0 ≤ mindActivity s 0 + mindValue s 0 0 () - mindValue s 0 1 () - 1 / 5 := by
  have hx := abs_le.mp B.x
  have h0 := abs_le.mp B.v₀
  have h1 := abs_le.mp B.v₁
  simp only [depX_apply, depV_apply] at hx h0 h1
  refine ⟨le_min ?_ ?_, ?_⟩ <;> simp only [mindActivity, mindValue] <;> linarith

/-- Inside the box on [0,T], the actual IV search releases at every
kρ ≤ T and selects the one content; its half-open pulse is one there. -/
theorem DepartureSetup.focus_calendar (S : DepartureSetup G m) {T : ℝ}
    (hbox : ∀ s ∈ Icc 0 T, DepState (G.state s)) :
    (∀ k : ℕ, (k : ℝ) * (2 / 5) ≤ T →
      ((G.native T true).search k).event = some ((k : ℝ) * (2 / 5), 0)) ∧
    ∀ s ∈ Icc 0 T, G.pulse s = fun _ ↦ 1 := by
  have hq : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ G.reads.guards true (G.realPath t) 0 := by
    intro t ht
    rw [S.focus_guard]
    exact (dep_box_guards (hbox t ht)).1
  have hr : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin 1, j ≠ 0 →
      G.reads.guards true (G.realPath t) j < 0 :=
    fun _ _ j hj ↦ absurd (Subsingleton.elim j 0) hj
  constructor
  · intro k hk
    have := native_calendar_prefix (G.native T true) le_rfl 0 hq hr k
      (by rw [S.focus_pause]; exact hk)
    rw [this, S.focus_pause]
  · intro s hs
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [physicalGlobal_native_focus_field G T s hs 0]
    exact (native_calendar_pulse (G.native T true) le_rfl 0 hq hr hs).1

/-- Inside the box on [0,T], the actual V search releases at every
kθ ≤ T and emits the one content: its own distinct calendar. -/
theorem DepartureSetup.action_calendar (S : DepartureSetup G m) {T : ℝ}
    (hbox : ∀ s ∈ Icc 0 T, DepState (G.state s)) :
    ∀ k : ℕ, (k : ℝ) * (7 / 10) ≤ T →
      ((G.native T false).search k).event = some ((k : ℝ) * (7 / 10), 0) := by
  have hq : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ G.reads.guards false (G.realPath t) 0 := by
    intro t ht
    rw [S.action_guard]
    exact (dep_box_guards (hbox t ht)).2
  have hr : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin 1, j ≠ 0 →
      G.reads.guards false (G.realPath t) j < 0 :=
    fun _ _ j hj ↦ absurd (Subsingleton.elim j 0) hj
  intro k hk
  have := native_calendar_prefix (G.native T false) le_rfl 0 hq hr k
    (by rw [S.action_pause]; exact hk)
  rw [this, S.action_pause]

/-- The original equations on [0,t]: with activity positive throughout,
the zero-floor push is flat and every coordinate is its start plus its
full drift integral plus its original innovation. -/
theorem dep_coordinate (G : PhysicalGlobalData 1 2 Unit Unit) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ s ∈ Icc 0 t, 0 < mindActivity (G.state s) 0) (c : DepIndex) :
    G.state t c = G.state 0 c +
      (∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c) +
        G.driver t.toNNReal c := by
  have he := physicalGlobal_coordinate_equation G t ht c
  have hf := physicalGlobal_reflection_field G 0
  have hp : G.realPush t 0 = 0 := by
    rw [← hf.2.2.2 0 t le_rfl ht hpos, hf.1]
  rw [he]
  rcases c with _ | i | _
  · simp
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [hp]
  · simp

/-- (10) before the bootstrap: if the run stays within ζ/4 of the
comparison curve on [0,t], the integral inequality of the Grönwall
step holds at t, with the original-innovation bill b. -/
theorem dep_integral_ineq (S : DepartureSetup G m) (Bd : DepartureBudget m μ e ζ b H)
    (hstart : G.state 0 = depBar e μ ζ 0)
    (hnoise : ∀ t ∈ Icc 0 H, ∀ c, |G.driver t.toNNReal c| ≤ b) {t : ℝ} (ht : t ∈ Icc 0 H)
    (hprev : ∀ s ∈ Icc 0 t, ‖G.state s - depBar e μ ζ s‖ ≤ ζ / 4) :
    ‖G.state t - depBar e μ ζ t‖ ≤ (b + 4 * 16 * ζ ^ 2 * H) +
      5 * ∫ s in (0 : ℝ)..t, ‖G.state s - depBar e μ ζ s‖ := by
  have hm := S.m_pos
  have hζ := Bd.ζ_pos
  set φ : ℝ → ℝ := fun s ↦ ‖G.state s - depBar e μ ζ s‖ with hφ
  have hφc : Continuous φ := (G.state.continuous.sub (depBar_continuous e μ ζ)).norm
  have hnear (s : ℝ) (hs : s ∈ Icc 0 t) : ‖G.state s - depStar‖ ≤ 1 / 200 := by
    have h1 := hprev s hs
    have h2 := depBar_near Bd (hs.2.trans ht.2)
    have := norm_sub_le_norm_sub_add_norm_sub (G.state s) (depBar e μ ζ s) depStar
    have := Bd.ζ_box
    linarith
  have hbox (s : ℝ) (hs : s ∈ Icc 0 t) : DepState (G.state s) := depState_of_near (hnear s hs)
  have hbarbox (s : ℝ) (hs : s ∈ Icc 0 t) : DepState (depBar e μ ζ s) := by
    apply depState_of_near
    have := depBar_near Bd (hs.2.trans ht.2)
    have := Bd.ζ_box
    linarith
  have hpulse := (S.focus_calendar hbox).2
  have hpos (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < mindActivity (G.state s) 0 := by
    have := abs_le.mp (hbox s hs).x
    simp only [depX_apply] at this
    simp only [mindActivity]; linarith
  -- pointwise drift comparison
  have hpt (c : DepIndex) (s : ℝ) (hs : s ∈ Icc 0 t) :
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c -
          depLin m (depBar e μ ζ s - depStar) c| ≤ 5 * φ s + 4 * 16 * ζ ^ 2 := by
    rw [S.data, S.input s, hpulse s hs, dep_assembled_eq m (hbox s hs)]
    have hsplit : depFull m (G.state s) - depLin m (depBar e μ ζ s - depStar) =
        (depFull m (G.state s) - depFull m (depBar e μ ζ s)) +
          (depFull m (depStar + (depBar e μ ζ s - depStar)) -
            depLin m (depBar e μ ζ s - depStar)) := by
      simp only [add_sub_cancel]; abel
    have hl := depFull_lip hm S.m_le (hbox s hs) (hbarbox s hs)
    have hd := depBar_near Bd (hs.2.trans ht.2)
    have htay := depFull_taylor hm S.m_le (h := depBar e μ ζ s - depStar)
      (by have := Bd.ζ_box; linarith)
    have hsq : ‖depBar e μ ζ s - depStar‖ ^ 2 ≤ (2 * ζ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hc := dep_coord_le (depFull m (G.state s) - depLin m (depBar e μ ζ s - depStar)) c
    rw [hsplit] at hc
    have htri := norm_add_le (depFull m (G.state s) - depFull m (depBar e μ ζ s))
      (depFull m (depStar + (depBar e μ ζ s - depStar)) - depLin m (depBar e μ ζ s - depStar))
    rw [← hsplit] at hc
    simp only [Pi.sub_apply] at hc
    have : ‖depFull m (G.state s) - depLin m (depBar e μ ζ s - depStar)‖ ≤
        5 * φ s + 4 * 16 * ζ ^ 2 := by
      rw [hsplit]; nlinarith
    linarith
  have hΛc (c : DepIndex) : Continuous (fun s ↦ depLin m (depBar e μ ζ s - depStar) c) := by
    have hl (s : ℝ) : depLin m (depBar e μ ζ s - depStar) c =
        ζ * Real.exp (μ * s) * μ * e c := by
      rw [depBar_sub, depLin_smul, Bd.eigen]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hl]; fun_prop
  have hcoord (c : DepIndex) : |G.state t c - depBar e μ ζ t c| ≤
      (b + 4 * 16 * ζ ^ 2 * H) + 5 * ∫ s in (0 : ℝ)..t, φ s := by
    have heq := dep_coordinate G ht.1 hpos c
    have hbar := depBar_increment Bd c t
    have hD := physicalGlobal_drift_coordinate_integrable G c le_rfl ht.1
    have hΛ : IntervalIntegrable (fun s ↦ depLin m (depBar e μ ζ s - depStar) c) volume 0 t :=
      (hΛc c).intervalIntegrable _ _
    have hdiff : G.state t c - depBar e μ ζ t c =
        (∫ s in (0 : ℝ)..t, (assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c -
          depLin m (depBar e μ ζ s - depStar) c)) + G.driver t.toNNReal c := by
      rw [intervalIntegral.integral_sub hD hΛ, heq, hstart]
      linarith
    have hint : |∫ s in (0 : ℝ)..t, (assembledDrift G.data (G.input s) (G.pulse s)
        (G.state s) c - depLin m (depBar e μ ζ s - depStar) c)| ≤
        ∫ s in (0 : ℝ)..t, (5 * φ s + 4 * 16 * ζ ^ 2) := by
      have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.1
        (f := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c -
          depLin m (depBar e μ ζ s - depStar) c)
        (g := fun s ↦ 5 * φ s + 4 * 16 * ζ ^ 2)
        (Filter.Eventually.of_forall fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hpt c s ⟨hs.1.le, hs.2⟩)
        (by apply Continuous.intervalIntegrable; fun_prop)
      simpa [Real.norm_eq_abs] using this
    have hcomp : ∫ s in (0 : ℝ)..t, (5 * φ s + 4 * 16 * ζ ^ 2) =
        5 * (∫ s in (0 : ℝ)..t, φ s) + 4 * 16 * ζ ^ 2 * t := by
      rw [intervalIntegral.integral_add (hφc.intervalIntegrable _ _ |>.const_mul 5)
        (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp; ring
    have hn := hnoise t ht c
    rw [hdiff]
    have := abs_add_le (∫ s in (0 : ℝ)..t, (assembledDrift G.data (G.input s) (G.pulse s)
        (G.state s) c - depLin m (depBar e μ ζ s - depStar) c)) (G.driver t.toNNReal c)
    have ht2 : 4 * 16 * ζ ^ 2 * t ≤ 4 * 16 * ζ ^ 2 * H :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    linarith
  have hφ0 : 0 ≤ ∫ s in (0 : ℝ)..t, φ s :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ ↦ norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (by have := Bd.b_nonneg; have := Bd.H_pos.le; positivity)
    (mul_nonneg (by norm_num) hφ0))]
  intro c
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact hcoord c

/-- (10): the tube. Every original innovation below b through H keeps the
actual state within ζ/8 of z*+ζe^{μt}e on [0,H]. -/
theorem dep_tube (S : DepartureSetup G m) (Bd : DepartureBudget m μ e ζ b H)
    (hstart : G.state 0 = depBar e μ ζ 0)
    (hnoise : ∀ t ∈ Icc 0 H, ∀ c, |G.driver t.toNNReal c| ≤ b) :
    ∀ t ∈ Icc 0 H, ‖G.state t - depBar e μ ζ t‖ ≤ ζ / 8 := by
  set φ : ℝ → ℝ := fun s ↦ ‖G.state s - depBar e μ ζ s‖ with hφ
  have hφc : Continuous φ := (G.state.continuous.sub (depBar_continuous e μ ζ)).norm
  have hA : 0 ≤ b + 4 * 16 * ζ ^ 2 * H := by
    have := Bd.b_nonneg; have := Bd.H_pos; positivity
  have improve : ∀ t ∈ Icc 0 H, (∀ s ∈ Icc 0 t, φ s ≤ ζ / 4) → φ t ≤ ζ / 8 := by
    intro t ht hprev
    have hineq : ∀ t' ∈ Icc 0 t, φ t' ≤ (b + 4 * 16 * ζ ^ 2 * H) + 5 * ∫ s in (0 : ℝ)..t', φ s :=
      fun t' ht' ↦ dep_integral_ineq S Bd hstart hnoise ⟨ht'.1, ht'.2.trans ht.2⟩
        (fun s hs ↦ hprev s ⟨hs.1, hs.2.trans ht'.2⟩)
    have hg := pathwise_integral_gronwall hA (by norm_num : (0 : ℝ) ≤ 5) φ hφc
      (fun _ _ ↦ norm_nonneg _) hineq t ⟨ht.1, le_rfl⟩
    have hbud := dep_gronwall_budget Bd.H_pos Bd.ζ_pos Bd.ζ_tube Bd.b_tube
    have he : Real.exp (5 * t) ≤ Real.exp (5 * H) := Real.exp_le_exp.mpr (by linarith [ht.2])
    calc φ t ≤ (b + 4 * 16 * ζ ^ 2 * H) * Real.exp (5 * t) := hg
      _ ≤ (b + 4 * 16 * ζ ^ 2 * H) * Real.exp (5 * H) := mul_le_mul_of_nonneg_left he hA
      _ ≤ ζ / 8 := hbud
  have hζ := Bd.ζ_pos
  have hlt := strict_bootstrap φ hφc.continuousOn
    (by simp only [hφ, hstart, sub_self, norm_zero]; linarith)
    (fun t ht hprev ↦ (improve t ht hprev).trans_lt (by linarith))
  exact fun t ht ↦ improve t ht (fun s hs ↦ (hlt s ⟨hs.1, hs.2.trans ht.2⟩).le)

/-- The whole pathwise departure certificate on one realization. -/
theorem dep_certificate (S : DepartureSetup G m) (Bd : DepartureBudget m μ e ζ b H)
    (hstart : G.state 0 = depBar e μ ζ 0)
    (hnoise : ∀ t ∈ Icc 0 H, ∀ c, |G.driver t.toNNReal c| ≤ b) :
    (∀ t ∈ Icc 0 H, ‖G.state t - depBar e μ ζ t‖ ≤ ζ / 8) ∧
    (∀ t ∈ Icc 0 H, ‖G.state t - depStar‖ ≤ 17 / 8 * ζ ∧ DepState (G.state t) ∧
      G.pulse t = (fun _ ↦ 1) ∧ 0 < mindActivity (G.state t) 0) ∧
    15 / 8 * ζ ≤ ‖G.state H - depStar‖ ∧
    (∀ k : ℕ, (k : ℝ) * (2 / 5) ≤ H →
      ((G.native H true).search k).event = some ((k : ℝ) * (2 / 5), 0)) ∧
    (∀ k : ℕ, (k : ℝ) * (7 / 10) ≤ H →
      ((G.native H false).search k).event = some ((k : ℝ) * (7 / 10), 0)) := by
  have hm := S.m_pos
  have htube := dep_tube S Bd hstart hnoise
  have hnear (t : ℝ) (ht : t ∈ Icc 0 H) : ‖G.state t - depStar‖ ≤ 17 / 8 * ζ := by
    have := norm_sub_le_norm_sub_add_norm_sub (G.state t) (depBar e μ ζ t) depStar
    have := htube t ht
    have := depBar_near Bd ht.2
    linarith
  have hbox (t : ℝ) (ht : t ∈ Icc 0 H) : DepState (G.state t) := by
    apply depState_of_near
    have := hnear t ht; have := Bd.ζ_box; nlinarith [Bd.ζ_pos]
  have hpulse := (S.focus_calendar hbox).2
  refine ⟨htube, fun t ht ↦ ⟨hnear t ht, hbox t ht, hpulse t ht, ?_⟩, ?_,
    (S.focus_calendar hbox).1, S.action_calendar hbox⟩
  · have := abs_le.mp (hbox t ht).x
    simp only [depX_apply] at this
    simp only [mindActivity]; linarith
  · have hH : H ∈ Icc 0 H := ⟨Bd.H_pos.le, le_rfl⟩
    have h1 := htube H hH
    have h2 : ‖depBar e μ ζ H - depStar‖ = 2 * ζ := by
      rw [depBar_dist Bd, Bd.exp_H]; ring
    have := norm_sub_le_norm_sub_add_norm_sub (depBar e μ ζ H) (G.state H) depStar
    rw [norm_sub_rev] at h1
    linarith

end
end MindFormal.A908NativePairs
