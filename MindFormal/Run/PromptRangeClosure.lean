import MindFormal.Run.OwnBox
import MindFormal.Run.ConditionalRowBudget
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The existing box closure on a bounded prefix of the own run. -/
theorem prefix_box (E : StateExperiment Ω N n T Λ J) {Ht : ℝ≥0}
    (B : OwnBox E Ht) {ω : Ω} (hgood : E.own.data.toPhysicalNoiseData.Good ω)
    (hstream : ω ∈ B.stream) {u : ℝ≥0} (huH : u ≤ Ht)
    (hP : ∀ s ≤ u, ∀ c, |(E.supportHistory ω).driver s c| ≤ B.allowance c) :
    ∀ t ∈ Icc (0 : ℝ) u,
      InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t) := by
  let G := E.supportHistory ω
  have hs0 := B.start_mem ω hstream
  have hzero : G.state 0=(E.start.state ω).val := physicalGlobal_state_zero G
  have hb := G.box_closure (H := Ht) (t1 := u) (by exact_mod_cast huH)
    B.trace_cap (by rw [hzero]; exact B.trace_start _ hs0) B.rate_cap
    B.KW_nonneg B.Kv_nonneg
    (fun s hs ↦ B.input_mem hgood hstream ⟨hs.1,hs.2.trans (by exact_mod_cast huH)⟩)
    (by rw [hzero]; exact B.relation_cap _ hs0)
    (by rw [hzero]; exact B.value_cap _ hs0)
    (fun s hs i ↦ (hP s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) _).trans (B.allowance_x i))
    (fun s hs i j ↦ (hP s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) _).trans (B.allowance_W i j))
    (fun s hs i b l ↦ (hP s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) _).trans (B.allowance_v i b l))
    B.close_W B.close_v (by rw [hzero]; exact B.close_x _ hs0)
  intro t ht
  rw [hzero] at hb
  exact (hb t ht).1

/-- Closing FR6's range removes the future stop. The past driver is
bounded up to the actual prompt; only increments of the stopped original
driver are bounded afterwards. All writes, values, traces and native
pulses keep running. The box and its state-range containment are primitive
coefficient and margin checks. -/
theorem prompt_range_closure (E : StateExperiment Ω N n T Λ J)
    {Ht : ℝ≥0} (B : OwnBox E Ht) {K : Type*} [Fintype K]
    {Φ : MindState (Fin N) n T Λ → K → ℝ} (hΦ : Continuous Φ) (R : ℝ≥0)
    {ω : Ω} (hgood : E.own.data.toPhysicalNoiseData.Good ω) (hstream : ω ∈ B.stream)
    (p h : ℝ≥0) (hpH : p+h ≤ Ht) (hHt : Ht ≤ E.horizon)
    {τ : Ω → WithTop ℝ≥0} (hp : τ ω=p)
    (past future : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hallow : ∀ c, past c+future c < B.allowance c)
    (hpre : ∀ s ≤ p, ∀ c, |(E.supportHistory ω).driver s c| ≤ past c)
    (hpost : ∀ s ≤ E.horizon, ∀ c,
      |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c)
          (E.ownRangeExit Φ R)) (fun ω ↦ τ ω+h) s ω-
        stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c)
          (E.ownRangeExit Φ R)) τ s ω| < future c)
    (hinside : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ‖Φ s‖ < R) :
    (p+h : WithTop ℝ≥0) < E.ownRangeExit Φ R ω ∧
      (∀ t ∈ Icc (0 : ℝ) (p+h : ℝ≥0),
        InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv
          ((E.supportHistory ω).state t)) ∧
      ∀ s ∈ Icc p (p+h), ∀ c,
        |(E.supportHistory ω).driver s c-(E.supportHistory ω).driver p c| < future c := by
  let G := E.supportHistory ω
  have hs0 := B.start_mem ω hstream
  have hzero : G.state 0=(E.start.state ω).val := physicalGlobal_state_zero G
  have hfuture0 (c) : 0 < future c := by
    have hh := hpost 0 (bot_le) c
    rw [stoppedProcess_eq_of_le (τ := fun ω ↦ τ ω+(h : WithTop ℝ≥0)) (ω := ω)
        (show (0 : WithTop ℝ≥0) ≤ τ ω+h by rw [hp]; positivity),
      stoppedProcess_eq_of_le (τ := τ) (ω := ω)
        (show (0 : WithTop ℝ≥0) ≤ τ ω by rw [hp]; positivity)] at hh
    simpa only [sub_self,abs_zero] using hh
  let P : ℝ≥0 → Prop := fun u ↦ ∀ s ≤ u, ∀ c, |G.driver s c| ≤ B.allowance c
  have hbox (u : ℝ≥0) (hu : u ≤ p+h) (hP : P u) :
      ∀ t ∈ Icc (0 : ℝ) u,
        InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv (G.state t) := by
    exact E.prefix_box B hgood hstream (hu.trans hpH) hP
  have hexit (u : ℝ≥0) (hu : u ≤ p+h) (hP : P u) :
      (u : WithTop ℝ≥0) < E.ownRangeExit Φ R ω := by
    apply lt_of_not_ge
    intro he
    obtain ⟨s,hs,hn⟩ := (exitTime_le_iff
      (Z := fun t ω ↦ Φ ((E.supportHistory ω).path t).val) (ω := ω)
      (hΦ.comp (continuous_subtype_val.comp G.path.continuous)) u).mp he
    have hb := hbox u hu hP s ⟨s.coe_nonneg,by exact_mod_cast hs⟩
    have hi := hinside _ hs0 _ hb
    change R ≤ ‖Φ (G.path s).val‖ at hn
    have hstate : G.state (s : ℝ)=(G.path s).val := by
      change (G.path (s : ℝ).toNNReal).val=_
      rw [Real.toNNReal_coe]
    rw [hstate] at hi
    exact (not_lt_of_ge hn) hi
  have hinc (u : ℝ≥0) (hu : u ≤ p+h) (hP : P u)
      (s : ℝ≥0) (hs : s ≤ u) (hps : p ≤ s) (c) :
      |G.driver s c-G.driver p c| < future c := by
    have hσ := hexit u hu hP
    have hsσ : (s : WithTop ℝ≥0) ≤ E.ownRangeExit Φ R ω :=
      (WithTop.coe_le_coe.mpr hs).trans hσ.le
    have hpσ : (p : WithTop ℝ≥0) ≤ E.ownRangeExit Φ R ω :=
      (WithTop.coe_le_coe.mpr hps).trans hsσ
    have hh := hpost s (hs.trans (hu.trans (hpH.trans hHt))) c
    rw [stoppedProcess_eq_of_le (τ := fun ω ↦ τ ω+(h : WithTop ℝ≥0)) (ω := ω)
        (show (s : WithTop ℝ≥0) ≤ τ ω+h by
        rw [hp,← WithTop.coe_add]; exact_mod_cast hs.trans hu),
      stoppedProcess_eq_of_ge (τ := τ) (ω := ω)
        (show τ ω ≤ (s : WithTop ℝ≥0) by rw [hp]; exact_mod_cast hps),
      hp] at hh
    change |stoppedProcess (fun t ω ↦ E.ownPath t ω c) (E.ownRangeExit Φ R) s ω-
      stoppedProcess (fun t ω ↦ E.ownPath t ω c) (E.ownRangeExit Φ R) p ω| < future c at hh
    rw [stoppedProcess_eq_of_le hsσ,stoppedProcess_eq_of_le hpσ,
      ← E.own_driver_eq hgood,← E.own_driver_eq hgood] at hh
    exact hh
  have hstrict (u : ℝ≥0) (hu : u ≤ p+h) (hP : P u) :
      ∀ s ≤ u, ∀ c, |G.driver s c| < B.allowance c := by
    intro s hs c
    by_cases hsp : s ≤ p
    · exact (hpre s hsp c).trans_lt (by linarith [hallow c,hfuture0 c])
    · have hh := hinc u hu hP s hs (le_of_not_ge hsp) c
      have hsum := abs_add_le (G.driver s c-G.driver p c) (G.driver p c)
      have hpr := hpre p le_rfl c
      simp only [sub_add_cancel] at hsum
      linarith [hallow c]
  have hP : P (p+h) := by
    have hb := continuous_prefix_barrier (fun s c ↦ |G.driver s c|) B.allowance
      (fun c ↦ ((continuous_apply c).comp G.driver.continuous).abs)
      (fun c ↦ by rw [G.driver_zero]; exact abs_zero.le.trans (B.allowance_pos c).le) hstrict
    exact fun s hs c ↦ (hb s hs c).le
  exact ⟨hexit _ le_rfl hP,hbox _ le_rfl hP,fun s hs c ↦ hinc _ le_rfl hP s hs.2 hs.1 c⟩

end
end MindFormal.StateExperiment
