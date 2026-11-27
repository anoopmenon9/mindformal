import MindFormal.Run.PendingBox
import MindFormal.Equations.ComparisonLoad
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def pendingReference (E : StateExperiment Ω N n T Λ J)
    (start : Fin N → ℝ) (Z : ℝ → Fin N → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  expConv E.mind.activity.ν (start i)
    (fun s ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (Z s) i) t

def pendingActivityBill (E : StateExperiment Ω N n T Λ J)
    (startError : Fin N → ℝ) (Z d : ℝ → Fin N → ℝ)
    (allowance : CoordinateIndex (Fin N) n T Λ → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  Real.exp (-E.mind.activity.ν*t)*startError i+
    E.mind.activity.ν*(∫ s in (0:ℝ)..t, Real.exp (-E.mind.activity.ν*(t-s))*
      comparisonTargetError E.mind.activity.σ (Z s) (d s) i)+
    2*allowance (.inr (.inl i))

def pendingScoreBill (E : StateExperiment Ω N n T Λ J)
    (startError : Fin N → ℝ) (Z d : ℝ → Fin N → ℝ)
    (allowance : CoordinateIndex (Fin N) n T Λ → ℝ)
    (valueError : Fin N → Fin n → T → ℝ) (Kv : ℝ)
    (Lx : Fin N → ℝ) (Lv : Fin N → Fin n → T → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  Lx i*pendingActivityBill E startError Z d allowance i t+
    ∑ b, ∑ a, Lv i b a*(valueError i b a+Kv*t+allowance (.inr (.inr (.inl (i,b,a)))))

/-- The activity-only part of the full-pool prefix comparison. The
box and its driver estimate are established by the caller's own-noise theorem. -/
theorem pending_activity_on_box
    (ω : Ω)
    (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0)
    (stop : Ω → ℝ≥0)
    (hstop : ∀ ω, stop ω ≤ H)
    (X Xr rw rv : ℝ)
    (allowance : CoordinateIndex (Fin N) n T Λ → ℝ)
    (start startError : Fin N → ℝ)
    (initial : ∀ i,
      |mindActivity (E.start.state ω).val i-start i| ≤ startError i)
    (Z d : ℝ → Fin N → ℝ)
    (hZ : ∀ t ∈ Icc (0:ℝ) H, ∀ i, 0 ≤ Z t i)
    (reference_integrable : ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (Z t) i) volume 0 H)
    (error_integrable : ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError E.mind.activity.σ (Z t) (d t) i) volume 0 H)
    (support : ∀ t ∈ Icc (0:ℝ) (stop ω),
      ∀ s, InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs E.mind.drift ((E.supportHistory ω).input t) q s i-Z t i| ≤ d t i)
    (box : ∀ t ∈ Icc (0:ℝ) (stop ω),
      InCorridorBox (E.start.state ω).val X Xr rw rv ((E.supportHistory ω).state t) ∧
      ∀ c, |((E.supportHistory ω).driver t.toNNReal) c| ≤ allowance c)
    : ∀ t ∈ Icc (0:ℝ) (stop ω), ∀ i,
      |(E.supportHistory ω).x t i-pendingReference E start Z i t| ≤
        pendingActivityBill E startError Z d allowance i t := by
  let G := E.supportHistory ω
  have htH {t : ℝ} (ht : t ∈ Icc (0:ℝ) (stop ω)) : t ∈ Icc (0:ℝ) H :=
    ⟨ht.1,ht.2.trans (by exact_mod_cast hstop ω)⟩
  have activity (t : ℝ) (ht : t ∈ Icc (0:ℝ) (stop ω)) (i : Fin N) :
      |G.x t i-pendingReference E start Z i t| ≤ pendingActivityBill E startError Z d allowance i t := by
    have hint (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 H) : IntervalIntegrable f volume 0 t :=
      hf.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le H.coe_nonneg]; exact Icc_subset_Icc le_rfl (htH ht).2)
    have hc := pending_convolution_error (x0 := G.x 0 i) (start := start i) (error0 := startError i) E.mind.activity.ν_pos ht.1 (G.target i)
      (fun s ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (Z s) i)
      (fun s ↦ comparisonTargetError E.mind.activity.σ (Z s) (d s) i)
      (G.target_integrable i ht.1) (hint _ (reference_integrable i)) (hint _ (error_integrable i))
      (by change |mindActivity (G.state 0) i-start i| ≤ startError i; rw [physicalGlobal_state_zero]; exact initial i)
      (by
        intro s hst
        have hsS : s ∈ Icc (0:ℝ) (stop ω) := ⟨hst.1,hst.2.trans ht.2⟩
        exact comparison_target_bound E.mind.activity.σ_pos _ (Z s) (d s)
          (fun _ ↦ G.data.transform.nonneg _) (hZ s (htH hsS))
          (support s hsS _ (box s hsS).1 _ (G.pulse_mem s)) i)
    have hn := G.activity_near_targetConv i (t1 := t)
      (fun s hst ↦ (box s ⟨hst.1,hst.2.trans ht.2⟩).2 (.inr (.inl i))) t ⟨ht.1,le_rfl⟩
    change |G.targetConv i t-pendingReference E start Z i t| ≤ _ at hc
    change |G.x t i-G.targetConv i t| ≤ _ at hn
    exact (abs_sub_le (G.x t i) (G.targetConv i t) (pendingReference E start Z i t)).trans
      ((add_le_add hn hc).trans_eq (by unfold pendingActivityBill; ring))
  exact activity

/-- Pathwise comparison from a previously derived own box. This is the
single comparison proof used by pending and full-report-prefix applications. -/
theorem pending_score_on_box
    (ω : Ω)
    (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0)
    (stop : Ω → ℝ≥0)
    (hstop : ∀ ω, stop ω ≤ H)
    (X Xr rw rv Kv : ℝ)
    (allowance : CoordinateIndex (Fin N) n T Λ → ℝ)
    (value : ∀ t ∈ Icc (0 : ℝ) (stop ω), ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ Kv)
    (start startError : Fin N → ℝ)
    (initial : ∀ i,
      |mindActivity (E.start.state ω).val i-start i| ≤ startError i)
    (Z d : ℝ → Fin N → ℝ)
    (hZ : ∀ t ∈ Icc (0:ℝ) H, ∀ i, 0 ≤ Z t i)
    (reference_integrable : ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (Z t) i) volume 0 H)
    (error_integrable : ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError E.mind.activity.σ (Z t) (d t) i) volume 0 H)
    (support : ∀ t ∈ Icc (0:ℝ) (stop ω),
      ∀ s, InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs E.mind.drift ((E.supportHistory ω).input t) q s i-Z t i| ≤ d t i)
    (vstart valueError : Fin N → Fin n → T → ℝ)
    (initial_value : ∀ i b a,
      |mindValue (E.start.state ω).val i b a-vstart i b a| ≤ valueError i b a)
    (Lx : Fin N → ℝ)
    (Lv : Fin N → Fin n → T → ℝ)
    (hLx : ∀ i, 0 ≤ Lx i)
    (hLv : ∀ i b a, 0 ≤ Lv i b a)
    (score : ℝ → Fin N → ℝ)
    (read : ∀ t ∈ Icc (0:ℝ) (stop ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val → ∀ i,
      |E.mind.reads.output (physicalReadState i s)-score t i| ≤
        Lx i*|mindActivity s.val i-pendingReference E start Z i t|+
          ∑ b, ∑ a, Lv i b a*|mindValue s.val i b a-vstart i b a|)
    (box : ∀ t ∈ Icc (0:ℝ) (stop ω),
      InCorridorBox (E.start.state ω).val X Xr rw rv ((E.supportHistory ω).state t) ∧
      ∀ c, |((E.supportHistory ω).driver t.toNNReal) c| ≤ allowance c) :
    (∀ t ∈ Icc (0:ℝ) (stop ω), ∀ i,
      |(E.supportHistory ω).x t i-pendingReference E start Z i t| ≤
        pendingActivityBill E startError Z d allowance i t) ∧
    (∀ t ∈ Icc (0:ℝ) (stop ω), ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i-score t i| ≤
        pendingScoreBill E startError Z d allowance valueError Kv Lx Lv i t) := by
  let G := E.supportHistory ω
  have htH {t : ℝ} (ht : t ∈ Icc (0:ℝ) (stop ω)) : t ∈ Icc (0:ℝ) H :=
    ⟨ht.1,ht.2.trans (by exact_mod_cast hstop ω)⟩
  have activity := pending_activity_on_box ω E H stop hstop X Xr rw rv allowance start startError initial Z d hZ reference_integrable error_integrable support box
  have value_bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) (stop ω)) (i : Fin N) (b : Fin n) (a : T) :
      |G.v t i b a-vstart i b a| ≤ valueError i b a+Kv*t+allowance (.inr (.inr (.inl (i,b,a)))) := by
    have hv := G.coord_bound (.inr (.inr (.inl (i,b,a)))) rfl ht.1 (K := Kv)
      (by
        intro s hst
        have hsS : s ∈ Icc (0:ℝ) (stop ω) := ⟨hst.1.le,hst.2.le.trans ht.2⟩
        exact value s hsS _ (box s hsS).1 _ (G.pulse_mem s) i b a)
    rw [physicalGlobal_state_zero] at hv
    change |G.v t i b a-mindValue (E.start.state ω).val i b a| ≤ _ at hv
    have he := initial_value i b a
    have hn := (box t ht).2 (.inr (.inr (.inl (i,b,a))))
    exact (abs_sub_le (G.v t i b a) (mindValue (E.start.state ω).val i b a) (vstart i b a)).trans (by linarith)
  have scores (t : ℝ) (ht : t ∈ Icc (0:ℝ) (stop ω)) (i : Fin N) :
      |G.reads.scores false (G.realPath t) i-score t i| ≤
        pendingScoreBill E startError Z d allowance valueError Kv Lx Lv i t := by
    apply (read t ht (G.realPath t) (box t ht).1 i).trans
    apply add_le_add (mul_le_mul_of_nonneg_left (activity t ht i) (hLx i))
    apply Finset.sum_le_sum
    intro b _
    exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (value_bound t ht i b a) (hLv i b a)
  exact ⟨activity,scores⟩

/-- Complete-pool comparison on a path-dependent prefix, with all value
coordinates charged at their integrated writer bounds. No trajectory enclosure
or native choice is supplied; the event follows from primitive coefficients. -/
theorem pending_score_transfer
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    (stop : Ω → ℝ≥0) (hstop : ∀ ω, stop ω ≤ H)
    (stream : Set Ω) (hstream : MeasurableSet stream) (failure : ℝ)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (X Xr rw rv KW Kv bx bW bv lam : ℝ)
    (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, 0 < allowance c)
    (hax : ∀ i, allowance (.inr (.inl i)) ≤ bx)
    (haW : ∀ i j, allowance (.inl (i,j)) ≤ bW)
    (hav : ∀ i b a, allowance (.inr (.inr (.inl (i,b,a)))) ≤ bv)
    (htrace : X ≤ Xr)
    (htrace0 : ∀ ω ∈ stream, ∀ i l, mindTrace (E.start.state ω).val i l ≤ Xr)
    (hrate : ∀ l, E.mind.drift.rate l ≤ lam) (hKW : 0 ≤ KW) (hKv : 0 ≤ Kv)
    (relation : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) (stop ω), ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s (.inl (i,j))| ≤ KW)
    (value : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) (stop ω), ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ Kv)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) (stop ω), ∀ s,
      PhysicalMindState s → InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,q) c j)^2 ≤ loading c^2)
    (hcloseW : KW*H+bW < rw) (hclosev : Kv*H+bv < rv)
    (hclosex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X)
    (start startError : Fin N → ℝ)
    (initial : ∀ ω ∈ stream, ∀ i,
      |mindActivity (E.start.state ω).val i-start i| ≤ startError i)
    (Z d : ℝ → Fin N → ℝ) (hZ : ∀ t ∈ Icc (0:ℝ) H, ∀ i, 0 ≤ Z t i)
    (reference_integrable : ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (Z t) i) volume 0 H)
    (error_integrable : ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError E.mind.activity.σ (Z t) (d t) i) volume 0 H)
    (support : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) (stop ω),
      ∀ s, InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs E.mind.drift ((E.supportHistory ω).input t) q s i-Z t i| ≤ d t i)
    (vstart valueError : Fin N → Fin n → T → ℝ)
    (initial_value : ∀ ω ∈ stream, ∀ i b a,
      |mindValue (E.start.state ω).val i b a-vstart i b a| ≤ valueError i b a)
    (Lx : Fin N → ℝ) (Lv : Fin N → Fin n → T → ℝ)
    (hLx : ∀ i, 0 ≤ Lx i) (hLv : ∀ i b a, 0 ≤ Lv i b a)
    (score : ℝ → Fin N → ℝ)
    (read : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) (stop ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val → ∀ i,
      |E.mind.reads.output (physicalReadState i s)-score t i| ≤
        Lx i*|mindActivity s.val i-pendingReference E start Z i t|+
          ∑ b, ∑ a, Lv i b a*|mindValue s.val i b a-vstart i b a|) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc (0:ℝ) (stop ω), ∀ i,
          |(E.supportHistory ω).x t i-pendingReference E start Z i t| ≤
            pendingActivityBill E startError Z d allowance i t) ∧
        (∀ t ∈ Icc (0:ℝ) (stop ω), ∀ i,
          |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i-score t i| ≤
            pendingScoreBill E startError Z d allowance valueError Kv Lx Lv i t) := by
  obtain ⟨good,hm,hs,hp,box⟩ := pending_box E H hH stop hstop stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex
  refine ⟨good,hm,hs,hp,?_⟩
  intro ω hω
  exact pending_score_on_box ω E H stop hstop X Xr rw rv Kv allowance (value ω (hs hω)) start startError (initial ω (hs hω)) Z d hZ reference_integrable error_integrable (support ω (hs hω)) vstart valueError (initial_value ω (hs hω)) Lx Lv hLx hLv score (read ω (hs hω)) (box ω hω)

end
end MindFormal
