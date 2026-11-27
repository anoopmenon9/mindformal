import MindFormal.Example.PageRun
import MindFormal.Example.PageRoleBounds
import MindFormal.Example.PageBankNoise
import MindFormal.Run.A595Carried.Trace
import MindFormal.Run.RestartedActivity
import MindFormal.Run.OwnCorridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- An arbitrary finite entering physical state; every future coordinate
and both clocks are constructed by the original native solver. -/
def enteredExperiment (P : Parameters N) (B : EquationGround Ω (Coord N))
    (hB : CompletedEquationGround B) (H : ℝ≥0) (W : ConstructedWorld (mind P) B)
    (X : PhysicalState N 2 Unit Unit) : StateExperiment Ω N 2 Unit Unit (Coord N) :=
  {experimentWorld P B hB H W with
    start := ⟨fun _ ↦ X,measurable_const⟩
    start_sq := by let := B.probability; exact memLp_const (μ := B.μ) X.val}

variable (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
  (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (X : PhysicalState N 2 Unit Unit) (ω : Ω)

local notation "E" => enteredExperiment P B hB H W X
local notation "G" => StateExperiment.supportHistory (enteredExperiment P B hB H W X) ω

theorem entered_initial : (G).state 0=X.val := by
  rw [physicalGlobal_state_zero]
  rfl

theorem entered_input (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (R : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (R : ℝ)) :
    (G).input t=strictPastInput W.world t (((G).toFinite R).coupledHistory false).val ω := by
  classical
  rw [physicalGlobal_input_eq G R t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if (E).own.data.toPhysicalNoiseData.Good ω then
    W.world t (actionPast t (((G).toFinite R).coupledHistory false).val) ω else 0)=_
  rw [ite_eq_left hω]
  rfl

theorem entered_caps {t b Xcap : ℝ} (_hb : 0 ≤ b)
    (hx0 : ∀ i,mindActivity X.val i+2*b ≤ Xcap)
    (hr0 : ∀ i,mindTrace X.val i () ≤ Xcap)
    (hcap : 1-P.activity.g+2*b ≤ Xcap)
    (hnoise : ∀ s ∈ Icc 0 t,∀ i,|(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t,∀ i,
      (0 ≤ mindActivity ((G).state s) i ∧ mindActivity ((G).state s) i ≤ Xcap) ∧
      (0 ≤ mindTrace ((G).state s) i () ∧ mindTrace ((G).state s) i () ≤ Xcap) := by
  have hx : ∀ s ∈ Icc 0 t,∀ i,mindActivity ((G).state s) i ≤ Xcap := by
    intro s hs i
    have hn := (G).activity_near_targetConv i (fun r hr ↦ hnoise r hr i) s hs
    have hc := (G).targetConv_le i hs.1
    change (G).targetConv i s ≤ max (mindActivity ((G).state 0) i) (1-P.activity.g) at hc
    rw [entered_initial] at hc
    have hm : max (mindActivity X.val i) (1-P.activity.g) ≤ Xcap-2*b :=
      max_le (by linarith [hx0 i]) (by linarith)
    linarith [(abs_le.mp hn).2]
  intro s hs i
  exact ⟨⟨((G).realPath s).property.1 i,hx s hs i⟩,
    ⟨((G).realPath s).property.2 i (), (G).trace_le hs.1 le_rfl
      (fun j l ↦ by cases l; rw [entered_initial]; exact hr0 j)
      (fun r hr ↦ hx r ⟨hr.1,hr.2.trans hs.2⟩) i ()⟩⟩

theorem entered_noise_price {b : ℝ} (hb : 0 < b) (hH : 0 < H) :
    B.μ.real ((E).ownExcursion billedRow (fun _ ↦ b) (fun _ ↦ 0) H) ≤
      2*(N*N+N)*Real.exp (-(b^2/(2*P.s^2*H))) := by
  have h := (E).ownExcursion_probability (constantNoise P) billedRow (fun _ ↦ b)
    (fun _ ↦ hb) (isStoppingTime_const B.filtration (0 : ℝ≥0)) H hH
    (Filter.Eventually.of_forall fun _ ↦ by change (0 : ℝ≥0)+H ≤ H; simp)
  change B.μ.real _ ≤ ∑ d ∈ Finset.univ.filter
    (fun d : Billed N ↦ matrix P.s (billedRow d) ≠ 0),
      2*Real.exp (-(b^2/(2*loadNormSq (matrix P.s (billedRow d))*H))) at h
  simpa only [billed_price P.s_pos] using h

theorem entered_row_enclosure (hsat : P.saturated=false) {Xcap Q δ b : ℝ}
    (hb : 0 ≤ b) (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hx0 : ∀ i,mindActivity X.val i+2*b ≤ Xcap)
    (hr0 : ∀ i,mindTrace X.val i () ≤ Xcap)
    (hcap : 1-P.activity.g+2*b ≤ Xcap)
    (hstart : ∀ i j,|mindRelation X.val i j|+δ ≤ Q)
    (hinput : ∀ s ∈ Icc (0 : ℝ) H,∀ i,(G).input s i ≤ P.activity.σ+P.a)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) H,∀ d : Billed N,
      |(G).driver s.toNNReal (billedRow d)| ≤ b)
    (hclose : roleQueryRate P Xcap Q*H+b < δ) :
    ∀ s ∈ Icc (0 : ℝ) H,∀ i j,
      |mindRelation ((G).state s) i j-mindRelation X.val i j| ≤
        roleQueryRate P Xcap Q*s+b := by
  have hx := entered_caps P B hB H W X ω hb hx0 hr0 hcap
    (fun s hs i ↦ hnoise s hs (.inr i))
  have hX : 0 ≤ Xcap := by linarith [P.activity.g_lt_one]
  have hrate := roleQueryRate_nonneg P hX hQ
  have hi {t : ℝ≥0} (ht : t ≤ H)
      (hc : ∀ r ≤ t,∀ c : Fin N × Fin N,
        |mindRelation ((G).state r) c.1 c.2-mindRelation X.val c.1 c.2| ≤ δ) (i j : Fin N) :
      |mindRelation ((G).state t) i j-mindRelation X.val i j| ≤
        roleQueryRate P Xcap Q*t+b := by
    have hh := (G).coord_bound (.inl (i,j)) rfl t.coe_nonneg (K := roleQueryRate P Xcap Q)
      (by
        intro s hs
        have hsH : s ∈ Icc (0 : ℝ) H := ⟨hs.1.le,hs.2.le.trans (by exact_mod_cast ht)⟩
        apply role_query_drift_bound P hsat _ _ _ ((G).realPath s).property
          (fun k ↦ (hx s hsH k).1.2) (fun k ↦ (hx s hsH k).2.2)
        · intro k l
          have hd := hc s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2.le) (k,l)
          rw [Real.coe_toNNReal _ hs.1.le] at hd
          have ha := abs_sub_le (mindRelation ((G).state s) k l) (mindRelation X.val k l) 0
          simp only [sub_zero] at ha
          change |mindRelation ((G).state s) k l| ≤ Q
          linarith [hstart k l]
        · exact fun k ↦ ⟨(G).input_nonneg s k,hinput s hsH k⟩
        · exact (G).pulse_mem s)
    rw [entered_initial] at hh
    exact hh.trans (add_le_add le_rfl
      (hnoise t ⟨t.coe_nonneg,by exact_mod_cast ht⟩ (.inl (i,j))))
  have hs : ∀ t ≤ H,
      (∀ r ≤ t,∀ c : Fin N × Fin N,
        |mindRelation ((G).state r) c.1 c.2-mindRelation X.val c.1 c.2| ≤ δ) →
      ∀ r ≤ t,∀ c : Fin N × Fin N,
        |mindRelation ((G).state r) c.1 c.2-mindRelation X.val c.1 c.2| < δ := by
    intro t ht hc r hr c
    have hh := hi (hr.trans ht) (fun s hs ↦ hc s (hs.trans hr)) c.1 c.2
    have hm : roleQueryRate P Xcap Q*r ≤ roleQueryRate P Xcap Q*H :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hr.trans ht) hrate
    linarith
  have hc := continuous_prefix_barrier
    (fun t (c : Fin N × Fin N) ↦
      |mindRelation ((G).state t) c.1 c.2-mindRelation X.val c.1 c.2|)
    (fun _ ↦ δ)
    (fun c ↦ by
      change Continuous fun t : ℝ≥0 ↦ |(G).state t (.inl (c.1,c.2))-X.val (.inl (c.1,c.2))|
      fun_prop)
    (by intro c; change |mindRelation ((G).state 0) c.1 c.2-mindRelation X.val c.1 c.2| ≤ δ
        rw [entered_initial]; simpa using hδ.le) hs
  intro s hs i j
  have hst : s.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hh := hi hst (fun r hr c ↦ (hc r (hr.trans hst) c).le) i j
  simpa only [Real.coe_toNNReal _ hs.1] using hh

end
end MindFormal.A595Carried
