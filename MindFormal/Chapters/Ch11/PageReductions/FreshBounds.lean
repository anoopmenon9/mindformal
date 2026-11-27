import MindFormal.Chapters.Ch11.PageReductions.FlatPrefix
import MindFormal.Example.PageReductions.PreparationDrift
set_option linter.style.header false

/-! R3's fresh activity/trace ceiling follows from the unshown input,
the complete relation cap, and the original reflected activity equation. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem fresh_bounds (P : Flat.Parameters N) (hres : P.residue = 0)
    (B : EquationGround Ω (Flat.Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (Flat.mind P) B) (ω : Ω)
    {t K X bx : ℝ} (hK : 0 ≤ K) (hbx : 0 ≤ bx)
    (hX : 1 - P.activity.g + 2 * bx ≤ X) (hbar : X < P.attention) (i : Fin N)
    (hu : ∀ s ∈ Icc 0 t, ((Flat.experimentWorld P B hB H W).supportHistory ω).input s i = 0)
    (hn : ∀ s ∈ Icc 0 t, ∀ j,
      |((Flat.experimentWorld P B hB H W).supportHistory ω).driver s.toNNReal (.inr (.inl j))| ≤ bx)
    (hcap : ∀ s ∈ Icc 0 t, ∀ j k,
      |mindRelation (((Flat.experimentWorld P B hB H W).supportHistory ω).state s) j k| ≤ K) :
    ∀ s ∈ Icc 0 t,
      mindActivity (((Flat.experimentWorld P B hB H W).supportHistory ω).state s) i ≤
        freshCeiling P K X bx ∧
      mindTrace (((Flat.experimentWorld P B hB H W).supportHistory ω).state s) i () ≤
        freshCeiling P K X bx := by
  let R := (Flat.experimentWorld P B hB H W).supportHistory ω
  have hz : R.state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hc := Flat.activity_trace_caps P B hB H W ω hbx hX hn
  have hq := Flat.quiet_pulse P B hB H W ω hbx hX hbar hn
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hσ := P.activity.σ_pos
  let d := (N+1)*N*K*X/P.activity.σ
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have htarg : ∀ s ∈ Icc 0 t, R.target i s ≤ d := by
    intro s hs
    have he := Flat.quiet_target_bound P hres (R.state s) (R.input s)
      (R.realPath s).property (fun j ↦ (hc s hs j).1.2) (hcap s hs) (R.input_nonneg s) i
    have hu0 : normalizedTarget P.activity.σ P.activity.g (R.input s) i = 0 := by
      have hui : R.input s i = 0 := hu s hs
      simp [normalizedTarget,hui,P.activity.g_pos.le]
    rw [hu0,sub_zero] at he
    have hh : R.target i s = normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (Flat.mind P).drift) (R.input s) 0 (R.state s)) i
          := by
      change normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (Flat.mind P).drift) (R.input s) (R.pulse s)
          (R.state s)) i = _
      rw [hq s hs]
    exact (le_abs_self _).trans (by rw [hh]; exact he)
  have hx : ∀ s ∈ Icc 0 t, mindActivity (R.state s) i ≤ freshCeiling P K X bx := by
    intro s hs
    have hm := expConv_bounds R.data.activity.ν_pos hs.1
      (x₀ := mindActivity (R.state 0) i) (by rw [hz]; rfl)
      (R.target_integrable i hs.1) (fun r _ ↦ (R.target_bounds i r).1)
      (fun r hr ↦ htarg r ⟨hr.1,hr.2.trans hs.2⟩)
    rw [hz,show mindActivity (0 : MindState (Fin N) 1 Unit Unit) i = 0 from rfl,
      max_eq_right hd0] at hm
    have he := R.activity_near_targetConv i (fun r hr ↦ hn r hr i) s hs
    rw [PhysicalGlobalData.targetConv,hz] at he
    change |mindActivity (R.state s) i-expConv R.data.activity.ν 0 (R.target i) s| ≤ 2*bx at he
    dsimp only [freshCeiling,d] at hm ⊢
    linarith [(abs_le.mp he).2]
  intro s hs
  refine ⟨hx s hs,?_⟩
  have he := Logic.actual_trace_convolution R i () hs.1
  rw [hz] at he
  have hh : mindTrace (R.state s) i () = expConv P.rate 0 (fun r ↦ mindActivity (R.state r) i) s
    := by
    rw [expConv_eq]
    exact he
  rw [hh]
  have hn0 : 0 ≤ freshCeiling P K X bx := by unfold freshCeiling; positivity
  have hi : IntervalIntegrable (fun r ↦ mindActivity (R.state r) i) volume 0 s :=
    ((by unfold mindActivity; fun_prop : Continuous fun r ↦ mindActivity (R.state r)
      i)).intervalIntegrable 0 s
  have hf := expConv_bounds P.rate_pos hs.1 le_rfl hi
    (fun r _ ↦ (R.realPath r).property.1 i)
    (fun r hr ↦ hx r ⟨hr.1,hr.2.trans hs.2⟩)
  simpa only [max_eq_right hn0] using hf.2

end
end MindFormal.PageReductions.Preparation
