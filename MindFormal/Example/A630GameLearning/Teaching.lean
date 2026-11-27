import MindFormal.Example.A630GameLearning.Certification

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem Q_small {epsilon : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/10000000)) :
    Q epsilon < 1/4 := by
  have he0 := he.1
  have he2 : epsilon^2≤(1/10000000:ℝ)^2 := by
    nlinarith [he.2]
  have hp : 0<2*epsilon^2 := by positivity
  have hr : (1000:ℝ)≤1/(2*epsilon^2) := (le_div_iff₀ hp).mpr (by nlinarith)
  have hh : Real.exp (-1/(2*epsilon^2))≤1/1001 := by
    calc
      _ ≤ Real.exp (-1000) := Real.exp_le_exp.mpr (by rw [neg_div];linarith)
      _ = (Real.exp (1000:ℝ))⁻¹ := Real.exp_neg _
      _ ≤ _ := by
        have hh : (1001:ℝ)≤Real.exp 1000 := by linarith [Real.add_one_le_exp (1000:ℝ)]
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1001) hh
  have hq := min_le_right (1:ℝ) (112*Real.exp (-1/(2*epsilon^2)))
  unfold Q
  linarith

theorem native_teaching (G : SharpPath 4 2 Unit Unit) {epsilon : ℝ}
    (he : epsilon∈Ioc (0:ℝ) (1/10000000))
    (hd : G.data=nativeData epsilon) (hs : G.state 0=start (1/10))
    (hξ : ∀ t∈Icc (0:ℝ) 1,∀ c,|G.driver t.toNNReal c|≤epsilon)
    (hu : ∀ t∈Icc (0:ℝ) 1,∀ i,G.input t i≤13/40)
    (hheld : ∀ t∈Ioo (0:ℝ) 1,G.input t=heldInput (1/10)) :
    (∀ t∈Icc (0:ℝ) 1,mindTrace (G.state t) 0 ()< mindTrace (G.state t) 1 ()) ∧
    mindValue (G.state 1) 0 0 ()-mindValue (G.state 0) 0 0 () <
      mindValue (G.state 1) 1 0 ()-mindValue (G.state 0) 1 0 () := by
  have hz : (1/10:ℝ)∈Icc (-(1/10):ℝ) (1/10) := by norm_num
  constructor
  · intro t ht
    have hL := abs_le.mp (trace_enclosure G he hz hd hs hξ hu hheld ht 0)
    have hR := abs_le.mp (trace_enclosure G he hz hd hs hξ hu hheld ht 1)
    norm_num [Comparison.presence] at hL hR
    linarith [he.2,hL.2,hR.1]
  · have hL := abs_le.mp (value_enclosure G he hz hd hs hξ hu hheld (t:=1) (by norm_num) 0 0)
    have hR := abs_le.mp (value_enclosure G he hz hd hs hξ hu hheld (t:=1) (by norm_num) 1 0)
    have heB := Comparison.exp_bounds.1
    norm_num [Comparison.bank,Comparison.presence,Comparison.squareSum,Comparison.rate,
      Comparison.delivered,Comparison.enteringProjection,Comparison.entering] at hL hR
    rw [hs]
    norm_num [start,mindValue,Comparison.entering]
    norm_num only [show (12/100:ℝ)=3/25 by norm_num] at heB
    simp only [mindValue] at hL hR
    linarith [he.2,hL.2,hR.1]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/10000000))
    {B : GroupSources→ℝ≥0→Ω→ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he.1 (armZ_bounds true)) hB}
    (L : r.Regulator)

def Taught (ω : Ω) : Prop :=
  Certified he true L ω ∧
  (∀ a (t : ℝ),t∈Icc (0:ℝ) 1 → mindTrace (r.path a t.toNNReal ω) 0 ()<
    mindTrace (r.path a t.toNNReal ω) 1 ()) ∧
  (∀ a,mindValue (r.path a 1 ω) 0 0 ()-mindValue (r.path a 0 ω) 0 0 ()<
    mindValue (r.path a 1 ω) 1 0 ()-mindValue (r.path a 0 ω) 1 0 ())

theorem taught_probability : ∃ good : Set Ω,MeasurableSet good ∧
    1-Q epsilon≤μ.real good ∧ ∀ ω∈good,Taught he L ω := by
  have hp := ae_all_iff.mpr fun a : Fin 2 ↦
    A678NativeEncounter.sharp_path (complete L) a (floor_only L)
  have hn := native_innovation_bound (complete L) he.1.le (fun _ ↦ rfl)
  have hall : ∀ᵐ ω ∂μ,ω∈rawGood B epsilon → Taught he L ω := by
    filter_upwards [hp,hn,r.initial,initial_marks L he.2,certified_on_rawGood he true L]
      with ω hp hn h0 hm hc hg
    have hteach (a : Fin 2) :
        (∀ t∈Icc (0:ℝ) 1,mindTrace (r.path a t.toNNReal ω) 0 ()< mindTrace (r.path a t.toNNReal ω) 1 ()) ∧
        mindValue (r.path a 1 ω) 0 0 ()-mindValue (r.path a 0 ω) 0 0 ()<
          mindValue (r.path a 1 ω) 1 0 ()-mindValue (r.path a 0 ω) 1 0 () := by
      obtain ⟨G,hd,hstate,hinput,_hpulse,hdriver⟩ := hp a
      have hd' : G.data=nativeData epsilon := hd.trans (mind_drift a epsilon)
      have hs : G.state 0=start (1/10) := by
        rw [hstate]
        simp only [Real.toNNReal_zero]
        exact h0 a
      have hξ (s : ℝ) (hs' : s∈Icc (0:ℝ) 1) (c : Coord) : |G.driver s.toNNReal c|≤epsilon := by
        rw [hdriver]
        apply hn hg a s.toNNReal
        exact_mod_cast (show (s.toNNReal:ℝ)≤(1:ℝ) by rw [Real.coe_toNNReal _ hs'.1];exact hs'.2)
      have hu (s : ℝ) (_hs' : s∈Icc (0:ℝ) 1) (j : Fin 4) : G.input s j≤13/40 := by
        rw [hinput];exact input_bound s.toNNReal ω a j
      have hh (s : ℝ) (hs' : s∈Ioo (0:ℝ) 1) : G.input s=heldInput (1/10) := by
        rw [hinput];exact received_held L ω hm hs' a
      have hh' := native_teaching G he hd' hs hξ hu hh
      constructor
      · intro t ht
        have hh'' := hh'.1 t ht
        rw [hstate] at hh''
        exact hh''
      · have hh'' := hh'.2
        rw [hstate,hstate] at hh''
        simp only [Real.toNNReal_one,Real.toNNReal_zero] at hh''
        exact hh''
    exact ⟨hc hg,fun a t ht ↦ (hteach a).1 t ht,fun a ↦ (hteach a).2⟩
  exact A640SharedReports.measurable_success_core (rawGood B epsilon) (Taught he L)
    hall (rawGood_failure (hB:=hB) he.1)

end
end MindFormal.A630GameLearning.Source
