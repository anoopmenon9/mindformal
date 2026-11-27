import MindFormal.Example.ResponsiveSearch.Outcomes
import MindFormal.Run.ActualScalarPaths
import MindFormal.Run.RationalRun

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The actual awareness probability follows the unshrinking response draw.
The Brownian realization is never conditioned on the selected future outcome. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal symmDiff
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The existing finite-horizon scalar event, on this experiment's actual own run. -/
def hit (E : StateExperiment Ω 3 2 Unit Unit Coord) : Set Ω :=
  {ω | scalarHit (1/5) (actualScalarPath E.own.data.toPhysicalNoiseData 1 0 ω)}

theorem hit_measurable (E : StateExperiment Ω 3 2 Unit Unit Coord) : MeasurableSet (hit E) :=
  scalarHit_measurable (actualScalarPath_measurable E.own.data.toPhysicalNoiseData 1 0) _

theorem hit_iff (E : StateExperiment Ω 3 2 Unit Unit Coord) (ω : Ω) :
    ω ∈ hit E ↔ ∃ t ∈ Icc (0:ℝ) 1, 1/5 ≤ mindActivity ((E.supportHistory ω).state t) 0 := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,t.property,ht⟩
  · rintro ⟨t,ht,hx⟩
    exact ⟨⟨t,ht⟩,hx⟩

/-- The source probability comparison holds for every declared F0 response law,
not only a fair coin, and for every delay in the source interval. -/
theorem probability_comparison (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (delay : ℝ) (hdly : delay ∈ Icc (1/4:ℝ) (1/2))
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw) :
    |G.μ.real (hit (experiment χ hχ (1/4) (4/5) G hG
        (delayedWorld χ G delay false draw hd))) - G.μ.real {ω | draw ω = true}| ≤ error χ := by
  let := G.probability
  let E := experiment χ hχ (1/4) (4/5) G hG (delayedWorld χ G delay false draw hd)
  obtain ⟨good,hm,hp,hg⟩ := delayed_outcomes χ hχ G hG delay hdly draw hd
  have hmatch (ω : Ω) (hω : ω ∈ good) : ω ∈ hit E ↔ draw ω = true := by
    obtain ⟨_,_,_,_,_,hmiss,hhit,_⟩ := hg ω hω
    rw [hit_iff]
    cases hdraw : draw ω
    · simp only [Bool.false_eq_true,iff_false]
      rintro ⟨t,ht,hx⟩
      have hh := hmiss hdraw t ht
      linarith
    · exact ⟨fun _ ↦ rfl,fun _ ↦ ⟨1,⟨by norm_num,le_rfl⟩,by linarith [hhit hdraw]⟩⟩
  have hsub : hit E ∆ {ω | draw ω = true} ⊆ goodᶜ := by
    intro ω hh hω
    rcases hh with ⟨hh,hn⟩ | ⟨hh,hn⟩
    · exact hn ((hmatch ω hω).mp hh)
    · exact hn ((hmatch ω hω).mpr hh)
  have hmDraw : MeasurableSet {ω | draw ω = true} :=
    (hd.mono (G.filtration.le 0) le_rfl) (measurableSet_singleton _)
  have hp' := probReal_add_probReal_compl (μ := G.μ) hm
  exact (abs_measureReal_sub_le_measureReal_symmDiff (hit_measurable E).nullMeasurableSet
    hmDraw.nullMeasurableSet).trans ((measureReal_mono hsub).trans (by linarith))

/-- The innovation bill vanishes while the response law remains fixed. -/
theorem error_limit : Tendsto error (𝓝[>] 0) (𝓝 0) := by
  have hh := (RationalMind.eight_source_limit (b := (1/1000:ℝ)) (h := 1)
    (by norm_num) (by norm_num)).const_sub 1
  have hc := hh.const_mul (9/4:ℝ)
  have he : Tendsto (fun χ : ℝ ↦ 36*Real.exp (-(1/1000000/(2*χ^2)))) (𝓝[>] 0) (𝓝 0) := by
    convert hc using 1
    · ext χ
      ring_nf
    · norm_num
  unfold error
  simpa only [min_eq_right (show (0:ℝ) ≤ 1 by norm_num)] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1:ℝ)) (𝓝[>] 0) (𝓝 1)).min he

/-- SR16's unshrinking stream limit: the actual native awareness law tends to
its original response mass. The instance and all non-noise functions are fixed. -/
theorem probability_limit (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (delay : ℝ) (hdly : delay ∈ Icc (1/4:ℝ) (1/2))
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw) :
    Tendsto (fun χ : {χ : ℝ // 0 < χ} ↦ G.μ.real (hit
      (experiment χ χ.property (1/4) (4/5) G hG (delayedWorld χ G delay false draw hd))))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (G.μ.real {ω | draw ω = true})) := by
  have he : Tendsto (fun χ : {χ : ℝ // 0 < χ} ↦ error χ)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := error_limit.comp tendsto_comap
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub he)
    (by simpa using tendsto_const_nhds.add he)
  · intro χ
    have hh := (abs_le.mp (probability_comparison χ χ.property G hG delay hdly draw hd)).1
    linarith
  · intro χ
    have hh := (abs_le.mp (probability_comparison χ χ.property G hG delay hdly draw hd)).2
    linarith

end
end MindFormal.ResponsiveSearch
