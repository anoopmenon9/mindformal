import MindFormal.Tools.CompanionNativeSupport.SourceRotations
import MindFormal.Tools.A761WidthSharpness.Sources
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal
attribute [local instance] Classical.decEq

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

abbrev OtherSources (j : J) := {k : J // k ≠ j}

omit [Fintype J] [IsProbabilityMeasure μ] in
/-- The whole complementary compact source bank is independent of one
private source. No conditioning on a successful event is used. -/
theorem other_source_independent [Finite J]
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (j : J) :
    IndepFun (fun ω (k : OtherSources j) ↦ sourcePaths hB H ω k.val)
      (fun ω ↦ sourcePaths hB H ω j) μ := by
  let := Fintype.ofFinite J
  have hm (k : J) : Measurable (fun ω ↦ sourcePaths hB H ω k) :=
    (measurable_pi_apply k).comp (sourcePaths_measurable hB H)
  have hd : Disjoint (Finset.univ.erase j) ({j} : Finset J) := by simp
  have hh := (A761WidthSharpness.sourcePaths_iIndep hB H).indepFun_finset
    (Finset.univ.erase j) {j} hd hm
  let r : ((k : {k : J // k ∈ Finset.univ.erase j}) →
      C(Icc (0 : ℝ≥0) H, ℝ)) → OtherSources j → C(Icc (0 : ℝ≥0) H, ℝ) :=
    fun w k ↦ w ⟨k.val,by simpa using k.property⟩
  let v : ((k : {k : J // k ∈ ({j} : Finset J)}) →
      C(Icc (0 : ℝ≥0) H, ℝ)) → C(Icc (0 : ℝ≥0) H, ℝ) :=
    fun w ↦ w ⟨j,by simp⟩
  have hr : Measurable r := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
  have hv : Measurable v := measurable_pi_apply _
  exact hh.comp hr hv

omit [Fintype J] in
/-- A single coordinate retains the original Brownian filtration,
including independence of future increments from its past. -/
theorem one_source_ground [Finite J] (hB : BrownianFiltration μ ℱ B) (j : J) :
    BrownianFiltration μ ℱ (fun _ : Unit ↦ B j) := by
  let := Fintype.ofFinite J
  let r : Unit → J → ℝ := fun _ k ↦ if k = j then 1 else 0
  have hr : ∀ i k, ∑ l, r i l * r k l = if i = k then 1 else 0 := by
    intro i k
    cases i
    cases k
    simp [r]
  have hr' : ∀ i k, ∑ l, r i l * r k l =
      @ite ℝ (i=k) (Classical.decEq Unit i k) 1 0 := by
    intro i k
    simpa only [Subsingleton.elim i k,ite_true] using hr i k
  convert linearSources_brownian hB r hr' using 1
  funext i t ω
  simp [linearSources,r]

omit [Fintype J] in
theorem one_source_paths [Finite J] (hB : BrownianFiltration μ ℱ B) (j : J) (H : ℝ≥0) :
    (fun ω ↦ sourcePaths (one_source_ground hB j) H ω ()) =ᵐ[μ]
      fun ω ↦ sourcePaths hB H ω j := by
  have h0 : ∀ᵐ ω ∂μ, ∀ t, continuousSource hB j t ω = B j t ω :=
    (hB.brownian j).mk_ae_forall_eq
  have h1 : ∀ᵐ ω ∂μ, ∀ t,
      continuousSource (one_source_ground hB j) () t ω = B j t ω :=
    ((one_source_ground hB j).brownian ()).mk_ae_forall_eq
  filter_upwards [h0,h1] with ω h0 h1
  ext t
  simp [sourcePaths,BrownianTube.horizonPath,h0,h1]

omit [Fintype J] in
theorem subsource_ground [Finite J] {I : Type*} (hB : BrownianFiltration μ ℱ B)
    (f : I → J) (hf : Function.Injective f) :
    BrownianFiltration μ ℱ (fun i ↦ B (f i)) := by
  let := Fintype.ofFinite J
  let r : I → J → ℝ := fun i j ↦ if j = f i then 1 else 0
  have hr : ∀ i k, ∑ j, r i j*r k j = if i=k then 1 else 0 := by
    intro i k
    by_cases hik : i=k
    · subst k
      simp [r]
    · have hh : f i ≠ f k := fun h ↦ hik (hf h)
      simp [r,hik,Ne.symm hh]
  convert linearSources_brownian hB r hr using 1
  funext i t ω
  simp [linearSources,r]

omit [Fintype J] in
theorem subsource_paths [Finite J] {I : Type*} [Countable I] (hB : BrownianFiltration μ ℱ B)
    (f : I → J) (hf : Function.Injective f) (H : ℝ≥0) :
    sourcePaths (subsource_ground hB f hf) H =ᵐ[μ]
      fun ω i ↦ sourcePaths hB H ω (f i) := by
  have h0 : ∀ᵐ ω ∂μ, ∀ i t, continuousSource hB (f i) t ω = B (f i) t ω :=
    ae_all_iff.mpr fun i ↦ (hB.brownian (f i)).mk_ae_forall_eq
  have h1 : ∀ᵐ ω ∂μ, ∀ i t,
      continuousSource (subsource_ground hB f hf) i t ω = B (f i) t ω :=
    ae_all_iff.mpr fun i ↦ ((subsource_ground hB f hf).brownian i).mk_ae_forall_eq
  filter_upwards [h0,h1] with ω h0 h1
  funext i
  ext t
  simp [sourcePaths,BrownianTube.horizonPath,h0,h1]

end
end MindFormal.CompanionNativeSupport
