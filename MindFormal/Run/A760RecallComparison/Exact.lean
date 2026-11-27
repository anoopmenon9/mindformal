import MindFormal.Run.A760RecallComparison.Probe
import MindFormal.Tools.A699Shared.ReferenceRace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G14 at a constant activity-noise norm. The content's normalized innovation is a Brownian
motion on the original filtration (G10), so its increments after the probe onset are independent
of everything known at the onset and have the same path law as from time zero. Freezing the
entering activity and the target curve known at the onset then evaluates the comparison's
conditional passage probability exactly as G10's passage function `𝔉_ℓ[c](x)` at the actual
entering activity. Nothing about the entering state is assumed independent of the innovation. -/

namespace MindFormal.A760RecallComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open MindFormal.A699Shared MindFormal.A739PassageEvaluation MindFormal.DeterministicBrownianShift
open MindFormal.DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The continuous version of the content's normalized innovation. -/
abbrev normSource (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ) (hn : ConstantNorm E a i χ) :
    ℝ≥0 → Ω → ℝ :=
  continuousSource (norm_ground E a i hχ hn) ()

theorem normSource_continuous (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ConstantNorm E a i χ) (ω : Ω) : Continuous fun t ↦ normSource E a i hχ hn t ω :=
  continuousSource_continuous _ () ω

/-- The normalized innovation's increments after `p`. -/
def normFuture (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ) (hn : ConstantNorm E a i χ)
    (p : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ normSource E a i hχ hn (p + t) ω - normSource E a i hχ hn p ω

theorem normFuture_continuous (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ConstantNorm E a i χ) (p : ℝ≥0) (ω : Ω) :
    Continuous fun t ↦ normFuture E a i hχ hn p t ω :=
  ((normSource_continuous E a i hχ hn ω).comp (continuous_const.add continuous_id)).sub
    continuous_const

/-- The probe's driver read from the normalized innovation: `s ↦ χ (Z(p + s) - Z(p))`. -/
def sourceDrive (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ) (hn : ConstantNorm E a i χ)
    (p ℓ : ℝ≥0) : Ω → C(HorizonTime (ℓ : ℝ), ℝ) :=
  ReflectedOU.loadedPath χ (normFuture_continuous E a i hχ hn p) ℓ

theorem sourceDrive_measurable (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ConstantNorm E a i χ) (p ℓ : ℝ≥0) : Measurable (sourceDrive E a i hχ hn p ℓ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hm (s : ℝ≥0) : Measurable (normSource E a i hχ hn s) :=
    continuousSource_measurable _ () s
  exact (((hm _).sub (hm _)).sub ((hm _).sub (hm _))).const_mul χ

/-- At a constant norm the probe's actual driver is the normalized innovation's increments after
`p`, almost surely. -/
theorem probeDriver_eq_source (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ConstantNorm E a i χ) (p ℓ : ℝ≥0) :
    ∀ᵐ ω ∂μ, probeDriver E a i p ℓ ω = sourceDrive E a i hχ hn p ℓ ω := by
  filter_upwards [native_norm_driver E a (fun _ : Unit ↦ .inr (.inl i)) (fun _ ↦ χ)
    (fun _ ↦ hχ) (fun _ ↦ hn) (norm_ground E a i hχ hn) (p + ℓ)] with ω hω
  have hd := hω ()
  rw [loadedCompactPath_source] at hd
  ext s
  simp only [probeDriver, sourceDrive, normFuture, ReflectedOU.loadedPath, ContinuousMap.coe_mk,
    hd, probeTime, A617Settling.windowTime, normSource]
  have e1 : (⟨(p : ℝ) + (s : ℝ), add_nonneg p.coe_nonneg s.2.1⟩ : ℝ≥0) =
      p + (show ℝ≥0 from ⟨(s : ℝ), s.2.1⟩) :=
    Subtype.ext rfl
  have e2 : (⟨(p : ℝ) + 0, add_nonneg p.coe_nonneg le_rfl⟩ : ℝ≥0) = p := Subtype.ext (add_zero _)
  rw [e1, e2, add_zero]
  ring

/-- At a constant norm G10's driver on the horizon `ℓ` is the normalized innovation from zero. -/
theorem nativeDriver_eq_source (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ConstantNorm E a i χ) (ℓ : ℝ≥0) :
    ∀ᵐ ω ∂μ, nativeDriver E a (.inr (.inl i)) ℓ ω =
      ReflectedOU.loadedPath χ (normSource_continuous E a i hχ hn) ℓ ω := by
  filter_upwards [native_norm_driver E a (fun _ : Unit ↦ .inr (.inl i)) (fun _ ↦ χ)
    (fun _ ↦ hχ) (fun _ ↦ hn) (norm_ground E a i hχ hn) ℓ] with ω hω
  rw [hω (), loadedCompactPath_source]

/-- The increments after `p` have the path law of the normalized innovation from zero. -/
theorem sourceDrive_law (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ConstantNorm E a i χ) (p ℓ : ℝ≥0) :
    μ.map (sourceDrive E a i hχ hn p ℓ) =
      μ.map (ReflectedOU.loadedPath χ (normSource_continuous E a i hχ hn) ℓ) := by
  have hW := continuousSource_brownian (norm_ground E a i hχ hn) ()
  have hm (s : ℝ≥0) : Measurable (normSource E a i hχ hn s) :=
    continuousSource_measurable _ () s
  exact (loaded_brownian_path_law (hW.shift p) hW (fun t ↦ (hm _).sub (hm _)) hm
    (normFuture_continuous E a i hχ hn p) (normSource_continuous E a i hχ hn) χ ℓ).map_eq

/-- The increments after `p` are independent of everything known at `p`. -/
theorem sourceDrive_indep (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ConstantNorm E a i χ) (p ℓ : ℝ≥0) :
    Indep (MeasurableSpace.comap (sourceDrive E a i hχ hn p ℓ) inferInstance) (ℱ p) μ := by
  have hW := norm_ground E a i hχ hn
  let Z := normInnovation E a (.inr (.inl i)) χ
  let F := fun ω (q : Unit × ℝ≥0) ↦ Z (p + q.2) ω - Z p ω
  let F' := fun ω (q : Unit × ℝ≥0) ↦ normSource E a i hχ hn (p + q.2) ω -
    normSource E a i hχ hn p ω
  have hi : @IndepFun Ω Ω (Unit × ℝ≥0 → ℝ) mΩ (ℱ p) inferInstance id F μ := by
    change Indep (MeasurableSpace.comap id (ℱ p)) (MeasurableSpace.comap F _) μ
    rw [MeasurableSpace.comap_id]
    exact hW.future_independent p
  have hg : F =ᵐ[μ] F' := (common_source_version hW).mono fun ω h ↦ by
    funext q
    simp only [F, F', Z, normSource, h]
  have hi' := hi.congr EventuallyEq.rfl hg
  change Indep (MeasurableSpace.comap id (ℱ p)) (MeasurableSpace.comap F' _) μ at hi'
  rw [MeasurableSpace.comap_id] at hi'
  apply indep_of_indep_of_le_left hi'.symm
  -- the Borel σ-algebra of the path space is generated by evaluations
  let ev : C(HorizonTime (ℓ : ℝ), ℝ) → HorizonTime (ℓ : ℝ) → ℝ := fun f t ↦ f t
  have he : (inferInstance : MeasurableSpace C(HorizonTime (ℓ : ℝ), ℝ)) =
      MeasurableSpace.comap ev inferInstance := by
    change borel C(HorizonTime (ℓ : ℝ), ℝ) = MeasurableSpace.comap ev
      (⨆ t : HorizonTime (ℓ : ℝ), (borel ℝ).comap (fun f : HorizonTime (ℓ : ℝ) → ℝ ↦ f t))
    simp only [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp]
    rfl
  let Ψ : (Unit × ℝ≥0 → ℝ) → HorizonTime (ℓ : ℝ) → ℝ :=
    fun y t ↦ χ * (y ((), ⟨t, t.2.1⟩) - y ((), 0))
  have hΨ : Measurable Ψ := by fun_prop
  have hcomp : ev ∘ sourceDrive E a i hχ hn p ℓ = Ψ ∘ F' := by
    funext ω t
    simp only [Function.comp_apply, ev, Ψ, F', sourceDrive, ReflectedOU.loadedPath,
      ContinuousMap.coe_mk, normFuture, add_zero]
  rw [he, MeasurableSpace.comap_comp, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hΨ.comap_le

/-- The hit indicator of the comparison as a function of its entering activity, target
primitive and driver. -/
def hitIndicator (ℓ ν : ℝ≥0) (α : ℝ) :
    (ℝ × C(HorizonTime (ℓ : ℝ), ℝ)) × C(HorizonTime (ℓ : ℝ), ℝ) → ℝ :=
  {q | compactFirstHit ℓ.coe_nonneg α (scalarOU ℓ.coe_nonneg ν 0 q.1.1 (q.2 + q.1.2)) ≤ ℓ}.indicator
    fun _ ↦ 1

theorem hitIndicator_measurable (ℓ ν : ℝ≥0) (α : ℝ) : Measurable (hitIndicator ℓ ν α) := by
  apply Measurable.indicator measurable_const
  have hs := ou_path_measurable (Ω := (ℝ × C(HorizonTime (ℓ : ℝ), ℝ)) × C(HorizonTime (ℓ : ℝ), ℝ))
    ℓ.coe_nonneg ν 0 (fun q ↦ q.1.1) (fun q ↦ q.2 + q.1.2) (measurable_fst.comp measurable_fst)
    (measurable_snd.add (measurable_snd.comp measurable_fst))
  exact (compactFirstHit_measurable ℓ.coe_nonneg α).comp hs measurableSet_Iic

theorem hitIndicator_apply (ℓ ν : ℝ≥0) (α x : ℝ) (P w : C(HorizonTime (ℓ : ℝ), ℝ)) :
    hitIndicator ℓ ν α ((x, P), w) =
      {w' : C(HorizonTime (ℓ : ℝ), ℝ) | ∃ t, α ≤ scalarOU ℓ.coe_nonneg ν 0 x (w' + P) t}.indicator
        (fun _ ↦ (1 : ℝ)) w := by
  have h := compactFirstHit_horizon_iff ℓ α (scalarOU ℓ.coe_nonneg ν 0 x (w + P))
  by_cases hh : ∃ t, α ≤ scalarOU ℓ.coe_nonneg ν 0 x (w + P) t
  · rw [indicator_of_mem (show w ∈ {w' : C(HorizonTime (ℓ : ℝ), ℝ) |
      ∃ t, α ≤ scalarOU ℓ.coe_nonneg ν 0 x (w' + P) t} from hh), hitIndicator,
      indicator_of_mem (show ((x, P), w) ∈ {q : (ℝ × C(HorizonTime (ℓ : ℝ), ℝ)) ×
        C(HorizonTime (ℓ : ℝ), ℝ) | compactFirstHit ℓ.coe_nonneg α
          (scalarOU ℓ.coe_nonneg ν 0 q.1.1 (q.2 + q.1.2)) ≤ ℓ} from h.mpr hh)]
  · rw [indicator_of_notMem (show w ∉ {w' : C(HorizonTime (ℓ : ℝ), ℝ) |
      ∃ t, α ≤ scalarOU ℓ.coe_nonneg ν 0 x (w' + P) t} from hh), hitIndicator,
      indicator_of_notMem (show ((x, P), w) ∉ {q : (ℝ × C(HorizonTime (ℓ : ℝ), ℝ)) ×
        C(HorizonTime (ℓ : ℝ), ℝ) | compactFirstHit ℓ.coe_nonneg α
          (scalarOU ℓ.coe_nonneg ν 0 q.1.1 (q.2 + q.1.2)) ≤ ℓ} from fun h' ↦ hh (h.mp h'))]

/-- G14 at a constant norm: given everything known at the probe onset, the comparison's passage
probability is G10's exact passage function, evaluated at the actual entering activity and the
target curve known at the onset. -/
theorem condProb_comparison_exact (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ConstantNorm E a i χ) (p ℓ : ℝ≥0) (α : ℝ) (c : Ω → ℝ → ℝ)
    (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 ℓ)
    (hm : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry c)) :
    condProb (ℱ p) μ (comparisonHit E a i p ℓ α c hc) =ᵐ[μ]
      fun ω ↦ actualPassage E a i ℓ (c ω) (hc ω) (activity E.observed a p ω i) α := by
  let X : Ω → ℝ × C(HorizonTime (ℓ : ℝ), ℝ) :=
    fun ω ↦ (activity E.observed a p ω i, targetPrimitive ℓ (nativeRate E a) (c ω) (hc ω))
  have hX : Measurable[ℱ p] X :=
    (activity_measurable_at E a i p).prodMk (measurable_targetPrimitive ℓ _ c hc hm)
  let g := hitIndicator ℓ (nativeRate E a) α
  have hg : StronglyMeasurable g := (hitIndicator_measurable ℓ _ α).stronglyMeasurable
  have hY := sourceDrive_measurable E a i hχ hn p ℓ
  have hint : Integrable (fun ω ↦ g (X ω, sourceDrive E a i hχ hn p ℓ ω)) μ := by
    refine Integrable.of_bound (hg.comp_measurable
      ((hX.mono (ℱ.le p) le_rfl).prodMk hY)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    simp only [g, hitIndicator, indicator]
    split_ifs <;> simp
  have hind : (comparisonHit E a i p ℓ α c hc).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ]
      fun ω ↦ g (X ω, sourceDrive E a i hχ hn p ℓ ω) := by
    filter_upwards [probeDriver_eq_source E a i hχ hn p ℓ] with ω hω
    rw [← hω]
    simp only [g, X, hitIndicator_apply, comparisonHit, probeComparison, movingScalar,
      targetPrimitive, indicator, mem_ofPred_eq]
  have hfreeze := MathFin.condExp_comp_prodMk_of_indep (ℱ.le p) hX hY.aemeasurable
    (sourceDrive_indep E a i hχ hn p ℓ) hg hint
  refine (condExp_congr_ae hind).trans (hfreeze.trans (ae_of_all _ fun ω ↦ ?_))
  have hW := continuousSource_brownian (norm_ground E a i hχ hn) ()
  have hm0 : Measurable (ReflectedOU.loadedPath χ (normSource_continuous E a i hχ hn) ℓ) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have hm (s : ℝ≥0) : Measurable (normSource E a i hχ hn s) :=
      continuousSource_measurable _ () s
    exact ((hm _).sub (hm _)).const_mul χ
  dsimp only
  rw [sourceDrive_law E a i hχ hn p ℓ, integral_map (f := fun y ↦ g (X ω, y)) hm0.aemeasurable
    (hg.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
  set Y0 := ReflectedOU.loadedPath χ (normSource_continuous E a i hχ hn) ℓ with hY0
  let S : Set Ω := {ω' | ∃ t, α ≤ scalarOU ℓ.coe_nonneg (nativeRate E a) 0 (X ω).1
    (Y0 ω' + (X ω).2) t}
  have hS : MeasurableSet S := by
    have hs := ou_path_measurable ℓ.coe_nonneg (nativeRate E a) 0 (fun _ ↦ (X ω).1)
      (fun ω' ↦ Y0 ω' + (X ω).2) measurable_const (hm0.add measurable_const)
    have h := (compactFirstHit_measurable ℓ.coe_nonneg α).comp hs
      (measurableSet_Iic : MeasurableSet (Iic (ℓ : ℝ≥0∞)))
    convert h using 1
    ext ω'
    simp only [S, mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_Iic,
      compactFirstHit_horizon_iff]
  have hfun : (fun ω' ↦ g (X ω, Y0 ω')) = S.indicator 1 := by
    funext ω'
    exact hitIndicator_apply ℓ (nativeRate E a) α (X ω).1 (X ω).2 (Y0 ω')
  rw [hfun, integral_indicator_one hS]
  unfold actualPassage
  apply measureReal_congr
  filter_upwards [nativeDriver_eq_source E a i hχ hn ℓ] with ω' hω'
  simp only [S, X, actualComparison, movingScalar, targetPrimitive, hω', hY0, eq_iff_iff]
  rfl

end
end MindFormal.A760RecallComparison
