import MindFormal.Tools.A783TwiceDynkin.Moments
set_option linter.style.header false

/-! **The twice-applied Dynkin expansion of a bounded read after a cut.**

On a window after the cut `c` (`Window`), let the actual read `f` be bounded and equal on `U` to a
C² read `φ`, whose generator image `𝓛φ` equals on `U` a second C² read `G`; both have vanishing
normal derivative on the floor faces `U` meets. Then for every event `A` known at the cut on which
the state at the cut lies in `U`, and every `t` with `c + t ≤ T`,

  `|∫_A f(X_{c+t}) − ∫_A [f(X_c) + t G(X_c) + t²/2 (𝓛G)(X_c)]|
     ≤ t²/2 (ε μ(A) + 2 M_H μ(A ∩ bad)) + t M_G μ(A ∩ exit) + 2 M_f μ(A ∩ exit)`,

where `exit` is the event that the window ends before `c + t`, `bad` adds to it a move of the
state by `δ` from its value at the cut, and `ε` is the oscillation of `𝓛G` over `δ` on `U`. The
first application of the generator is Dynkin's identity for `φ` on the window stopped at `c + t`;
the second is Dynkin's identity for `G` on the window stopped at every `r ∈ (c, c + t]`, carried
under the time integral. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration StieltjesParts
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Finite I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {T : ℝ≥0}

/-- A window restricted to end no later than `r`. -/
def Window.restrict {S : Semimartingale (I := I) hB T} {c : ℝ≥0} {τ : Ω → ℝ≥0}
    {U : Set (I → ℝ)} {β : (I → ℝ) → I → ℝ} {a : (I → ℝ) → I → I → ℝ} {floor : Set I}
    (W : Window S c τ U β a floor) {r : ℝ≥0} (hr : c ≤ r) :
    Window S c (fun ω ↦ min (τ ω) r) U β a floor where
  stopping := by
    have h := W.stopping.min (const_stopping (Ω := Ω) (ℱ := ℱ) r)
    convert h using 1
  cut_le ω := le_min (W.cut_le ω) hr
  le_horizon ω := (min_le_left _ _).trans (W.le_horizon ω)
  push := W.push
  push_continuous := W.push_continuous
  local_ae := by
    filter_upwards [W.local_ae] with ω h
    obtain ⟨hU, hfv, hmono, hoff, hsupp⟩ := h
    exact ⟨fun hlt s h1 h2 ↦ hU (hlt.trans_le (min_le_left _ _)) s h1 (h2.trans (min_le_left _ _)),
      fun i s h1 h2 ↦ hfv i s h1 (h2.trans (min_le_left _ _)),
      fun i ↦ (hmono i).mono (Icc_subset_Icc le_rfl (min_le_left _ _)),
      fun i hi s h1 h2 ↦ hoff i hi s h1 (h2.trans (min_le_left _ _)),
      fun i hi u v h1 h2 h3 ↦ hsupp i hi u v h1 h2 (h3.trans (min_le_left _ _))⟩
  cov := by
    filter_upwards [W.cov] with ω hω
    filter_upwards [hω] with s hs h1 h2 using hs h1 (h2.trans (min_le_left _ _))

omit [Countable J] in
theorem Semimartingale.jointly_measurable (S : Semimartingale (I := I) hB T) :
    Measurable (fun p : Ω × ℝ≥0 ↦ S.X p.2 p.1) := by
  have h : Measurable (Function.uncurry fun (r : ℝ≥0) (ω : Ω) ↦ S.X r ω) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω ↦ S.continuous ω)
      fun r ↦ ((S.adapted r).mono (ℱ.le r)).measurable
  exact h.comp measurable_swap

omit [Countable J] in
theorem Semimartingale.stopped_measurable (S : Semimartingale (I := I) hB T) {τ : Ω → ℝ≥0}
    (hτ : Measurable τ) : Measurable (fun ω ↦ S.X (τ ω) ω) :=
  S.jointly_measurable.comp (measurable_id.prodMk hτ)

theorem stopping_measurable {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable τ := by
  refine measurable_of_Iic fun x ↦ ?_
  have h := ℱ.le x _ (hτ x)
  convert h using 1
  ext ω
  simp only [mem_preimage, mem_Iic, mem_ofPred_eq, WithTop.coe_le_coe]

section expansion
variable [Fintype I] [DecidableEq I] (S : Semimartingale (I := I) hB T) {c : ℝ≥0}
  {τ : Ω → ℝ≥0} {U : Set (I → ℝ)} {β : (I → ℝ) → I → ℝ} {a : (I → ℝ) → I → I → ℝ}
  {floor : Set I} (W : Window S c τ U β a floor)

/-- The event that the window ends before `c + t`. -/
def exitEvent (τ : Ω → ℝ≥0) (c t : ℝ≥0) : Set Ω := {ω | τ ω < c + t}

omit [Fintype I] [DecidableEq I] [Countable J] in
include W in
/-- The actual read against the read on the window stopped at `c + t`. -/
theorem actual_vs_stopped {f φ : (I → ℝ) → ℝ} (hf : Measurable f) {Mf : ℝ}
    (hMf : ∀ x, |f x| ≤ Mf) (hφ : Continuous φ) {Mφ : ℝ} (hMφ : ∀ x, |φ x| ≤ Mφ)
    (hfφ : ∀ x ∈ U, f x = φ x) {A : Set Ω} (hAm : MeasurableSet A)
    (hAU : ∀ ω ∈ A, S.X c ω ∈ U) (t : ℝ≥0) :
    |∫ ω in A, f (S.X (c + t) ω) ∂μ - ∫ ω in A, φ (S.X (min (τ ω) (c + t)) ω) ∂μ| ≤
      2 * Mf * μ.real (A ∩ exitEvent τ c t) := by
  have hτm := stopping_measurable W.stopping
  have hi1 : Integrable (fun ω ↦ f (S.X (c + t) ω)) μ :=
    Integrable.of_bound (C := Mf)
      (hf.comp ((S.adapted _).mono (ℱ.le _)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hMf _))
  have hi2 : Integrable (fun ω ↦ φ (S.X (min (τ ω) (c + t)) ω)) μ :=
    Integrable.of_bound (C := Mφ) (hφ.measurable.comp
      (S.stopped_measurable (hτm.min measurable_const))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hMφ _))
  rw [← integral_sub hi1.integrableOn hi2.integrableOn]
  have hbd : ∀ᵐ ω ∂(μ.restrict A), ‖f (S.X (c + t) ω) - φ (S.X (min (τ ω) (c + t)) ω)‖ ≤
      (exitEvent τ c t).indicator (fun _ ↦ 2 * Mf) ω := by
    filter_upwards [ae_restrict_mem hAm, ae_restrict_of_ae W.local_ae] with ω hωA hω
    obtain ⟨hU, -⟩ := hω
    have hXρ : S.X (min (τ ω) (c + t)) ω ∈ U := by
      rcases eq_or_lt_of_le (le_min (W.cut_le ω) (le_self_add : c ≤ c + t)) with he | hlt
      · rw [← he]; exact hAU ω hωA
      · exact hU (hlt.trans_le (min_le_left _ _)) _ (le_of_lt hlt) (min_le_left _ _)
    rw [Real.norm_eq_abs]
    by_cases hex : ω ∈ exitEvent τ c t
    · rw [indicator_of_mem hex]
      calc |f (S.X (c + t) ω) - φ (S.X (min (τ ω) (c + t)) ω)|
          ≤ |f (S.X (c + t) ω)| + |φ (S.X (min (τ ω) (c + t)) ω)| := abs_sub _ _
        _ ≤ Mf + Mf := by
          rw [← hfφ _ hXρ]
          exact add_le_add (hMf _) (hMf _)
        _ = 2 * Mf := by ring
    · rw [indicator_of_notMem hex]
      have hle : c + t ≤ τ ω := not_lt.mp hex
      rw [min_eq_right hle] at hXρ ⊢
      rw [hfφ _ hXρ, sub_self, abs_zero]
  refine (norm_integral_le_of_norm_le ((integrable_const (2 * Mf)).indicator ?_).integrableOn
    hbd).trans (le_of_eq ?_)
  · exact measurableSet_lt hτm measurable_const
  · have hE : MeasurableSet (exitEvent τ c t) := measurableSet_lt hτm measurable_const
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def,
      Measure.restrict_apply hE, inter_comm, ← measureReal_def]

include W in
/-- The first generator application, with `𝓛φ` replaced by `G` on `U`. -/
theorem first_application (hcT : c ≤ T) (hfloorU : ∀ x ∈ U, ∀ i ∈ floor, 0 ≤ x i)
    (hβ : ContinuousOn β U) (ha : ContinuousOn a U) {φ G : (I → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {Mφ C₁ C₂ : ℝ} (hMφ : ∀ x, |φ x| ≤ Mφ) (hφ1 : ∀ x i, |stateFirst φ x i| ≤ C₁)
    (hφ2 : ∀ x i k, |stateSecond φ x i k| ≤ C₂) (hGφ : ∀ x ∈ U, G x = gen β a φ x)
    (hdom : ∀ x ∈ U, ∀ i ∈ floor, x i = 0 → stateFirst φ x i = 0)
    {A : Set Ω} (hA : MeasurableSet[ℱ c] A) :
    ∫ ω in A, φ (S.X (τ ω) ω) ∂μ - ∫ ω in A, φ (S.X c ω) ∂μ =
      ∫ ω in A, ∫ r in Ioc c (τ ω), G (S.X r ω) ∂timeMeasure ∂μ := by
  rw [dynkin S W hcT hfloorU hβ ha hφ hMφ hφ1 hφ2 hdom hA]
  refine setIntegral_congr_ae (ℱ.le c A hA) ?_
  filter_upwards [W.local_ae] with ω hω _
  obtain ⟨hU, -⟩ := hω
  rcases eq_or_lt_of_le (W.cut_le ω) with he | hlt
  · rw [← he, Ioc_self, Measure.restrict_empty, integral_zero_measure, integral_zero_measure]
  · refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    exact (hGφ _ (hU hlt r hr.1.le hr.2)).symm

omit [Fintype I] [DecidableEq I] [Countable J] in
include W in
/-- **The time integral of the window carried under the event integral.** -/
theorem window_fubini {G : (I → ℝ) → ℝ} (hG : Continuous G) {MG : ℝ} (hMG : ∀ x, |G x| ≤ MG)
    {A : Set Ω} (t : ℝ≥0) :
    (∫ ω in A, ∫ r in Ioc c (min (τ ω) (c + t)), G (S.X r ω) ∂timeMeasure ∂μ) =
      ∫ r in Ioc c (c + t), ∫ ω in A, (if r ≤ τ ω then G (S.X r ω) else 0) ∂μ ∂timeMeasure ∧
    IntegrableOn (fun r ↦ ∫ ω in A, (if r ≤ τ ω then G (S.X r ω) else 0) ∂μ) (Ioc c (c + t))
      timeMeasure := by
  have hτm := stopping_measurable W.stopping
  have := timeMeasure_Ioc_finite c (c + t)
  set g : Ω → ℝ≥0 → ℝ := fun ω r ↦ if r ≤ τ ω then G (S.X r ω) else 0
  have hgm : Measurable (Function.uncurry g) := by
    have hset : MeasurableSet {p : Ω × ℝ≥0 | p.2 ≤ τ p.1} :=
      measurableSet_le measurable_snd (hτm.comp measurable_fst)
    exact Measurable.ite hset (hG.measurable.comp S.jointly_measurable) measurable_const
  have hgI : Integrable (Function.uncurry g) ((μ.restrict A).prod (timeMeasure.restrict
      (Ioc c (c + t)))) := by
    refine Integrable.of_bound (C := |MG|) hgm.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.uncurry, g, Real.norm_eq_abs]
    split_ifs
    · exact (hMG _).trans (le_abs_self _)
    · rw [abs_zero]; exact abs_nonneg _
  refine ⟨?_, hgI.integral_prod_right⟩
  rw [← integral_integral_swap hgI]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have he : (fun r ↦ g ω r) = (Iic (τ ω)).indicator (fun r ↦ G (S.X r ω)) := by
    funext r
    simp only [g, indicator, mem_Iic]
  change (∫ r in Ioc c (min (τ ω) (c + t)), G (S.X r ω) ∂timeMeasure) =
    ∫ r in Ioc c (c + t), (fun r ↦ g ω r) r ∂timeMeasure
  rw [he, setIntegral_indicator measurableSet_Iic]
  have hset : Ioc c (c + t) ∩ Iic (τ ω) = Ioc c (min (τ ω) (c + t)) := by
    ext r
    simp only [mem_Ioc, mem_inter_iff, mem_Iic, le_min_iff]
    tauto
  rw [hset]

omit [Fintype I] [DecidableEq I] [Countable J] [IsProbabilityMeasure μ] in
/-- A function continuous on a closed set, read along a measurable map into it, is measurable. -/
theorem closed_piece_measurable {U : Set (I → ℝ)} (hUc : IsClosed U)
    {h : (I → ℝ) → ℝ} (hh : ContinuousOn h U) :
    Measurable (fun x ↦ if x ∈ U then h x else 0) :=
  hh.measurable_piecewise (g := fun _ ↦ (0 : ℝ)) continuousOn_const hUc.measurableSet

omit [Countable J] [IsProbabilityMeasure μ] in
theorem timeMeasure_real_Ioc {c r : ℝ≥0} (hcr : c ≤ r) :
    timeMeasure.real (Ioc c r) = (r : ℝ) - c := by
  have h := setIntegral_timeMeasure_eq_interval (fun _ ↦ (1 : ℝ)) hcr
  rw [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const, smul_eq_mul,
    mul_one] at h
  exact h

include W in
/-- **The second generator application at one time `r`, with its remainder.** -/
theorem second_application (hcT : c ≤ T) (hUc : IsClosed U)
    (hfloorU : ∀ x ∈ U, ∀ i ∈ floor, 0 ≤ x i)
    (hβ : ContinuousOn β U) (ha : ContinuousOn a U) {G : (I → ℝ) → ℝ} (hG : ContDiff ℝ 2 G)
    {MG D₁ D₂ : ℝ} (hMG : ∀ x, |G x| ≤ MG) (hG1 : ∀ x i, |stateFirst G x i| ≤ D₁)
    (hG2 : ∀ x i k, |stateSecond G x i k| ≤ D₂)
    (hdom : ∀ x ∈ U, ∀ i ∈ floor, x i = 0 → stateFirst G x i = 0) {MH : ℝ} (hMH0 : 0 ≤ MH)
    (hMH : ∀ x ∈ U, |gen β a G x| ≤ MH) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ δ → |gen β a G x - gen β a G y| ≤ ε)
    (hball : ∀ᵐ ω ∂μ, ∀ u, c ≤ u → u ≤ τ ω → dist (S.X u ω) (S.X c ω) ≤ δ)
    {A : Set Ω} (hA : MeasurableSet[ℱ c] A) (hAU : ∀ ω ∈ A, S.X c ω ∈ U) {t r : ℝ≥0}
    (hr : r ∈ Ioc c (c + t)) :
    |(∫ ω in A, (if r ≤ τ ω then G (S.X r ω) else 0) ∂μ) - ∫ ω in A, G (S.X c ω) ∂μ -
        ((r : ℝ) - c) * ∫ ω in A, gen β a G (S.X c ω) ∂μ| ≤
      ((r : ℝ) - c) * (ε * μ.real A + 2 * MH * μ.real (A ∩ exitEvent τ c t)) +
        |MG| * μ.real (A ∩ exitEvent τ c t) := by
  have hAm : MeasurableSet A := ℱ.le c A hA
  have hτm := stopping_measurable W.stopping
  have hcr : c ≤ r := hr.1.le
  have hrt : r ≤ c + t := hr.2
  have hE : MeasurableSet (exitEvent τ c t) := measurableSet_lt hτm measurable_const
  set H := gen β a G
  have hHc : ContinuousOn H U := by
    have h1 : ∀ i, ContinuousOn (fun x ↦ stateFirst G x i * β x i) U := fun i ↦
      (stateFirst_continuous hG i).continuousOn.mul ((continuous_apply i).comp_continuousOn hβ)
    have h2 : ∀ i k, ContinuousOn (fun x ↦ stateSecond G x i k * a x i k) U := fun i k ↦
      (stateSecond_continuous hG i k).continuousOn.mul
        ((continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn ha))
    exact (continuousOn_finsetSum _ fun i _ ↦ h1 i).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
        continuousOn_finsetSum _ fun k _ ↦ h2 i k))
  set H' : (I → ℝ) → ℝ := fun x ↦ if x ∈ U then H x else 0
  have hH'm : Measurable H' := closed_piece_measurable hUc hHc
  have hHA : ∀ ω ∈ A, H (S.X c ω) = H' (S.X c ω) := fun ω hω ↦ by
    simp only [H', hAU ω hω, ite_true]
  have hXc : Measurable (S.X c) := ((S.adapted c).mono (ℱ.le c)).measurable
  have hGm : ∀ ρ : Ω → ℝ≥0, Measurable ρ → Integrable (fun ω ↦ G (S.X (ρ ω) ω)) μ := fun ρ hρ ↦
    Integrable.of_bound (C := MG) (hG.continuous.measurable.comp
      (S.stopped_measurable hρ)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hMG _))
  -- the second Dynkin identity on the window ending at `r`
  have hD := dynkin S (W.restrict hcr) hcT hfloorU hβ ha hG hMG hG1 hG2 hdom hA
  have hgI := gen_integrable S (W.restrict hcr) hcT hfloorU hβ ha hG hMG hG1 hG2 hdom
  -- the read at `r` against the read stopped at `r`
  have hi1 := hGm (fun ω ↦ min (τ ω) r) (hτm.min measurable_const)
  have hi2 : Integrable (fun ω ↦ if r ≤ τ ω then (0 : ℝ) else G (S.X (τ ω) ω)) μ := by
    refine Integrable.of_bound (C := |MG|) ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (Measurable.ite (measurableSet_le measurable_const hτm) measurable_const
        (hG.continuous.measurable.comp (S.stopped_measurable hτm))).aestronglyMeasurable
    · split_ifs
      · rw [norm_zero]; exact abs_nonneg _
      · rw [Real.norm_eq_abs]; exact (hMG _).trans (le_abs_self _)
  have h6 : (∫ ω in A, (if r ≤ τ ω then G (S.X r ω) else 0) ∂μ) =
      (∫ ω in A, G (S.X (min (τ ω) r) ω) ∂μ) -
        ∫ ω in A, (if r ≤ τ ω then 0 else G (S.X (τ ω) ω)) ∂μ := by
    rw [← integral_sub hi1.integrableOn hi2.integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hrτ : r ≤ τ ω
    · simp only [hrτ, ite_true, min_eq_right hrτ, sub_zero]
    · simp only [hrτ, ite_false, min_eq_left (le_of_lt (not_le.mp hrτ)), sub_self]
  have h6b : |∫ ω in A, (if r ≤ τ ω then 0 else G (S.X (τ ω) ω)) ∂μ| ≤
      |MG| * μ.real (A ∩ exitEvent τ c t) := by
    have hbd : ∀ᵐ ω ∂(μ.restrict A), ‖(if r ≤ τ ω then (0 : ℝ) else G (S.X (τ ω) ω))‖ ≤
        (exitEvent τ c t).indicator (fun _ ↦ |MG|) ω := by
      refine Eventually.of_forall fun ω ↦ ?_
      by_cases hrτ : r ≤ τ ω
      · simp only [hrτ, ite_true, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
      · have hex : ω ∈ exitEvent τ c t := (not_le.mp hrτ).trans_le hrt
        simp only [hrτ, ite_false, indicator_of_mem hex, Real.norm_eq_abs]
        exact (hMG _).trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_const |MG|).indicator hE).integrableOn
      hbd).trans (le_of_eq ?_)
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def,
      Measure.restrict_apply hE, inter_comm, ← measureReal_def]
  -- the generator integral against its value at the cut
  have hH'I : Integrable (fun ω ↦ H' (S.X c ω)) μ := by
    refine Integrable.of_bound (C := MH) (hH'm.comp hXc).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [H', Real.norm_eq_abs]
    split_ifs with hx
    · exact hMH _ hx
    · rw [abs_zero]; exact hMH0
  have hHcut : ∫ ω in A, H (S.X c ω) ∂μ = ∫ ω in A, H' (S.X c ω) ∂μ :=
    setIntegral_congr_fun hAm fun ω hω ↦ hHA ω hω
  have h5 : |(∫ ω in A, ∫ u in Ioc c (min (τ ω) r), H (S.X u ω) ∂timeMeasure ∂μ) -
      ((r : ℝ) - c) * ∫ ω in A, H (S.X c ω) ∂μ| ≤
        ((r : ℝ) - c) * (ε * μ.real A + 2 * MH * μ.real (A ∩ exitEvent τ c t)) := by
    rw [hHcut, ← integral_const_mul, ← integral_sub hgI.integrableOn
      (hH'I.const_mul _).integrableOn, ← Real.norm_eq_abs]
    have hfin : timeMeasure (Ioc c r) < ⊤ := measure_Ioc_lt_top
    have hbd : ∀ᵐ ω ∂(μ.restrict A), ‖(∫ u in Ioc c (min (τ ω) r), H (S.X u ω) ∂timeMeasure) -
        ((r : ℝ) - c) * H' (S.X c ω)‖ ≤
          ((r : ℝ) - c) * ε + (exitEvent τ c t).indicator (fun _ ↦ ((r : ℝ) - c) * (2 * MH)) ω := by
      filter_upwards [ae_restrict_mem hAm, ae_restrict_of_ae W.local_ae,
        ae_restrict_of_ae hball] with ω hωA hω hb
      obtain ⟨hU, -⟩ := hω
      have hXcU := hAU ω hωA
      rw [← hHA ω hωA]
      have hrc : (0 : ℝ) ≤ (r : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hcr)
      by_cases hex : ω ∈ exitEvent τ c t
      · rw [indicator_of_mem hex]
        have hΦ : ‖∫ u in Ioc c (min (τ ω) r), H (S.X u ω) ∂timeMeasure‖ ≤ MH * ((r : ℝ) - c) := by
          rcases eq_or_lt_of_le (W.cut_le ω) with he | hlt
          · rw [← he, min_eq_left hcr, Ioc_self, Measure.restrict_empty, integral_zero_measure,
              norm_zero]
            exact mul_nonneg hMH0 hrc
          · refine (norm_setIntegral_le_of_norm_le_const (C := MH) (measure_Ioc_lt_top)
              fun u hu ↦ ?_).trans ?_
            · rw [Real.norm_eq_abs]
              exact hMH _ (hU hlt u hu.1.le (hu.2.trans (min_le_left _ _)))
            · rw [timeMeasure_real_Ioc (le_min (W.cut_le ω) hcr)]
              refine mul_le_mul_of_nonneg_left ?_ hMH0
              have : ((min (τ ω) r : ℝ≥0) : ℝ) ≤ r := by exact_mod_cast min_le_right _ _
              linarith
        calc ‖(∫ u in Ioc c (min (τ ω) r), H (S.X u ω) ∂timeMeasure) - ((r : ℝ) - c) *
              H (S.X c ω)‖ ≤ ‖∫ u in Ioc c (min (τ ω) r), H (S.X u ω) ∂timeMeasure‖ +
                ‖((r : ℝ) - c) * H (S.X c ω)‖ := norm_sub_le _ _
          _ ≤ MH * ((r : ℝ) - c) + ((r : ℝ) - c) * MH := by
              refine add_le_add hΦ ?_
              rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hrc, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hMH _ hXcU) hrc
          _ ≤ ((r : ℝ) - c) * ε + ((r : ℝ) - c) * (2 * MH) := by nlinarith
      · rw [indicator_of_notMem hex, add_zero]
        have hτr : r ≤ τ ω := hrt.trans (not_lt.mp hex)
        have hlt : c < τ ω := hr.1.trans_le hτr
        rw [min_eq_right hτr]
        have hint : IntegrableOn (fun u ↦ H (S.X u ω)) (Ioc c r) timeMeasure :=
          window_integrableOn (S.continuous ω) (fun s h1 h2 ↦ hU hlt s h1 (h2.trans hτr)) hHc
        have hconst : ((r : ℝ) - c) * H (S.X c ω) = ∫ u in Ioc c r, H (S.X c ω) ∂timeMeasure := by
          rw [setIntegral_const, smul_eq_mul, timeMeasure_real_Ioc hcr]
        rw [hconst, ← integral_sub hint (integrableOn_const (measure_Ioc_lt_top).ne)]
        refine (norm_setIntegral_le_of_norm_le_const (C := ε) measure_Ioc_lt_top
          fun u hu ↦ ?_).trans (le_of_eq ?_)
        · rw [Real.norm_eq_abs]
          exact hδ _ (hU hlt u hu.1.le (hu.2.trans hτr)) _ hXcU (hb u hu.1.le (hu.2.trans hτr))
        · rw [timeMeasure_real_Ioc hcr, mul_comm]
    have hk : Integrable (fun _ : Ω ↦ ((r : ℝ) - c) * ε) (μ.restrict A) := integrable_const _
    have hm : Integrable ((exitEvent τ c t).indicator fun _ ↦ ((r : ℝ) - c) * (2 * MH))
        (μ.restrict A) := (integrable_const _).indicator hE
    refine (norm_integral_le_of_norm_le (hk.add hm) hbd).trans (le_of_eq ?_)
    rw [Pi.add_def, integral_add hk hm, integral_indicator hE, integral_const, setIntegral_const]
    simp only [smul_eq_mul, measureReal_def, Measure.restrict_apply hE, Measure.restrict_apply_univ]
    rw [inter_comm]
    ring
  rw [h6]
  have hD' : (∫ ω in A, G (S.X (min (τ ω) r) ω) ∂μ) = (∫ ω in A, G (S.X c ω) ∂μ) +
      ∫ ω in A, ∫ u in Ioc c (min (τ ω) r), H (S.X u ω) ∂timeMeasure ∂μ := by
    rw [← hD]; ring
  rw [hD']
  calc |(∫ ω in A, G (S.X c ω) ∂μ) + (∫ ω in A, ∫ u in Ioc c (min (τ ω) r), H (S.X u ω)
          ∂timeMeasure ∂μ) - (∫ ω in A, (if r ≤ τ ω then 0 else G (S.X (τ ω) ω)) ∂μ) -
          ∫ ω in A, G (S.X c ω) ∂μ - ((r : ℝ) - c) * ∫ ω in A, H (S.X c ω) ∂μ|
      = |((∫ ω in A, ∫ u in Ioc c (min (τ ω) r), H (S.X u ω) ∂timeMeasure ∂μ) -
          ((r : ℝ) - c) * ∫ ω in A, H (S.X c ω) ∂μ) -
          ∫ ω in A, (if r ≤ τ ω then 0 else G (S.X (τ ω) ω)) ∂μ| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add h5 h6b)

include W in
/-- **The twice-applied Dynkin expansion with its remainder** (see the module docstring). -/
theorem expansion {t : ℝ≥0} (hct : c + t ≤ T) (hUc : IsClosed U)
    (hfloorU : ∀ x ∈ U, ∀ i ∈ floor, 0 ≤ x i) (hβ : ContinuousOn β U) (ha : ContinuousOn a U)
    {f φ G : (I → ℝ) → ℝ} (hf : Measurable f) {Mf : ℝ} (hMf : ∀ x, |f x| ≤ Mf)
    (hφ : ContDiff ℝ 2 φ) {Mφ C₁ C₂ : ℝ} (hMφ : ∀ x, |φ x| ≤ Mφ)
    (hφ1 : ∀ x i, |stateFirst φ x i| ≤ C₁) (hφ2 : ∀ x i k, |stateSecond φ x i k| ≤ C₂)
    (hfφ : ∀ x ∈ U, f x = φ x) (hGφ : ∀ x ∈ U, G x = gen β a φ x)
    (hdomφ : ∀ x ∈ U, ∀ i ∈ floor, x i = 0 → stateFirst φ x i = 0)
    (hG : ContDiff ℝ 2 G) {MG D₁ D₂ : ℝ} (hMG : ∀ x, |G x| ≤ MG)
    (hG1 : ∀ x i, |stateFirst G x i| ≤ D₁) (hG2 : ∀ x i k, |stateSecond G x i k| ≤ D₂)
    (hdomG : ∀ x ∈ U, ∀ i ∈ floor, x i = 0 → stateFirst G x i = 0) {MH : ℝ} (hMH0 : 0 ≤ MH)
    (hMH : ∀ x ∈ U, |gen β a G x| ≤ MH) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ δ → |gen β a G x - gen β a G y| ≤ ε)
    (hball : ∀ᵐ ω ∂μ, ∀ u, c ≤ u → u ≤ τ ω → dist (S.X u ω) (S.X c ω) ≤ δ)
    {A : Set Ω} (hA : MeasurableSet[ℱ c] A) (hAU : ∀ ω ∈ A, S.X c ω ∈ U) :
    |∫ ω in A, f (S.X (c + t) ω) ∂μ - ((∫ ω in A, f (S.X c ω) ∂μ) +
        t * (∫ ω in A, G (S.X c ω) ∂μ) + (t : ℝ) ^ 2 / 2 * ∫ ω in A, gen β a G (S.X c ω) ∂μ)| ≤
      (t : ℝ) ^ 2 / 2 * (ε * μ.real A + 2 * MH * μ.real (A ∩ exitEvent τ c t)) +
        t * |MG| * μ.real (A ∩ exitEvent τ c t) + 2 * Mf * μ.real (A ∩ exitEvent τ c t) := by
  have hAm : MeasurableSet A := ℱ.le c A hA
  have hcT : c ≤ T := le_self_add.trans hct
  set e := μ.real (A ∩ exitEvent τ c t)
  set gA := ∫ ω in A, G (S.X c ω) ∂μ
  set hA' := ∫ ω in A, gen β a G (S.X c ω) ∂μ
  have h1 := actual_vs_stopped S W hf hMf hφ.continuous hMφ hfφ hAm hAU t
  have h2 := first_application S (W.restrict (le_self_add : c ≤ c + t)) hcT hfloorU hβ ha hφ hMφ
    hφ1 hφ2 hGφ hdomφ hA
  obtain ⟨h3, hΨ⟩ := window_fubini S W hG.continuous hMG (A := A) t
  set Ψ := fun r ↦ ∫ ω in A, (if r ≤ τ ω then G (S.X r ω) else 0) ∂μ
  have hfin := timeMeasure_Ioc_finite c (c + t)
  have hpI : IntegrableOn (fun r : ℝ≥0 ↦ gA + ((r : ℝ) - c) * hA') (Ioc c (c + t)) timeMeasure :=
    ((continuous_const.add ((NNReal.continuous_coe.sub continuous_const).mul continuous_const)
      ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hbI : IntegrableOn (fun r : ℝ≥0 ↦ ((r : ℝ) - c) * (ε * μ.real A + 2 * MH * e) +
      |MG| * e) (Ioc c (c + t)) timeMeasure :=
    ((((NNReal.continuous_coe.sub continuous_const).mul continuous_const).add continuous_const
      ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hlin : ∀ K : ℝ, Integrable (fun r : ℝ≥0 ↦ ((r : ℝ) - c) * K)
      (timeMeasure.restrict (Ioc c (c + t))) := fun K ↦
    (((NNReal.continuous_coe.sub continuous_const).mul continuous_const).continuousOn
      |>.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hpow := integral_pow_cut (le_self_add : c ≤ c + t) 1
  simp only [pow_one] at hpow
  have hpow' : ∀ K : ℝ, ∫ r in Ioc c (c + t), ((r : ℝ) - c) * K ∂timeMeasure =
      (t : ℝ) ^ 2 / 2 * K := fun K ↦ by
    rw [integral_mul_const, hpow]
    push_cast
    ring
  have hT : (timeMeasure.restrict (Ioc c (c + t))).real univ = t := by
    simp only [measureReal_def, Measure.restrict_apply_univ]
    rw [← measureReal_def, timeMeasure_real_Ioc le_self_add]
    push_cast
    ring
  have hp : ∫ r in Ioc c (c + t), (gA + ((r : ℝ) - c) * hA') ∂timeMeasure =
      t * gA + (t : ℝ) ^ 2 / 2 * hA' := by
    rw [integral_add (f := fun _ ↦ gA) (g := fun r : ℝ≥0 ↦ ((r : ℝ) - c) * hA')
      (integrable_const _) (hlin hA'), integral_const, hpow', smul_eq_mul, hT]
  have hb : ∫ r in Ioc c (c + t), (((r : ℝ) - c) * (ε * μ.real A + 2 * MH * e) + |MG| * e)
      ∂timeMeasure = (t : ℝ) ^ 2 / 2 * (ε * μ.real A + 2 * MH * e) + t * |MG| * e := by
    rw [integral_add (f := fun r : ℝ≥0 ↦ ((r : ℝ) - c) * (ε * μ.real A + 2 * MH * e))
      (g := fun _ ↦ |MG| * e) (hlin _) (integrable_const _), integral_const, hpow',
      smul_eq_mul, hT]
    ring
  have h4 : |(∫ r in Ioc c (c + t), Ψ r ∂timeMeasure) - (t * gA + (t : ℝ) ^ 2 / 2 * hA')| ≤
      (t : ℝ) ^ 2 / 2 * (ε * μ.real A + 2 * MH * e) + t * |MG| * e := by
    rw [← hp, ← integral_sub hΨ hpI, ← hb, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hbI ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs]
    have h := second_application S W hcT hUc hfloorU hβ ha hG hMG hG1 hG2 hdomG hMH0 hMH hε hδ
      hball hA hAU hr
    calc |Ψ r - (gA + ((r : ℝ) - c) * hA')| = |Ψ r - gA - ((r : ℝ) - c) * hA'| := by ring_nf
      _ ≤ _ := h
  have h5 : ∫ ω in A, f (S.X c ω) ∂μ = ∫ ω in A, φ (S.X c ω) ∂μ :=
    setIntegral_congr_fun hAm fun ω hω ↦ hfφ _ (hAU ω hω)
  rw [h3] at h2
  rw [h5]
  calc |∫ ω in A, f (S.X (c + t) ω) ∂μ - ((∫ ω in A, φ (S.X c ω) ∂μ) + t * gA +
        (t : ℝ) ^ 2 / 2 * hA')|
      = |(∫ ω in A, f (S.X (c + t) ω) ∂μ - ∫ ω in A, φ (S.X (min (τ ω) (c + t)) ω) ∂μ) +
          ((∫ r in Ioc c (c + t), Ψ r ∂timeMeasure) - (t * gA + (t : ℝ) ^ 2 / 2 * hA'))| := by
        congr 1
        linarith
    _ ≤ 2 * Mf * e + ((t : ℝ) ^ 2 / 2 * (ε * μ.real A + 2 * MH * e) + t * |MG| * e) :=
        (abs_add_le _ _).trans (add_le_add h1 h4)
    _ = _ := by ring

end expansion

end
end MindFormal.A783TwiceDynkin
