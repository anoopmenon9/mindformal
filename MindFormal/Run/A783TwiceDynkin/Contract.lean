import MindFormal.Run.A783TwiceDynkin.Native
set_option linter.style.header false

/-! **H01 — the native multicoordinate reflected twice-Dynkin short-time bounded-read mean
expansion.**

*Takes.* A complete native experiment `E` with only the activity coordinates reflected
(`A674GeneralNoise.FloorOnly E`), finitely many original sources, a member `a`, a cut `c` and a
local `Protocol` after it for `m > 0` units of time: one constant input, a preparation event `P`
known at the cut on which the state lies in a compact `K` and the focus pulse is a binary `mode`,
and a compact physical `U` holding the `δ`-neighborhood of `K` on which every focus guard is
negative. A bounded measurable read `f`, a globally C² bounded `φ` equal to `f` on `U`, and a
globally C² bounded `G` equal to the generator image of `φ` on `U`; both with vanishing normal
derivative on the activity faces met in `U` (the printed domain premise).

*Provides* (`h01`). For every `ε > 0` there is `t₀ > 0` such that for `0 < t ≤ t₀` and every
event `A ⊆ P` known at the cut,
`|E_A f(x_{c+t}) − (E_A f(x_c) + t E_A G(x_c) + t²/2 E_A 𝓛G(x_c))| ≤ ε t² μ(A)`,
with `𝓛` the generator of the member's drift and squared loading at the protocol's input and
mode, all expectations taken on the native path itself.

*Proved scope.* The whole native equation on every path: the drift, the loading and the floor
push are the experiment's own; the window, its exits and the merged native windows are derived;
the coefficients' continuity on `U` comes from the member's admission. No coefficient bound, cap
or extension is assumed.

*Instantiation.* A consumer builds a `Protocol` from its printed local hypotheses, chooses the
bump-modified `φ`, `G` of its read, and reads the expansion off `h01`; the coefficient
`𝓛G(x_c)` is the closed-form generator computation of the consumer's read. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {a : A} {c m : ℝ≥0}

omit [Countable J] in
/-- A smaller neighborhood radius keeps the protocol. -/
def Protocol.shrink (Q : Protocol E a c m) (δ' : ℝ≥0) (hδ' : 0 < δ') (hle : δ' ≤ Q.δ) :
    Protocol E a c m :=
  { Q with
    δ := δ'
    δ_pos := hδ'
    margin := fun x hx y hy ↦ Q.margin x hx y (hy.trans (by exact_mod_cast hle)) }

omit [Countable J] in
/-- **The window drift is continuous on `U`**, from the member's admission. -/
theorem Protocol.drift_continuousOn (Q : Protocol E a c m) : ContinuousOn Q.drift Q.U := by
  have hreg := extendMindData_regular _ (E.admitted a).physical_regular
  have hc : Continuous fun x : MindState (Fin (N a)) (n a) (V a) (Λ a) ↦
      assembledDrift (extendMindData (E.observed.member a).drift) Q.input Q.mode x :=
    (assembledDrift_localLipschitz _ hreg).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  refine hc.continuousOn.congr fun x hx ↦ ?_
  exact (extendMindData_drift_eq _ _ _ x Q.input_nonneg Q.mode_binary
    fun i l ↦ (Q.physical x hx).2 i l).symm

omit [Countable J] in
/-- **The loading is continuous on `U`**, from the member's admission. -/
theorem Protocol.amplitude_continuousOn (Q : Protocol E a c m) (i : Coord N n V Λ a) (j : J) :
    ContinuousOn (fun x ↦ (E.observed.member a).amplitude (x, Q.input, Q.mode) i j) Q.U := by
  obtain ⟨R₀, hR₀⟩ := Q.U_compact.isBounded.subset_closedBall 0
  set R : ℝ := max (max R₀ 1) (max ‖Q.input‖ ‖Q.mode‖)
  have hR : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨K, hK⟩ := (E.admitted a).amplitude_lipschitz R hR
  have hmaps : MapsTo (fun x ↦ ((x, Q.input, Q.mode) : InstanceArguments (N a) (n a) (V a) (Λ a)))
      Q.U (instanceArgumentDomain ∩ Metric.closedBall 0 R) := by
    intro x hx
    refine ⟨⟨Q.physical x hx, Q.input_nonneg, Q.mode_binary⟩, ?_⟩
    have hx' : ‖x‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hx)
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    exact max_le (hx'.trans ((le_max_left _ _).trans (le_max_left _ _)))
      (max_le ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))
  have hrows := hK.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
  refine ((hilbertLoading_coordinate_continuous i j).comp_continuousOn hrows).congr
    fun x _ ↦ ?_
  exact ((E.admitted a).coordinate _ i j).symm

omit [Countable J] in
/-- **The window covariance is continuous on `U`.** -/
theorem Protocol.cov_continuousOn [Fintype J] (Q : Protocol E a c m) :
    ContinuousOn Q.cov Q.U :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦
    continuousOn_finsetSum _ fun j _ ↦
      (Q.amplitude_continuousOn i j).mul (Q.amplitude_continuousOn k j)

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
/-- The generator image of a C² read is continuous where the coefficients are. -/
theorem gen_continuousOn {I : Type*} [Fintype I] [DecidableEq I] {U : Set (I → ℝ)}
    {β : (I → ℝ) → I → ℝ} {α : (I → ℝ) → I → I → ℝ} (hβ : ContinuousOn β U)
    (hα : ContinuousOn α U) {G : (I → ℝ) → ℝ} (hG : ContDiff ℝ 2 G) :
    ContinuousOn (gen β α G) U := by
  have h1 : ∀ i, ContinuousOn (fun x ↦ stateFirst G x i * β x i) U := fun i ↦
    (stateFirst_continuous hG i).continuousOn.mul ((continuous_apply i).comp_continuousOn hβ)
  have h2 : ∀ i k, ContinuousOn (fun x ↦ stateSecond G x i k * α x i k) U := fun i k ↦
    (stateSecond_continuous hG i k).continuousOn.mul
      ((continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn hα))
  exact (continuousOn_finsetSum _ fun i _ ↦ h1 i).add
    (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun k _ ↦ h2 i k))

omit mΩ [Fintype A] [Countable J] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
/-- **Moving an integral to a smaller event where the integrands agree off `F`.** -/
theorem transfer {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {g₁ g₂ : Ω → ℝ} {A A' F : Set Ω}
    (hA'm : MeasurableSet A') (hFm : MeasurableSet F) (hA' : A' ⊆ A)
    (hg₁ : IntegrableOn g₁ A μ) (hg₂ : IntegrableOn g₂ A' μ) {M : ℝ} (hM : 0 ≤ M)
    (h₁ : ∀ ω ∈ A, |g₁ ω| ≤ M) (h₂ : ∀ ω ∈ A', |g₂ ω| ≤ M)
    (hagree : ∀ ω ∈ A, ω ∉ F → ω ∈ A' ∧ g₁ ω = g₂ ω) :
    |(∫ ω in A, g₁ ω ∂μ) - ∫ ω in A', g₂ ω ∂μ| ≤ 2 * M * μ.real F := by
  have hi : IntegrableOn (A'.indicator g₂) A μ := (hg₂.integrable_indicator hA'm).integrableOn
  have he : ∫ ω in A', g₂ ω ∂μ = ∫ ω in A, A'.indicator g₂ ω ∂μ := by
    rw [setIntegral_indicator hA'm, inter_eq_right.mpr hA']
  have hhi : IntegrableOn (fun ω ↦ g₁ ω - A'.indicator g₂ ω) A μ := hg₁.sub hi
  rw [he, ← integral_sub hg₁ hi, ← integral_inter_add_sdiff hFm hhi]
  have h0 : ∫ ω in A \ F, (g₁ ω - A'.indicator g₂ ω) ∂μ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
      obtain ⟨h1, h2⟩ := hagree ω hω.1 hω.2
      rw [indicator_of_mem h1, h2, sub_self]
  rw [h0, add_zero, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := 2 * M) (measure_lt_top _ _)
    fun ω hω ↦ ?_).trans ?_
  · rw [Real.norm_eq_abs]
    have hind : |A'.indicator g₂ ω| ≤ M := by
      by_cases h : ω ∈ A'
      · rw [indicator_of_mem h]; exact h₂ ω h
      · rw [indicator_of_notMem h, abs_zero]; exact hM
    calc |g₁ ω - A'.indicator g₂ ω| ≤ |g₁ ω| + |A'.indicator g₂ ω| := abs_sub _ _
      _ ≤ M + M := add_le_add (h₁ ω hω.1) hind
      _ = 2 * M := by ring
  · exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) (by linarith)

omit [Fintype A] [Countable J] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
/-- The bookkeeping of the four moved integrals around the window's expansion. -/
theorem combine {a1 a2 a3 a4 b1 b2 b3 b4 t R Mf MG MH μF : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (T1 : |a1 - b1| ≤ 2 * Mf * μF) (T2 : |a2 - b2| ≤ 2 * Mf * μF)
    (T3 : |a3 - b3| ≤ 2 * |MG| * μF) (T4 : |a4 - b4| ≤ 2 * MH * μF)
    (hR : |b1 - (b2 + t * b3 + t ^ 2 / 2 * b4)| ≤ R) :
    |a1 - (a2 + t * a3 + t ^ 2 / 2 * a4)| ≤ R + (4 * Mf + 2 * |MG| + MH) * μF := by
  have e1 : |t * (a3 - b3)| ≤ 2 * |MG| * μF := by
    rw [abs_mul, abs_of_nonneg ht0]
    nlinarith [mul_le_mul_of_nonneg_right ht1 (abs_nonneg (a3 - b3))]
  have e2 : |t ^ 2 / 2 * (a4 - b4)| ≤ MH * μF := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have ht2 : t ^ 2 / 2 ≤ 1 / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ht2 (abs_nonneg (a4 - b4))]
  obtain ⟨h1, h1'⟩ := abs_le.mp T1
  obtain ⟨h2, h2'⟩ := abs_le.mp T2
  obtain ⟨h3, h3'⟩ := abs_le.mp e1
  obtain ⟨h4, h4'⟩ := abs_le.mp e2
  obtain ⟨h5, h5'⟩ := abs_le.mp hR
  rw [abs_le]
  constructor <;> nlinarith

section contract
variable [Fintype J] (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S)
  (floor : A674GeneralNoise.FloorOnly E) (Q : Protocol E a c m)

omit [Countable J] in
include hnull floor in
/-- **The expansion on one native window**, with the window's early end as an error term. -/
theorem h01_step (w : E.observed.EquationWindow hB (c + m)) (hm : 0 < m)
    {f φ G : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ}
    (hf : Measurable f) {Mf : ℝ} (hMf : ∀ x, |f x| ≤ Mf)
    (hφ : ContDiff ℝ 2 φ) {Mφ C₁ C₂ : ℝ} (hMφ : ∀ x, |φ x| ≤ Mφ)
    (hφ1 : ∀ x i, |stateFirst φ x i| ≤ C₁) (hφ2 : ∀ x i k, |stateSecond φ x i k| ≤ C₂)
    (hfφ : ∀ x ∈ Q.U, f x = φ x) (hGφ : ∀ x ∈ Q.U, G x = gen Q.drift Q.cov φ x)
    (hdomφ : ∀ x ∈ Q.U, ∀ i ∈ activityCoords a, x i = 0 → stateFirst φ x i = 0)
    (hG : ContDiff ℝ 2 G) {MG D₁ D₂ : ℝ} (hMG : ∀ x, |G x| ≤ MG)
    (hG1 : ∀ x i, |stateFirst G x i| ≤ D₁) (hG2 : ∀ x i k, |stateSecond G x i k| ≤ D₂)
    (hdomG : ∀ x ∈ Q.U, ∀ i ∈ activityCoords a, x i = 0 → stateFirst G x i = 0)
    {MH Mβ Sa : ℝ} (hMH0 : 0 ≤ MH) (hMH : ∀ x ∈ Q.U, |gen Q.drift Q.cov G x| ≤ MH)
    (hβb : ∀ x ∈ Q.U, ∀ i, |Q.drift x i| ≤ Mβ) (hSa : 0 ≤ Sa)
    (haS : ∀ x ∈ Q.U, ∀ i, Q.cov x i i ≤ Sa)
    {ε : ℝ} (hε : 0 ≤ ε) {δ₁ : ℝ≥0} (hδ₁ : 0 < δ₁) (hδ₁Q : δ₁ ≤ Q.δ)
    (hδ : ∀ x ∈ Q.U, ∀ y ∈ Q.U, dist x y ≤ δ₁ →
      |gen Q.drift Q.cov G x - gen Q.drift Q.cov G y| ≤ ε)
    {t : ℝ≥0} (ht0 : 0 < t) (htm : t ≤ m) (ht1 : t ≤ 1) (htβ : 2 * Mβ * t ≤ (δ₁ : ℝ) / 2)
    {A : Set Ω} (hA : MeasurableSet[ℱ c] A) (hAP : A ⊆ Q.P) :
    |∫ ω in A, f (E.observed.path a (c + t) ω) ∂μ - ((∫ ω in A, f (E.observed.path a c ω) ∂μ) +
        t * (∫ ω in A, G (E.observed.path a c ω) ∂μ) +
        (t : ℝ) ^ 2 / 2 * ∫ ω in A, gen Q.drift Q.cov G (E.observed.path a c ω) ∂μ)| ≤
      (t : ℝ) ^ 2 / 2 * ε * μ.real A + (MH + |MG| + 2 * Mf) *
        (Fintype.card (Coord N n V Λ a) * (15 * Sa ^ 3 * (t : ℝ) ^ 3 * μ.real A /
          ((min (δ₁ / 4) 1 : ℝ≥0) : ℝ) ^ 6)) +
        (2 * MH + 3 * |MG| + 6 * Mf) * μ.real {ω | w.time ω < c + t} := by
  have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hUc : IsClosed Q.U := Q.U_compact.isClosed
  have hfloorU : ∀ x ∈ Q.U, ∀ i ∈ activityCoords a, 0 ≤ x i := by
    rintro x hx _ ⟨j, rfl⟩
    exact (Q.physical x hx).1 j
  have hβ := Q.drift_continuousOn
  have ha := Q.cov_continuousOn
  have hHc := gen_continuousOn hβ ha hG
  have hct : c + t ≤ c + m := add_le_add le_rfl htm
  have hAm : MeasurableSet A := ℱ.le c A hA
  have hFm : MeasurableSet {ω | w.time ω < c + t} :=
    measurableSet_lt (stopping_measurable w.stopping) measurable_const
  have hA'c : MeasurableSet[ℱ c] (A ∩ {ω | c ≤ w.time ω}) := by
    refine hA.inter ?_
    convert (w.stopping.measurableSet_lt c).compl using 1
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, WithTop.coe_lt_coe, not_lt]
  have hA'm : MeasurableSet (A ∩ {ω | c ≤ w.time ω}) := ℱ.le c _ hA'c
  have hA'A : A ∩ {ω | c ≤ w.time ω} ⊆ A := inter_subset_left
  have hX : ∀ s ω, s ≤ w.time ω →
      (windowSemimartingale E hnull w a).X s ω = E.observed.path a s ω :=
    fun s ω h ↦ by rw [windowSemimartingale_X, min_eq_left h]
  have hKU : ∀ ω ∈ A, E.observed.path a c ω ∈ Q.U := fun ω hω ↦
    Q.margin _ (Q.prep_state ω (hAP hω)) _ (by rw [dist_self]; exact Q.δ.coe_nonneg)
  have hAU : ∀ ω ∈ A ∩ {ω | c ≤ w.time ω}, (windowSemimartingale E hnull w a).X c ω ∈ Q.U :=
    fun ω hω ↦ by rw [hX c ω hω.2]; exact hKU ω hω.1
  have hout : ∀ ω ∈ A, ω ∉ {ω | w.time ω < c + t} →
      ω ∈ A ∩ {ω | c ≤ w.time ω} ∧ c + t ≤ w.time ω := fun ω hω hF ↦ by
    have h : c + t ≤ w.time ω := not_lt.mp hF
    exact ⟨⟨hω, le_self_add.trans h⟩, h⟩
  -- the window after the cut, at the smaller radius
  have W := cutWindow hnull (Q.shrink δ₁ hδ₁ hδ₁Q) w 1 floor le_rfl
  have hball : ∀ᵐ ω ∂μ, ∀ u, c ≤ u →
      u ≤ cutEnd E hnull w a c m (Q.shrink δ₁ hδ₁ hδ₁Q).δ 1 (Q.shrink δ₁ hδ₁ hδ₁Q).P ω →
      dist ((windowSemimartingale E hnull w a).X u ω)
        ((windowSemimartingale E hnull w a).X c ω) ≤ (δ₁ : ℝ) := by
    refine Eventually.of_forall fun ω u hcu hu ↦ ?_
    rcases eq_or_lt_of_le (cutEnd_ge hnull (Q.shrink δ₁ hδ₁ hδ₁Q) w 1 ω) with he | hlt
    · rw [le_antisymm (hu.trans he.symm.le) hcu, dist_self]
      exact δ₁.coe_nonneg
    · exact (cutEnd_inside hnull (Q.shrink δ₁ hδ₁ hδ₁Q) w 1 hlt hcu hu).1
  have hexp := expansion (windowSemimartingale E hnull w a) W hct hUc hfloorU hβ ha hf hMf hφ
    hMφ hφ1 hφ2 hfφ hGφ hdomφ hG hMG hG1 hG2 hdomG hMH0 hMH hε hδ hball hA'c hAU
  have hex := exit_bound (windowSemimartingale E hnull w a) W hct hfloorU hβb hSa haS hδ₁
    one_pos htβ (fun ω u i h1 h2 ↦ cut_noise_le hnull (Q.shrink δ₁ hδ₁ hδ₁Q) w 1 ω u i h1 h2)
    (Fail := {ω | w.time ω < c + t}) hA'c
    (Eventually.of_forall fun ω hω hlt ↦
      cut_exit hnull (Q.shrink δ₁ hδ₁ hδ₁Q) w 1 one_pos hm ht0 htm (hAP hω.1) hlt)
  -- the four integrals moved from the window to the native path
  have hint : ∀ {g : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ} {M : ℝ}, Measurable g →
      (∀ x, |g x| ≤ M) → ∀ s, Integrable (fun ω ↦ g (E.observed.path a s ω)) μ ∧
        Integrable (fun ω ↦ g ((windowSemimartingale E hnull w a).X s ω)) μ := by
    intro g M hg hM s
    refine ⟨Integrable.of_bound (C := M) (hg.comp ((E.observed.adapted a s).mono
      (ℱ.le s)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hM _)),
      Integrable.of_bound (C := M) (hg.comp (((windowSemimartingale E hnull w a).adapted s).mono
      (ℱ.le s)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hM _))⟩
  have hMG' : ∀ x, |G x| ≤ |MG| := fun x ↦ (hMG x).trans (le_abs_self _)
  have T1 := transfer (μ := μ) hA'm hFm hA'A (hint hf hMf (c + t)).1.integrableOn
    (hint hf hMf (c + t)).2.integrableOn hMf0 (fun ω _ ↦ hMf _) (fun ω _ ↦ hMf _)
    fun ω hω hF ↦ ⟨(hout ω hω hF).1, by rw [hX _ ω (hout ω hω hF).2]⟩
  have T2 := transfer (μ := μ) hA'm hFm hA'A (hint hf hMf c).1.integrableOn
    (hint hf hMf c).2.integrableOn hMf0 (fun ω _ ↦ hMf _) (fun ω _ ↦ hMf _)
    fun ω hω hF ↦ ⟨(hout ω hω hF).1, by rw [hX _ ω (hout ω hω hF).1.2]⟩
  have T3 := transfer (μ := μ) hA'm hFm hA'A (hint hG.continuous.measurable hMG' c).1.integrableOn
    (hint hG.continuous.measurable hMG' c).2.integrableOn (abs_nonneg MG) (fun ω _ ↦ hMG' _)
    (fun ω _ ↦ hMG' _) fun ω hω hF ↦ ⟨(hout ω hω hF).1, by rw [hX _ ω (hout ω hω hF).1.2]⟩
  set H' : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ :=
    fun x ↦ if x ∈ Q.U then gen Q.drift Q.cov G x else 0
  have hH'm : Measurable H' := closed_piece_measurable hUc hHc
  have hH'b : ∀ x, |H' x| ≤ MH := fun x ↦ by
    simp only [H']
    split_ifs with hx
    · exact hMH x hx
    · rw [abs_zero]; exact hMH0
  have T4 := transfer (μ := μ) (g₁ := fun ω ↦ gen Q.drift Q.cov G (E.observed.path a c ω))
    (g₂ := fun ω ↦ gen Q.drift Q.cov G ((windowSemimartingale E hnull w a).X c ω))
    hA'm hFm hA'A
    ((hint hH'm hH'b c).1.integrableOn.congr_fun (fun ω hω ↦ by
      simp only [H', hKU ω hω, ite_true]) hAm)
    ((hint hH'm hH'b c).2.integrableOn.congr_fun (fun ω hω ↦ by
      simp only [H', hAU ω hω, ite_true]) hA'm) hMH0
    (fun ω hω ↦ hMH _ (hKU ω hω)) (fun ω hω ↦ hMH _ (hAU ω hω))
    fun ω hω hF ↦ ⟨(hout ω hω hF).1, by rw [hX _ ω (hout ω hω hF).1.2]⟩
  have hc := combine t.coe_nonneg (by exact_mod_cast ht1) T1 T2 T3 T4 hexp
  refine hc.trans ?_
  -- the window's remainder against the protocol's constants
  have hμ : μ.real (A ∩ {ω | c ≤ w.time ω}) ≤ μ.real A := measureReal_mono hA'A
  have he0 : 0 ≤ μ.real ((A ∩ {ω | c ≤ w.time ω}) ∩
      exitEvent (cutEnd E hnull w a c m (Q.shrink δ₁ hδ₁ hδ₁Q).δ 1 (Q.shrink δ₁ hδ₁ hδ₁Q).P)
        c t) := measureReal_nonneg
  have hXA : (Fintype.card (Coord N n V Λ a) : ℝ) * (15 * Sa ^ 3 * (t : ℝ) ^ 3 *
      μ.real (A ∩ {ω | c ≤ w.time ω}) / ((min (δ₁ / 4) 1 : ℝ≥0) : ℝ) ^ 6) ≤
      Fintype.card (Coord N n V Λ a) * (15 * Sa ^ 3 * (t : ℝ) ^ 3 * μ.real A /
        ((min (δ₁ / 4) 1 : ℝ≥0) : ℝ) ^ 6) := by
    gcongr
  have ht1' : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  have ht2 : (t : ℝ) ^ 2 ≤ 1 := by nlinarith [t.coe_nonneg]
  have hL0 : 0 ≤ MH + |MG| + 2 * Mf := by have := abs_nonneg MG; linarith
  have h1 : (t : ℝ) ^ 2 / 2 * ε * μ.real (A ∩ {ω | c ≤ w.time ω}) ≤
      (t : ℝ) ^ 2 / 2 * ε * μ.real A := by gcongr
  have hF0 : 0 ≤ μ.real {ω | w.time ω < c + t} := measureReal_nonneg
  have hel := hex.trans (add_le_add le_rfl hXA)
  nlinarith [mul_le_mul_of_nonneg_left hel hL0, mul_le_mul_of_nonneg_right ht2
    (mul_nonneg hMH0 he0), mul_le_mul_of_nonneg_right ht1'
    (mul_nonneg (abs_nonneg MG) he0)]

omit [Countable J] in
include hnull floor in
/-- **H01** (see the module docstring): the twice-Dynkin short-time mean expansion of a bounded
read along the native path, uniform over the events known at the cut inside the preparation. -/
theorem h01 (hm : 0 < m) {f φ G : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ}
    (hf : Measurable f) {Mf : ℝ} (hMf : ∀ x, |f x| ≤ Mf)
    (hφ : ContDiff ℝ 2 φ) {Mφ C₁ C₂ : ℝ} (hMφ : ∀ x, |φ x| ≤ Mφ)
    (hφ1 : ∀ x i, |stateFirst φ x i| ≤ C₁) (hφ2 : ∀ x i k, |stateSecond φ x i k| ≤ C₂)
    (hfφ : ∀ x ∈ Q.U, f x = φ x) (hGφ : ∀ x ∈ Q.U, G x = gen Q.drift Q.cov φ x)
    (hdomφ : ∀ x ∈ Q.U, ∀ i ∈ activityCoords a, x i = 0 → stateFirst φ x i = 0)
    (hG : ContDiff ℝ 2 G) {MG D₁ D₂ : ℝ} (hMG : ∀ x, |G x| ≤ MG)
    (hG1 : ∀ x i, |stateFirst G x i| ≤ D₁) (hG2 : ∀ x i k, |stateSecond G x i k| ≤ D₂)
    (hdomG : ∀ x ∈ Q.U, ∀ i ∈ activityCoords a, x i = 0 → stateFirst G x i = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → t ≤ t₀ → ∀ A : Set Ω, MeasurableSet[ℱ c] A →
      A ⊆ Q.P →
      |∫ ω in A, f (E.observed.path a (c + t) ω) ∂μ - ((∫ ω in A, f (E.observed.path a c ω) ∂μ) +
        t * (∫ ω in A, G (E.observed.path a c ω) ∂μ) +
        (t : ℝ) ^ 2 / 2 * ∫ ω in A, gen Q.drift Q.cov G (E.observed.path a c ω) ∂μ)| ≤
      ε * (t : ℝ) ^ 2 * μ.real A := by
  have hβ := Q.drift_continuousOn
  have ha := Q.cov_continuousOn
  have hHc := gen_continuousOn hβ ha hG
  obtain ⟨CH, hCH⟩ := Q.U_compact.exists_bound_of_continuousOn hHc
  obtain ⟨Cβ, hCβ⟩ := Q.U_compact.exists_bound_of_continuousOn hβ
  obtain ⟨Ca, hCa⟩ := Q.U_compact.exists_bound_of_continuousOn ha
  have hMH : ∀ x ∈ Q.U, |gen Q.drift Q.cov G x| ≤ max CH 0 := fun x hx ↦ by
    have h := hCH x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hβb : ∀ x ∈ Q.U, ∀ i, |Q.drift x i| ≤ max Cβ 0 := fun x hx i ↦ by
    have h := (norm_le_pi_norm (Q.drift x) i).trans (hCβ x hx)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have haS : ∀ x ∈ Q.U, ∀ i, Q.cov x i i ≤ max Ca 0 := fun x hx i ↦ by
    have h := ((norm_le_pi_norm (Q.cov x i) i).trans (norm_le_pi_norm (Q.cov x) i)).trans
      (hCa x hx)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  obtain ⟨δu, hδu, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (Q.U_compact.uniformContinuousOn_of_continuous hHc) ε hε
  have hδ₁ : 0 < min Q.δ (Real.toNNReal (δu / 2)) :=
    lt_min Q.δ_pos (Real.toNNReal_pos.mpr (by positivity))
  have hδ₁u : ((min Q.δ (Real.toNNReal (δu / 2)) : ℝ≥0) : ℝ) < δu := by
    have h := NNReal.coe_le_coe.mpr (min_le_right Q.δ (Real.toNNReal (δu / 2)))
    rw [Real.coe_toNNReal _ (by positivity)] at h
    linarith
  have hδ : ∀ x ∈ Q.U, ∀ y ∈ Q.U, dist x y ≤ (min Q.δ (Real.toNNReal (δu / 2)) : ℝ≥0) →
      |gen Q.drift Q.cov G x - gen Q.drift Q.cov G y| ≤ ε := fun x hx y hy hd ↦ by
    have h := hUC x hx y hy (hd.trans_lt hδ₁u)
    rw [Real.dist_eq] at h
    exact h.le
  set δ₁ : ℝ≥0 := min Q.δ (Real.toNNReal (δu / 2)) with hδ₁def
  set MH := max CH 0
  set Mβ := max Cβ 0
  set Sa := max Ca 0
  set L := MH + |MG| + 2 * Mf
  set C₀ : ℝ := Fintype.card (Coord N n V Λ a) * (15 * Sa ^ 3 / ((min (δ₁ / 4) 1 : ℝ≥0) : ℝ) ^ 6)
  have hMH0 : 0 ≤ MH := le_max_right _ _
  have hMβ0 : 0 ≤ Mβ := le_max_right _ _
  have hSa0 : 0 ≤ Sa := le_max_right _ _
  have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hL0 : 0 ≤ L := by have := abs_nonneg MG; linarith
  have hC₀ : 0 ≤ C₀ := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg hSa0 3)) (pow_nonneg (NNReal.coe_nonneg _) 6))
  have hd1 : 0 < (δ₁ : ℝ) / (4 * Mβ + 1) := div_pos (by exact_mod_cast hδ₁) (by linarith)
  have hd2 : 0 < ε / (2 * (L * C₀ + 1)) :=
    div_pos hε (by have := mul_nonneg hL0 hC₀; linarith)
  refine ⟨min (min m 1) (min (Real.toNNReal ((δ₁ : ℝ) / (4 * Mβ + 1)))
      (Real.toNNReal (ε / (2 * (L * C₀ + 1))))),
    lt_min (lt_min hm one_pos) (lt_min (Real.toNNReal_pos.mpr hd1) (Real.toNNReal_pos.mpr hd2)),
    fun t ht0 htt A hA hAP ↦ ?_⟩
  have htm : t ≤ m := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht1 : t ≤ 1 := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htδ : (t : ℝ) ≤ (δ₁ : ℝ) / (4 * Mβ + 1) :=
    (Real.le_toNNReal_iff_coe_le hd1.le).mp
      (htt.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htε : (t : ℝ) ≤ ε / (2 * (L * C₀ + 1)) :=
    (Real.le_toNNReal_iff_coe_le hd2.le).mp
      (htt.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htβ : 2 * Mβ * t ≤ (δ₁ : ℝ) / 2 := by
    rw [le_div_iff₀ (by linarith)] at htδ
    nlinarith [t.coe_nonneg]
  have hstep := fun k ↦ h01_step hnull floor Q (nestedWindow E.observed E.equations (c + m) k)
    hm hf hMf hφ hMφ hφ1 hφ2 hfφ hGφ hdomφ hG hMG hG1 hG2 hdomG hMH0 hMH hβb hSa0 haS hε.le hδ₁
    (min_le_left _ _) hδ ht0 htm ht1 htβ hA hAP
  have hlim := nestedWindow_fail_tendsto E.observed E.equations (c + m) (c + t)
    (add_le_add le_rfl htm)
  have hD := ge_of_tendsto' ((hlim.const_mul (2 * MH + 3 * |MG| + 6 * Mf)).const_add
    ((t : ℝ) ^ 2 / 2 * ε * μ.real A + L * (Fintype.card (Coord N n V Λ a) *
      (15 * Sa ^ 3 * (t : ℝ) ^ 3 * μ.real A / ((min (δ₁ / 4) 1 : ℝ≥0) : ℝ) ^ 6)))) hstep
  rw [mul_zero, add_zero] at hD
  refine hD.trans ?_
  have hXA : L * (Fintype.card (Coord N n V Λ a) * (15 * Sa ^ 3 * (t : ℝ) ^ 3 * μ.real A /
      ((min (δ₁ / 4) 1 : ℝ≥0) : ℝ) ^ 6)) = L * C₀ * (t : ℝ) * ((t : ℝ) ^ 2 * μ.real A) := by
    simp only [C₀]
    ring
  rw [hXA]
  have hLt : L * C₀ * (t : ℝ) ≤ ε / 2 := by
    rw [le_div_iff₀ (by have := mul_nonneg hL0 hC₀; linarith)] at htε
    nlinarith [t.coe_nonneg, mul_nonneg hL0 hC₀]
  have hA0 : 0 ≤ (t : ℝ) ^ 2 * μ.real A := mul_nonneg (sq_nonneg _) measureReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_right hLt hA0]

end contract

end
end MindFormal.A783TwiceDynkin
