import MindFormal.Run.ActualWriting
import MindFormal.Run.LearningReference
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
ORDER O01 additive module. The exact variation-of-constants identity (HW2) for
one directed relation, on a verified continuing reference and on the actual
constructed run. The accumulated loss is the integral of the actual loss rate;
its integrability is derived from the bounded gain and the measurable input.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators

/-- 05.26 (HW2): for a scalar path whose free part w-ξ is the start plus the
integral of F-μw, with μ and F integrable on [0,t] and ξ continuous with
ξ(0)=0, the path is e^{-V(t)}(w(0)+∫e^{V}F+[e^{V(t)}ξ(t)-∫e^{V}μξ]) with
V the integral of μ; the bracket is the integration-by-parts value of ∫e^{V}dξ. -/
theorem linear_variation {t W0 : ℝ} (ht : 0 ≤ t) (w ξ μ F : ℝ → ℝ)
    (hμ : IntervalIntegrable μ volume 0 t) (hF : IntervalIntegrable F volume 0 t)
    (hwc : Continuous w) (hξc : Continuous ξ)
    (hw : ∀ s ∈ Icc 0 t, w s = W0 + (∫ u in (0:ℝ)..s, (F u - μ u * w u)) + ξ s) :
    w t = Real.exp (-∫ u in (0:ℝ)..t, μ u) * (W0 + (∫ s in (0:ℝ)..t,
      Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) + (Real.exp (∫ u in (0:ℝ)..t, μ u) * ξ t -
        ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * μ s * ξ s)) := by
  set V : ℝ → ℝ := fun s ↦ ∫ u in (0:ℝ)..s, μ u with hV
  have hVac : AbsolutelyContinuousOnInterval V 0 t :=
    hμ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hVc : ContinuousOn V (uIcc 0 t) := hVac.continuousOn
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hVc
  obtain ⟨K, hK⟩ := ((Real.contDiff_exp (n := 1)).contDiffOn
    (s := Icc (-B) B)).exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  have hEac : AbsolutelyContinuousOnInterval (Real.exp ∘ V) 0 t :=
    hK.comp_absolutelyContinuousOnInterval (fun s hs ↦ by
      have := hB s hs
      rw [Real.norm_eq_abs, abs_le] at this
      exact ⟨this.1, this.2⟩) hVac
  have hwμ : IntervalIntegrable (fun u ↦ F u - μ u * w u) volume 0 t :=
    hF.sub (hμ.mul_continuousOn hwc.continuousOn)
  set Z : ℝ → ℝ := fun s ↦ W0 + ∫ u in (0:ℝ)..s, (F u - μ u * w u) with hZ
  have hZac : AbsolutelyContinuousOnInterval Z 0 t := by
    have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ W0) 0 t :=
      (LipschitzWith.const W0).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h0.add (hwμ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hprod := hEac.integral_deriv_mul_eq_sub hZac
  have hderiv : ∀ᵐ x, x ∈ uIoc (0:ℝ) t →
      deriv (Real.exp ∘ V) x * Z x + (Real.exp ∘ V) x * deriv Z x =
        Real.exp (V x) * F x - Real.exp (V x) * μ x * ξ x := by
    filter_upwards [hμ.ae_hasDerivAt_integral, hwμ.ae_hasDerivAt_integral]
      with x hx1 hx2 hxI
    have hxc : x ∈ uIcc (0:ℝ) t := uIoc_subset_uIcc hxI
    have hdV := hx1 hxc 0 left_mem_uIcc
    have hdE : HasDerivAt (Real.exp ∘ V) (Real.exp (V x) * μ x) x := hdV.exp
    have hdZ : HasDerivAt Z (F x - μ x * w x) x := (hx2 hxc 0 left_mem_uIcc).const_add W0
    rw [hdE.deriv, hdZ.deriv]
    have hxI' : x ∈ Icc 0 t := by
      rw [uIoc_of_le ht] at hxI
      exact ⟨hxI.1.le, hxI.2⟩
    have hwx := hw x hxI'
    simp only [Function.comp_apply]
    have : Z x = w x - ξ x := by simp only [hZ]; linarith
    rw [this]
    ring
  rw [intervalIntegral.integral_congr_ae hderiv] at hprod
  have hint1 : IntervalIntegrable (fun s ↦ Real.exp (V s) * F s) volume 0 t :=
    hF.continuousOn_mul ((Real.continuous_exp.comp_continuousOn hVc))
  have hint2 : IntervalIntegrable (fun s ↦ Real.exp (V s) * μ s * ξ s) volume 0 t := by
    have := (hμ.continuousOn_mul (Real.continuous_exp.comp_continuousOn hVc)).mul_continuousOn
      hξc.continuousOn
    exact this
  rw [intervalIntegral.integral_sub hint1 hint2] at hprod
  have hZt : Z t = w t - ξ t := by
    have := hw t ⟨ht, le_rfl⟩
    simp only [hZ]
    linarith
  have hZ0 : Z 0 = W0 := by simp [hZ]
  have hV0 : V 0 = 0 := by simp [hV]
  simp only [Function.comp_apply, hZt, hZ0, hV0, Real.exp_zero, one_mul] at hprod
  have hinv : Real.exp (-V t) * Real.exp (V t) = 1 := by
    rw [← Real.exp_add]; simp
  have key : Real.exp (V t) * (w t - ξ t) = W0 + ((∫ s in (0:ℝ)..t, Real.exp (V s) * F s) -
      ∫ s in (0:ℝ)..t, Real.exp (V s) * μ s * ξ s) := by linarith
  change w t = Real.exp (-V t) * (W0 + (∫ s in (0:ℝ)..t, Real.exp (V s) * F s) +
    (Real.exp (V t) * ξ t - ∫ s in (0:ℝ)..t, Real.exp (V s) * μ s * ξ s))
  calc w t = Real.exp (-V t) * (Real.exp (V t) * (w t - ξ t)) + ξ t := by
        rw [← mul_assoc, hinv, one_mul]; ring
    _ = Real.exp (-V t) * (W0 + ((∫ s in (0:ℝ)..t, Real.exp (V s) * F s) -
          ∫ s in (0:ℝ)..t, Real.exp (V s) * μ s * ξ s)) +
          Real.exp (-V t) * Real.exp (V t) * ξ t := by rw [key, hinv, one_mul]
    _ = _ := by ring


variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

omit [Fintype T] in
/-- 05.26 (HW2): on nonnegative inputs and traces the positive-part extension
leaves the complete III residual, and hence the common write gain, unchanged. -/
theorem extendMindData_gain_eq [Finite T] (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (hu : 0 ≤ u) (hr : ∀ i, 0 ≤ mindTrace s i) :
    (extendMindData d).gain (fun a b ↦ |assembledResidual (extendMindData d) u s a b|) =
      d.gain (fun a b ↦ |assembledResidual d u s a b|) := by
  let : Fintype T := Fintype.ofFinite T
  have htr (i : Fin N) : positiveVector (mindTrace s i) = mindTrace s i :=
    positiveVector_properties.2.2.2 _ (hr i)
  have hu' : positiveVector u = u := positiveVector_properties.2.2.2 _ hu
  have hres (a : T) : assembledResidual (extendMindData d) u s a = assembledResidual d u s a := by
    funext b
    simp only [assembledResidual, assembledPresenceRate, extendMindData, Function.comp_apply, htr,
      hu']
  have hp : positiveMatrix (fun a b ↦ |assembledResidual d u s a b|) =
      (fun a b ↦ |assembledResidual d u s a b|) :=
    positiveMatrix_properties.2.2.2 _ (fun a b ↦ abs_nonneg _)
  have hfun : (fun a b ↦ |assembledResidual (extendMindData d) u s a b|) =
      (fun a b ↦ |assembledResidual d u s a b|) := by
    funext a b
    rw [hres a]
  rw [hfun]
  change d.gain (positiveMatrix (fun a b ↦ |assembledResidual d u s a b|)) = _
  rw [hp]

/-- 05.26 (HW2): for physical coefficient data, the extended residual-gain map
is continuous in the input array and the full state. -/
theorem extended_gain_continuous (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) :
    Continuous (fun p : (Fin N → ℝ) × MindState (Fin N) n T Λ ↦
      (extendMindData d).gain (fun a b ↦ |assembledResidual (extendMindData d) p.1 p.2 a b|)) := by
  have hreg := extendMindData_regular d hd
  have hrew : Continuous (extendMindData d).reward := hreg.reward.continuous
  have hpres : Continuous (extendMindData d).presence := hreg.presence.continuous
  have hder : Continuous (extendMindData d).presenceDerivative := hreg.derivative.continuous
  have hgain : Continuous (extendMindData d).gain := hreg.gain.continuous
  apply hgain.comp
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  apply Continuous.abs
  unfold assembledResidual assembledPresenceRate
  apply Continuous.add
  · exact (continuous_apply b).comp (hrew.comp continuous_fst)
  · apply continuous_finsetSum
    intro j _
    apply Continuous.mul
    · apply Continuous.sub
      · apply continuous_finsetSum
        intro l _
        apply Continuous.mul
        · apply Continuous.mul
          · exact (continuous_apply l).comp (hder.comp (continuous_pi (fun l ↦
              (continuous_apply _).comp continuous_snd)))
          · exact continuous_const
        · exact ((continuous_apply _).comp continuous_snd).sub
            ((continuous_apply _).comp continuous_snd)
      · exact (hpres.comp (continuous_pi (fun l ↦
          (continuous_apply _).comp continuous_snd))).div_const _
    · exact (continuous_apply _).comp continuous_snd

/-- 05.26 (HW2): along any measurable nonnegative input and continuous state
path with nonnegative traces on [a,b], the common write gain times a continuous
function is interval integrable there; the gain is bounded and measurable. -/
theorem gain_path_integrable (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) {a b : ℝ} (hab : a ≤ b) (u : ℝ → Fin N → ℝ)
    (hu : Measurable u) (hun : ∀ s ∈ Icc a b, 0 ≤ u s) (x : ℝ → MindState (Fin N) n T Λ)
    (hx : Continuous x) (hxr : ∀ s ∈ Icc a b, ∀ i, 0 ≤ mindTrace (x s) i) (g : ℝ → ℝ)
    (hg : Continuous g) :
    IntervalIntegrable (fun s ↦ d.gain (fun a' b' ↦ |assembledResidual d (u s) (x s) a' b'|) * g s)
      volume a b := by
  set Φ := fun p : (Fin N → ℝ) × MindState (Fin N) n T Λ ↦
    (extendMindData d).gain (fun a b ↦ |assembledResidual (extendMindData d) p.1 p.2 a b|) with hΦ
  have hΦc := extended_gain_continuous d hd
  have hmeas : Measurable (fun s ↦ Φ (u s, x s) * g s) :=
    (hΦc.measurable.comp (hu.prodMk hx.measurable)).mul hg.measurable
  obtain ⟨M, hM0, hM⟩ := (extendMindData_regular d hd).gain_bound
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc a b))
  have hint : IntervalIntegrable (fun s ↦ Φ (u s, x s) * g s) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    apply Integrable.of_bound hmeas.aestronglyMeasurable.restrict (M * G)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul (by rw [Real.norm_eq_abs]; exact hM _) (hG s hs) (norm_nonneg _) hM0
  refine hint.congr ?_
  intro s hs
  rw [uIoc_of_le hab] at hs
  have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
  simp only [hΦ]
  rw [extendMindData_gain_eq d (u s) (x s) (hun s hsI) (hxr s hsI)]


/-- 05.26 (HW1): the loss rate μ_ij=M[(1-β)c_j x_j+βx_i] of one relation. -/
def writerLoss (β m cj xj xi : ℝ) : ℝ := m * ((1 - β) * cj * xj + β * xi)

/-- 05.26 (HW1): the forcing F_ij=M c_j[(1-β)(e_i-S_ij)+βx_i] of one relation,
with S_ij the prediction from every other sender. -/
def writerForcing (β m cj ei Sij xi : ℝ) : ℝ := m * cj * ((1 - β) * (ei - Sij) + β * xi)

omit [Fintype T] in
/-- 05.26 (HW1): every complete Equation II drift is forcing minus loss rate
times the relation, F_ij-μ_ijW_ij, with S_ij summing all other senders. -/
theorem assembled_writer_forcing_loss (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift d u q s (.inl (i, j)) =
      writerForcing d.β (d.gain (fun a b ↦ |assembledResidual d u s a b|))
          (d.presence (mindTrace s j)) (d.drive (u i) (q i) (mindValue s i))
          (∑ l ∈ Finset.univ.erase j, mindRelation s i l * mindActivity s l) (mindActivity s i) -
        writerLoss d.β (d.gain (fun a b ↦ |assembledResidual d u s a b|))
          (d.presence (mindTrace s j)) (mindActivity s j) (mindActivity s i) *
          mindRelation s i j := by
  have hsum : ∑ l, mindRelation s i l * mindActivity s l =
      mindRelation s i j * mindActivity s j +
        ∑ l ∈ Finset.univ.erase j, mindRelation s i l * mindActivity s l :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  simp only [assembledDrift, Sum.elim_inl, writerForcing, writerLoss, hsum]
  ring

/-- 05.26 (HW2): on a verified continuing reference, the coordinate of relation
(i,j) is its start plus the integral of its complete drift coordinate. -/
theorem learningReference_relation {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i j : Fin N) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    R.path.IccExtend H.coe_nonneg t (.inl (i, j)) = R.path.IccExtend H.coe_nonneg 0 (.inl (i, j)) +
      ∫ s in (0:ℝ)..t, assembledDrift d (R.input s) (R.mode s)
        (R.path.IccExtend H.coe_nonneg s) (.inl (i, j)) := by
  have h := learningReference_coordinate R ⟨t, ht0, htH⟩ (.inl (i, j))
  simp only [mindFloor, Sum.elim_inl, Bool.false_eq_true, ite_false, add_zero] at h
  have h0 : R.path.IccExtend H.coe_nonneg 0 = R.start.val := by
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ⟨le_rfl, H.coe_nonneg⟩]
    exact learningReference_initial R
  have hte : R.path.IccExtend H.coe_nonneg t = R.path ⟨t, ht0, htH⟩ := by
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ⟨ht0, htH⟩]
  rw [hte, h0]
  exact h


/-- 05.26 (HW2): along a path whose traces are nonnegative at every time, the
sender presence c(r_j) is continuous in time. -/
theorem presence_path_continuous (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) (x : ℝ → MindState (Fin N) n T Λ) (hx : Continuous x)
    (hxr : ∀ s i, 0 ≤ mindTrace (x s) i) (j : Fin N) :
    Continuous (fun s ↦ d.presence (mindTrace (x s) j)) := by
  have hreg := extendMindData_regular d hd
  have heq : (fun s ↦ d.presence (mindTrace (x s) j)) =
      fun s ↦ (extendMindData d).presence (mindTrace (x s) j) := by
    funext s
    simp only [extendMindData, Function.comp_apply,
      positiveVector_properties.2.2.2 _ (hxr s j)]
  rw [heq]
  exact hreg.presence.continuous.comp (continuous_pi (fun l ↦ (continuous_apply _).comp hx))

end
end MindFormal
