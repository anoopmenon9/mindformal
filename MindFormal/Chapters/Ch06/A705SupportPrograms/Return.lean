import MindFormal.Example.A705SupportPrograms.ReturnSeq
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 11.17's deterministic discontinuous-return witness: paragraph 7's rule that replies by
the actual first-act timestamp keeps the awareness probability at one half as the mind's own
noise vanishes, while the zero-noise reference is never aware. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory ProbabilityTheory ResponsiveSearch Filter Topology Return
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 11.17, clause 14: a deterministic returned-stream rule prevents small-noise sharpening when
arbitrarily small action-time changes select different replies. On paragraph 7's SR15 mind
(eighteen independent constant innovations of amplitude `χ` on every activity, relation and value
row; moving gain, both value rates, native focus and acts) started at `x_j = 3/10` with an action
threshold `a` above `.299`, the D10 rule reads only the first recorded act and returns, from
time `1/4`, the useful input exactly when that act is strictly before `t*`, the competing input
otherwise; first-act times arbitrarily close together select different replies. The zero-noise
reference is never aware through time one, yet on every completed original Brownian ground the
actual awareness probability by one tends to `1/2` as `χ → 0`. Supplied steps: none. -/
@[clause "11.17" 14]
theorem result_11_17_14_L706 (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∃ (a : ℚ) (tstar : ℝ), 0 < tstar ∧
      (∀ s : ℝ, ∀ h : FiniteActionHistory (Fin 3), h.val 0 = (s, Sum.inl 1) →
        discontinuousSelect tstar (1 / 4) h = if s < tstar then 1 else 2) ∧
      (∀ ε > 0, ∃ s₁ s₂ : ℝ, |s₁ - s₂| < ε ∧ ∀ h₁ h₂ : FiniteActionHistory (Fin 3),
        h₁.val 0 = (s₁, Sum.inl 1) → h₂.val 0 = (s₂, Sum.inl 1) →
        discontinuousSelect tstar (1 / 4) h₁ ≠ discontinuousSelect tstar (1 / 4) h₂) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mindActivity ((referenceData a (3 / 10) (discontinuousSelect tstar)
        (discontinuousSelect_measurable tstar)).state t) 0 < 1 / 5) ∧
      Tendsto (fun χ : {χ : ℝ // 0 < χ} ↦ G.μ.real (hit (experiment χ χ.property a (3 / 10) G hG
        (discontinuousWorld χ a G tstar)))) (comap Subtype.val (𝓝[>] 0)) (𝓝 (1 / 2)) := by
  have hsel (s : ℝ) (h : FiniteActionHistory (Fin 3)) (hs : h.val 0 = (s, Sum.inl 1)) :
      discontinuousSelect C.tstar (1 / 4) h = if s < C.tstar then 1 else 2 := by
    unfold discontinuousSelect
    rw [hs]
    simp
  refine ⟨C.a, C.tstar, C.ht0, hsel, fun ε hε ↦ ?_, fun t ht ↦ ?_, hit_limit G hG⟩
  · refine ⟨C.tstar - ε / 2, C.tstar, by rw [abs_of_neg (by linarith)]; linarith,
      fun h₁ h₂ e₁ e₂ ↦ ?_⟩
    rw [hsel _ h₁ e₁, hsel _ h₂ e₂, ite_eq_left (by linarith), ite_eq_right (lt_irrefl _)]
    decide
  · linarith [reference_miss t ht]

/-- 11.17, clause 23: paragraph 7's active deterministic discontinuous-return construction
realizes failure of small-mind-noise sharpening. With `x_j = 3/10` and a rational threshold
`a ∈ (.299, .3)`, the zero-noise reference acts first, natively, exactly at `t* ∈ (0, .01)`, its
score crosses transversally (slope `ġ > 1/10`), it receives the competing reply from `1/4` and is
never aware. The actual reply is useful exactly when the actual first act is strictly before
`t*`. The projected first-order response `Z = O_j(z(t*))`, with `z` solving the linearized equation
along the reference (full Jacobian, the eighteen innovations inserted, zero on traces), is centered
Gaussian with nonzero variance. Along every vanishing noise sequence, almost surely the state
satisfies `s^χ = s̄ + χ z + O(χ²)` uniformly on the window, the first act is eventually native
in `(0, δ)`, and `(t_act - t*)/χ → -Z/ġ`; the probabilities of a first act before `1/4` tend to
one, of an early and of a late act each to `1/2`, and of awareness by one to `1/2`. -/
@[clause "11.17" 23]
theorem result_11_17_23_L706 (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∃ (a : ℚ) (tstar δ T ġ : ℝ), (299 / 1000 : ℝ) < a ∧ (a : ℝ) < 3 / 10 ∧ 0 < tstar ∧
      tstar < δ ∧ δ ≤ T ∧ T ≤ 1 / 100 ∧ 1 / 10 < ġ ∧
      let R := referenceData a (3 / 10) (discontinuousSelect tstar) (discontinuousSelect_measurable tstar)
      let E := fun χ (hχ : 0 < χ) ↦ experiment χ hχ a (3 / 10) G hG (discontinuousWorld χ a G tstar)
      (∀ H : ℝ≥0, tstar ≤ (H : ℝ) → ((R.native H false).search 0).event = some (tstar, 1)) ∧
      HasDerivAt (fun t ↦ mindActivity (R.state t) 1 +
        (mindValue (R.state t) 1 0 () - mindValue (R.state t) 1 1 ()) / 100) ġ tstar ∧
      (∀ t, 0 ≤ t → R.input t = presentation (if 1 / 4 ≤ t then 2 else 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mindActivity (R.state t) 0 ≤ 24 / 1000) ∧
      (∀ χ (hχ : 0 < χ) (ω : Ω), (E χ hχ).own.data.toPhysicalNoiseData.Good ω → ∀ τ : ℝ, τ < 1 / 4 →
        (∀ H : ℝ≥0, τ ≤ (H : ℝ) → ((((E χ hχ).supportHistory ω).native H false).search 0).event = some (τ, 1)) →
        ∀ t, 0 ≤ t → ((E χ hχ).supportHistory ω).input t =
          presentation (if 1 / 4 ≤ t then (if τ < tstar then 1 else 2) else 0)) ∧
      ∃ (Z : Ω → ℝ) (v : ℝ≥0), v ≠ 0 ∧ HasLaw Z (gaussianReal 0 v) G.μ ∧
        G.μ.real {ω | Z ω < 0} = 1 / 2 ∧ G.μ.real {ω | 0 < Z ω} = 1 / 2 ∧
        ∀ (χs : ℕ → ℝ) (hpos : ∀ n, 0 < χs n), Tendsto χs atTop (𝓝 0) →
          (∀ᵐ ω ∂G.μ, ∃ z : ℝ → Coord → ℝ, Continuous z ∧ z 0 = 0 ∧
            (∀ t ∈ Icc 0 T, z t = (∫ s in (0 : ℝ)..t, fderiv ℝ preDrift (R.state s) (z s)) +
              fun c ↦ noisy c * G.brownian c t.toNNReal ω) ∧
            Z ω = mindActivity (z tstar) 1 + (mindValue (z tstar) 1 0 () - mindValue (z tstar) 1 1 ()) / 100 ∧
            ∃ Q : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
              ‖((E (χs n) (hpos n)).supportHistory ω).state t - R.state t - χs n • z t‖ ≤ χs n ^ 2 * Q) ∧
          (∀ᵐ ω ∂G.μ, ∀ᶠ n in atTop, ∃ τ ∈ Ioo 0 δ,
            (E (χs n) (hpos n)).supportRecord 1 false 0 ω = (τ, Sum.inl 1)) ∧
          (∀ᵐ ω ∂G.μ, Tendsto (fun n ↦ (((E (χs n) (hpos n)).supportRecord 1 false 0 ω).1 - tstar) / χs n)
            atTop (𝓝 (-Z ω / ġ))) ∧
          Tendsto (fun n ↦ G.μ.real {ω | ((E (χs n) (hpos n)).supportRecord 1 false 0 ω).2 = Sum.inl 1 ∧
            ((E (χs n) (hpos n)).supportRecord 1 false 0 ω).1 < 1 / 4}) atTop (𝓝 1) ∧
          Tendsto (fun n ↦ G.μ.real {ω | ((E (χs n) (hpos n)).supportRecord 1 false 0 ω).2 = Sum.inl 1 ∧
            ((E (χs n) (hpos n)).supportRecord 1 false 0 ω).1 < tstar}) atTop (𝓝 (1 / 2)) ∧
          Tendsto (fun n ↦ G.μ.real {ω | ((E (χs n) (hpos n)).supportRecord 1 false 0 ω).2 = Sum.inl 1 ∧
            tstar < ((E (χs n) (hpos n)).supportRecord 1 false 0 ω).1}) atTop (𝓝 (1 / 2)) ∧
          Tendsto (fun n ↦ G.μ.real (hit (E (χs n) (hpos n)))) atTop (𝓝 (1 / 2)) := by
  have hts : C.tstar ∈ Icc 0 loc.T0 := ⟨C.ht0.le, (C.htδ.trans_le C.hδT).le⟩
  refine ⟨C.a, C.tstar, C.δ, loc.T0, gbar C.tstar, C.ha1, C.ha2, C.ht0, C.htδ, C.hδT, loc.hT01,
    C.hslope _ ⟨C.ht0.le, C.htδ.le⟩, ?_⟩
  intro R E
  have hderiv : HasDerivAt (fun t ↦ mindActivity (R.state t) 1 +
      (mindValue (R.state t) 1 0 () - mindValue (R.state t) 1 1 ()) / 100) (gbar C.tstar) C.tstar := by
    apply Obar_hasDeriv.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds C.ht0 (C.htδ.trans_le C.hδT)] with t ht
    rw [← scoreL_apply]
    change scoreL ((refRun C.a C.tstar).state t) = scoreL (ybar t)
    rw [ybar_window t ⟨ht.1.le, ht.2.le⟩]
  obtain ⟨v, hv, hlaw⟩ := Z_law G
  obtain ⟨hneg, hposZ⟩ := ResponsivePerturbation.gaussian_center_halves hlaw hv
  refine ⟨ref_first_act, hderiv, reference_input, reference_miss,
    fun χ hχ ω hg τ hτ hev t ht ↦ actual_input G hG χ hχ ω hg hτ hev t ht,
    Zres G, v, hv, hlaw, hneg, hposZ, fun χs hpos hlim ↦ ?_⟩
  obtain ⟨hhit, hearly, hlate, hbefore, hnative, hwin, hexp⟩ := seq_limits G hG χs hpos hlim
  refine ⟨?_, hnative, hexp, hbefore, hearly, hlate, hhit⟩
  filter_upwards [paths_good G, hwin] with ω hp hQ
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨hzc, hz0, hzeq⟩ := linSol_window G ω (fun k ↦ (hp k).1) (fun k ↦ (hp k).2)
  refine ⟨linSol (wpath G ω), hzc, hz0, hzeq, ?_, Q, ?_⟩
  · rw [← scoreL_apply]; rfl
  · filter_upwards [hQ] with n hn t ht
    rw [← ybar_window t ht]
    exact hn t ht

end
end MindFormal.A705SupportPrograms
