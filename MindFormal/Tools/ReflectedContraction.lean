import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import MindFormal.Tools.PathwiseContinuation
import MindFormal.Tools.ContractionCertificate
import MindFormal.Tools.ContractionEnclosure
import MindFormal.Tools.ReflectedExit
set_option linter.style.header false

/-!
02.20: the one-sided (contraction) comparison of a reflected integral path with an unreflected
one. The forcing is merely integrable in time, so the distance is absolutely continuous and its
rate is bounded almost everywhere; the floor's regulator only ever moves a reflected coordinate
toward the comparison path, which stays on the nonnegative side, so it never widens the distance
in a weighted sup norm. Pure analysis, no mind.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

theorem gronwallBound_contDiff (δ μ c : ℝ) : ContDiff ℝ 1 (gronwallBound δ μ c) := by
  unfold gronwallBound
  split_ifs <;> fun_prop

/-- 02.20: THE ALMOST-EVERYWHERE GRÖNWALL BOUND. An absolutely continuous φ on [0,b] with
φ(0) ≤ δ whose derivative, wherever it exists in (0,b) (almost everywhere), is at most
μφ + c + m(t), with m nonnegative and integrable and μ of any sign, stays below Grönwall's bound
at rate μ plus max(1, e^{μt}) times the integral of m from 0 to t. -/
theorem ae_gronwall {φ m : ℝ → ℝ} {b δ μ c : ℝ} (hb : 0 ≤ b)
    (hφ : AbsolutelyContinuousOnInterval φ 0 b) (hm : IntervalIntegrable m volume 0 b)
    (hm0 : ∀ s ∈ Icc 0 b, 0 ≤ m s) (h0 : φ 0 ≤ δ)
    (hd : ∀ᵐ t, t ∈ Ioo 0 b → DifferentiableAt ℝ φ t → deriv φ t ≤ μ * φ t + c + m t) :
    ∀ t ∈ Icc 0 b, φ t ≤ gronwallBound δ μ c t +
      max 1 (Real.exp (μ * t)) * ∫ s in (0:ℝ)..t, m s := by
  intro t ht
  set G := gronwallBound δ μ c with hGdef
  set E : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) with hEdef
  have hsub : uIcc 0 t ⊆ uIcc 0 b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hb]; exact Icc_subset_Icc le_rfl ht.2
  have hφt := hφ.mono hsub
  have hGac : AbsolutelyContinuousOnInterval G 0 t :=
    (gronwallBound_contDiff δ μ c).contDiffOn.absolutelyContinuousOnInterval
  have hEc : ContDiff ℝ 1 E := by fun_prop
  have hEac : AbsolutelyContinuousOnInterval E 0 t := hEc.contDiffOn.absolutelyContinuousOnInterval
  have hmt := hm.mono_set hsub
  have hEm : IntervalIntegrable (fun s ↦ E s * m s) volume 0 t :=
    hmt.continuousOn_mul hEc.continuous.continuousOn
  have hQac : AbsolutelyContinuousOnInterval (fun s ↦ ∫ r in (0:ℝ)..s, E r * m r) 0 t :=
    hEm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  set ψ := fun s ↦ E s * (φ s - G s) - ∫ r in (0:ℝ)..s, E r * m r with hψdef
  have hψac : AbsolutelyContinuousOnInterval ψ 0 t :=
    (hEac.fun_mul (hφt.fun_sub hGac)).fun_sub hQac
  have hftc := hψac.integral_deriv_eq_sub
  have hne0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by rw [ae_iff]; simp
  have hnet : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by rw [ae_iff]; simp
  have hneg : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), deriv ψ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hφt.ae_differentiableAt, hEm.ae_hasDerivAt_integral, hd, hne0, hnet]
      with s hs1 hs2 hs3 hs4 hs5 hs
    have hsI : s ∈ uIcc 0 t := by rw [uIcc_of_le ht.1]; exact hs
    have hsO : s ∈ Ioo 0 b := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs4),
      lt_of_lt_of_le (lt_of_le_of_ne hs.2 hs5) ht.2⟩
    have hφd := (hs1 hsI).hasDerivAt
    have hQd := hs2 hsI 0 left_mem_uIcc
    have hEd : HasDerivAt E (-μ * E s) s := by
      have h := ((hasDerivAt_id s).const_mul (-μ)).exp
      simpa [hEdef, mul_comm] using h
    have hGd : HasDerivAt G (μ * G s + c) s := hasDerivAt_gronwallBound δ μ c s
    have hψd : HasDerivAt ψ (-μ * E s * (φ s - G s) + E s * (deriv φ s - (μ * G s + c)) -
        E s * m s) s := (hEd.mul (hφd.sub hGd)).sub hQd
    rw [hψd.deriv]
    have hle := hs3 hsO (hs1 hsI)
    have hE0 : 0 < E s := Real.exp_pos _
    have : -μ * E s * (φ s - G s) + E s * (deriv φ s - (μ * G s + c)) - E s * m s =
        E s * (deriv φ s - (μ * φ s + c + m s)) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos hE0.le (by linarith)
  have hint : ∫ s in (0:ℝ)..t, deriv ψ s ≤ ∫ s in (0:ℝ)..t, (0:ℝ) :=
    intervalIntegral.integral_mono_ae_restrict ht.1 hψac.intervalIntegrable_deriv
      intervalIntegrable_const hneg
  rw [intervalIntegral.integral_zero] at hint
  have hψ0 : ψ 0 = φ 0 - δ := by
    simp [hψdef, hEdef, hGdef, gronwallBound_x0]
  have hψt : E t * (φ t - G t) ≤ ∫ r in (0:ℝ)..t, E r * m r := by
    have : ψ t ≤ 0 := by linarith
    simp only [hψdef] at this
    linarith
  have hEt : Real.exp (μ * t) * E t = 1 := by
    simp only [hEdef, ← Real.exp_add]; ring_nf; simp
  have hu : φ t - G t ≤ Real.exp (μ * t) * ∫ r in (0:ℝ)..t, E r * m r := by
    have := mul_le_mul_of_nonneg_left hψt (Real.exp_pos (μ * t)).le
    rw [← mul_assoc, hEt, one_mul] at this
    exact this
  have hmax : Real.exp (μ * t) * ∫ r in (0:ℝ)..t, E r * m r ≤
      max 1 (Real.exp (μ * t)) * ∫ s in (0:ℝ)..t, m s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.1 (hEm.const_mul _) (hmt.const_mul _)
    intro r hr
    have hmr := hm0 r ⟨hr.1, hr.2.trans ht.2⟩
    have hexp : Real.exp (μ * t) * E r ≤ max 1 (Real.exp (μ * t)) := by
      simp only [hEdef, ← Real.exp_add]
      rcases le_total 0 μ with hμ | hμ
      · exact (Real.exp_le_exp.mpr (by nlinarith [hr.1])).trans (le_max_right _ _)
      · exact (Real.exp_le_one_iff.mpr (by nlinarith [hr.2])).trans (le_max_left _ _)
    calc Real.exp (μ * t) * (E r * m r) = (Real.exp (μ * t) * E r) * m r := by ring
      _ ≤ max 1 (Real.exp (μ * t)) * m r := mul_le_mul_of_nonneg_right hexp hmr
  linarith

/-- 02.12, 02.20: between two times s ≤ t the running floor regulator rises by at most the
largest fall of its path below its value at s. -/
theorem floorRegulator_le_add {H : ℝ} (f : C(HorizonTime H, ℝ)) {s t : HorizonTime H}
    (hst : s ≤ t) {M : ℝ} (hM : ∀ r : HorizonTime H, s ≤ r → r ≤ t → f s - f r ≤ M) :
    floorRegulator f t ≤ floorRegulator f s + M := by
  have hM0 : 0 ≤ M := by simpa using hM s le_rfl hst
  have hks := (floorReflection_nonnegative f s).1
  apply floorRegulator_le f t (by linarith)
  intro r hr
  rcases le_total r s with hrs | hsr
  · have := (le_max_left _ _).trans (floorRegulator_ge f r s hrs)
    linarith
  · have h1 := hM r hsr hr
    have h2 := (le_max_left _ _).trans (floorRegulator_ge f s s le_rfl)
    linarith

/-- 02.20: the floor's regulator never widens a weighted sup distance. Coordinatewise, let the
rate D of the difference d equal the rate a without the regulator, or exceed it where d < 0, or
vanish where d = 0. Then for all small h > 0 the Euler step d + hD is no farther from zero than
d + ha in the norm max_i w_i|·|. -/
theorem weighted_regulator_step {I : Type*} [Fintype I] (w : I → ℚ) {d D a : I → ℝ}
    (hcase : ∀ i, D i = a i ∨ (a i ≤ D i ∧ d i < 0) ∨ (d i = 0 ∧ D i = 0)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ‖weightMap w (d + h • D)‖ ≤ ‖weightMap w (d + h • a)‖ := by
  have hcoord : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, |d i + h * D i| ≤ |d i + h * a i| := by
    rw [eventually_all]
    intro i
    rcases hcase i with h | ⟨hle, hneg⟩ | ⟨h0, hD0⟩
    · exact Eventually.of_forall fun h' ↦ by rw [h]
    · have hc : Tendsto (fun h : ℝ ↦ (d i + h * D i, d i + h * a i)) (𝓝[>] 0)
          (𝓝 (d i, d i)) := by
        have : Continuous fun h : ℝ ↦ (d i + h * D i, d i + h * a i) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ p in 𝓝 (d i, d i), p.1 < 0 ∧ p.2 < 0 :=
        (isOpen_lt continuous_fst continuous_const |>.inter
          (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨hneg, hneg⟩
      filter_upwards [hc.eventually hev, self_mem_nhdsWithin] with h' hp hpos
      rw [abs_of_neg hp.1, abs_of_neg hp.2]
      have := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
      linarith
    · exact Eventually.of_forall fun h' ↦ by
        rw [h0, hD0]; simp only [mul_zero, add_zero, abs_zero, zero_add, abs_mul]; positivity
  filter_upwards [hcoord] with h hh
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  refine le_trans ?_ (norm_le_pi_norm (weightMap w (d + h • a)) i)
  simp only [weightMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    abs_mul]
  exact mul_le_mul_of_nonneg_left (hh i) (abs_nonneg _)

/-- 02.20: the weighted sup norm is at most the largest weight times the sup norm. -/
theorem weightMap_norm_le {I : Type*} [Fintype I] (w : I → ℚ) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∀ i, |(w i : ℝ)| ≤ W) (v : I → ℝ) : ‖weightMap w v‖ ≤ W * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [weightMap_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hW i) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i)
    (abs_nonneg _) hW0

/-- 02.12, 02.20: at an interior time where the reflected path is strictly positive, its running
regulator is locally constant, so its rate there is zero. -/
theorem floorRegulator_hasDerivAt_zero {H : ℝ} (hH : 0 ≤ H) (p : C(HorizonTime H, ℝ)) {s : ℝ}
    (hs : s ∈ Ioo 0 H) (hpos : 0 < floorReflection p (projIcc 0 H hH s)) :
    HasDerivAt (fun r ↦ floorRegulator p (projIcc 0 H hH r)) 0 s := by
  have hc : Continuous fun r ↦ floorReflection p (projIcc 0 H hH r) :=
    (floorReflection p).continuous.comp continuous_projIcc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hc.tendsto s).eventually (lt_mem_nhds hpos))
  set ε' := min (ε / 2) (min (s / 2) ((H - s) / 2)) with hε'
  have hε'0 : 0 < ε' := lt_min (by linarith) (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
  have hlo : 0 ≤ s - ε' := by
    have := min_le_right (ε / 2) (min (s / 2) ((H - s) / 2))
    have := min_le_left (s / 2) ((H - s) / 2)
    linarith
  have hhi : s + ε' ≤ H := by
    have := min_le_right (ε / 2) (min (s / 2) ((H - s) / 2))
    have := min_le_right (s / 2) ((H - s) / 2)
    linarith
  have hεε : ε' < ε := by
    have := min_le_left (ε / 2) (min (s / 2) ((H - s) / 2)); linarith
  let A : HorizonTime H := ⟨s - ε', hlo, by linarith [hs.2]⟩
  let B : HorizonTime H := ⟨s + ε', by linarith [hs.1], hhi⟩
  have hAB : A ≤ B := by change s - ε' ≤ s + ε'; linarith
  have hflat := floorRegulator_flat p A B hAB (by
    intro τ hτ
    have hτ' : dist (τ : ℝ) s < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> [linarith [show s - ε' ≤ (τ : ℝ) from hτ.1];
        linarith [show (τ : ℝ) ≤ s + ε' from hτ.2]]
    have := hball hτ'
    simpa [projIcc_val] using this)
  have hconst : ∀ r ∈ Icc (s - ε') (s + ε'),
      floorRegulator p (projIcc 0 H hH r) = floorRegulator p A := by
    intro r hr
    have hrA : A ≤ projIcc 0 H hH r := by
      change s - ε' ≤ (projIcc 0 H hH r : ℝ)
      rw [projIcc_of_mem hH ⟨hlo.trans hr.1, hr.2.trans hhi⟩]; exact hr.1
    have hrB : projIcc 0 H hH r ≤ B := by
      change (projIcc 0 H hH r : ℝ) ≤ s + ε'
      rw [projIcc_of_mem hH ⟨hlo.trans hr.1, hr.2.trans hhi⟩]; exact hr.2
    exact le_antisymm (hflat ▸ floorRegulator_monotone p hrB) (floorRegulator_monotone p hrA)
  refine (hasDerivAt_const s (floorRegulator p A)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (show s - ε' < s by linarith) (show s < s + ε' by linarith)]
    with r hr
  exact hconst r hr

/-- 02.20: THE CONTRACTION COMPARISON OF A REFLECTED PATH. On [0,H], x is the floor reflection
(on the coordinates `reflect` marks) of a + ∫f, with f integrable and a nonnegative on those
coordinates; y = b + ∫g is unreflected and nonnegative on them, with g = F(t, y(t)), ‖g‖ ≤ M.
Distances are measured in the weighted sup norm ‖·‖_w = max_i w_i|·| (weights at most W in size).
Wherever x is in the tube of width r around y: ‖f‖ ≤ M; and, at every time before H, the
forcing's defect against the field at x is at most c + m(t), m nonnegative and integrable with
every prefix integral at most Δ, and the field's one-sided Lipschitz constant between x and y is
at most μ, of any sign (a short Euler step moves them apart by at most the factor 1 + hμ). If
‖a − b‖_w ≤ δ, c ≥ 0 and the larger of
δ and Grönwall's end value plus max(1,e^{μH})Δ is below r, then x stays in the tube and
‖x(t) − y(t)‖_w ≤ gronwallBound δ μ c t + max(1, e^{μt})Δ. The floor's push is never charged. -/
theorem reflected_contraction {H : ℝ} {I : Type*} [Fintype I] (hH : 0 ≤ H) (reflect : I → Bool)
    (f g : ℝ → I → ℝ) (hf : IntervalIntegrable f volume 0 H)
    (hg : IntervalIntegrable g volume 0 H) (a b : I → ℝ) (x y : C(HorizonTime H, I → ℝ))
    (hx : productReflection reflect (forcingInput hH f hf a 0) = x)
    (hy : forcingInput hH g hg b 0 = y)
    (ha : ∀ i, reflect i = true → 0 ≤ a i) (hy0 : ∀ t i, reflect i = true → 0 ≤ y t i)
    (w : I → ℚ) {W M μ c δ Δ r : ℝ} (hW0 : 0 ≤ W) (hW : ∀ i, |(w i : ℝ)| ≤ W) (hc : 0 ≤ c)
    (F : ℝ → (I → ℝ) → I → ℝ) (hgF : ∀ t : HorizonTime H, g t = F t (y t))
    (hgM : ∀ t : HorizonTime H, ‖g t‖ ≤ M)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H) (hm0 : ∀ s ∈ Icc 0 H, 0 ≤ m s)
    (hbudget : ∀ t : HorizonTime H, ∫ s in (0:ℝ)..t, m s ≤ Δ)
    (tube : ∀ t : HorizonTime H, ‖weightMap w (x t - y t)‖ ≤ r →
      ‖f t‖ ≤ M ∧ ((t : ℝ) < H → ‖weightMap w (f t - F t (x t))‖ ≤ c + m t ∧
      ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ‖weightMap w (x t - y t + h • (F t (x t) - F t (y t)))‖ ≤
        (1 + h * μ) * ‖weightMap w (x t - y t)‖))
    (hstart : ‖weightMap w (a - b)‖ ≤ δ)
    (room : max δ (gronwallBound δ μ c H) + max 1 (Real.exp (μ * H)) * Δ < r) :
    ∀ t : HorizonTime H, ‖weightMap w (x t - y t)‖ ≤
      gronwallBound δ μ c t + max 1 (Real.exp (μ * t)) * Δ ∧ ‖weightMap w (x t - y t)‖ < r := by
  set L := weightMap w with hL
  set χ := forcingInput hH f hf a 0 with hχ
  set X : ℝ → I → ℝ := ⇑(x.IccExtend hH) with hXdef
  set Y : ℝ → I → ℝ := ⇑(y.IccExtend hH) with hYdef
  set Χ : ℝ → I → ℝ := ⇑(χ.IccExtend hH) with hΧdef
  set k : I → ℝ → ℝ := fun i s ↦
    if reflect i then floorRegulator (pathCoordinate χ i) (projIcc 0 H hH s) else 0 with hkdef
  set φ : ℝ → ℝ := fun s ↦ ‖L (X s - Y s)‖ with hφdef
  have hΔ : 0 ≤ Δ := by simpa using hbudget ⟨0, le_rfl, hH⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hgM ⟨0, le_rfl, hH⟩)
  have hXv (t : HorizonTime H) : X t = x t := Set.IccExtend_val hH x t
  have hYv (t : HorizonTime H) : Y t = y t := Set.IccExtend_val hH y t
  have hXp (s : ℝ) : X s = x (projIcc 0 H hH s) := rfl
  have hYp (s : ℝ) : Y s = y (projIcc 0 H hH s) := rfl
  -- the reflected path is the AC part plus the regulator
  have hXi (s : ℝ) (i : I) : X s i = Χ s i + k i s := by
    rw [hXp, ← hx]
    change (if reflect i = true then floorReflection (pathCoordinate χ i)
      else pathCoordinate χ i) (projIcc 0 H hH s) = χ (projIcc 0 H hH s) i + k i s
    cases hi : reflect i
    · simp [hkdef, hi, pathCoordinate]
    · simp only [hkdef, hi, ite_true]; rfl
  have hΧv (s : ℝ) (hs : s ∈ Icc 0 H) : Χ s = a + ∫ u in (0:ℝ)..s, f u := by
    change χ (projIcc 0 H hH s) = _
    rw [projIcc_of_mem hH hs]
    change a + (∫ u in (0:ℝ)..s, f u) + 0 = _
    rw [add_zero]
  have hYi (s : ℝ) (hs : s ∈ Icc 0 H) : Y s = b + ∫ u in (0:ℝ)..s, g u := by
    rw [hYp, ← hy, projIcc_of_mem hH hs]
    change b + (∫ u in (0:ℝ)..s, g u) + 0 = _
    rw [add_zero]
  have hkmono (i : I) : Monotone (k i) := by
    intro s t hst
    simp only [hkdef]
    split_ifs
    · exact floorRegulator_monotone _ (monotone_projIcc hH hst)
    · exact le_rfl
  have hX0 (s : ℝ) (i : I) (hi : reflect i = true) : 0 ≤ X s i := by
    rw [hXp, ← hx]; exact (productReflection_coordinates reflect χ _ i).1 hi
  have hY0 (s : ℝ) (i : I) (hi : reflect i = true) : 0 ≤ Y s i := by
    rw [hYp]; exact hy0 _ i hi
  have hx0 : x ⟨0, le_rfl, hH⟩ = a := by
    rw [← hx, productReflection_initial hH reflect χ (fun i hi ↦ by
      change 0 ≤ a i + (∫ u in (0:ℝ)..0, f u) i + 0
      simpa using ha i hi)]
    change a + (∫ u in (0:ℝ)..0, f u) + 0 = a
    simp
  have hy0' : y ⟨0, le_rfl, hH⟩ = b := by
    rw [← hy]; change b + (∫ u in (0:ℝ)..0, g u) + 0 = b; simp
  have hWL (v : I → ℝ) : ‖L v‖ ≤ W * ‖v‖ := weightMap_norm_le w hW0 hW v
  -- Lebesgue differentiation of the two primitives
  have hfd := hf.ae_hasDerivAt_integral
  have hgd := hg.ae_hasDerivAt_integral
  -- the bound on any initial stretch on which the path stays in the tube
  have key : ∀ T : HorizonTime H, (∀ t : HorizonTime H, t ≤ T → ‖L (x t - y t)‖ ≤ r) →
      ∀ t : HorizonTime H, t ≤ T → ‖L (x t - y t)‖ ≤
        gronwallBound δ μ c t + max 1 (Real.exp (μ * t)) * Δ := by
    intro T hin
    have hT0 : (0 : ℝ) ≤ T := T.property.1
    have hTH : (T : ℝ) ≤ H := T.property.2
    have hinR (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) : φ s ≤ r := by
      have h := hin ⟨s, hs.1, hs.2.trans hTH⟩ hs.2
      simpa [hφdef, hXv, hYv] using (show ‖L (X s - Y s)‖ ≤ r by
        rw [show X s = x ⟨s, hs.1, hs.2.trans hTH⟩ from hXv ⟨s, hs.1, hs.2.trans hTH⟩,
          show Y s = y ⟨s, hs.1, hs.2.trans hTH⟩ from hYv ⟨s, hs.1, hs.2.trans hTH⟩]
        exact h)
    have tubeR (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) :
        ‖f s‖ ≤ M ∧ (s < H → ‖L (f s - F s (X s))‖ ≤ c + m s ∧
        ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ‖L (X s - Y s + h • (F s (X s) - F s (Y s)))‖ ≤
          (1 + h * μ) * ‖L (X s - Y s)‖) := by
      have hsH : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans hTH⟩
      have h := tube ⟨s, hsH⟩ (by
        rw [← hXv ⟨s, hsH⟩, ← hYv ⟨s, hsH⟩]; exact hinR s hs)
      rw [← hXv ⟨s, hsH⟩, ← hYv ⟨s, hsH⟩] at h
      exact h
    -- the AC part is M-Lipschitz on [0,T]
    have hΧlip (s t : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) (ht : t ∈ Icc 0 (T : ℝ)) (hst : s ≤ t) :
        ‖Χ t - Χ s‖ ≤ M * (t - s) := by
      have hsH : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans hTH⟩
      have htH : t ∈ Icc 0 H := ⟨ht.1, ht.2.trans hTH⟩
      have hint : IntervalIntegrable f volume 0 s := hf.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl hsH.2)
      have hint' : IntervalIntegrable f volume s t := hf.mono_set (by
        rw [uIcc_of_le hst, uIcc_of_le hH]; exact Icc_subset_Icc hsH.1 htH.2)
      rw [hΧv t htH, hΧv s hsH, ← intervalIntegral.integral_add_adjacent_intervals hint hint']
      rw [show a + ((∫ u in (0:ℝ)..s, f u) + ∫ u in s..t, f u) - (a + ∫ u in (0:ℝ)..s, f u) =
        ∫ u in s..t, f u by abel]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := M)
        (f := f) (fun u hu ↦ by
          rw [uIoc_of_le hst] at hu
          exact (tubeR u ⟨hs.1.trans hu.1.le, hu.2.trans ht.2⟩).1)
      rwa [abs_of_nonneg (sub_nonneg.mpr hst)] at hb
    -- the regulator is M-Lipschitz on [0,T]
    have hklip (i : I) (s t : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) (ht : t ∈ Icc 0 (T : ℝ)) (hst : s ≤ t) :
        0 ≤ k i t - k i s ∧ k i t - k i s ≤ M * (t - s) := by
      refine ⟨sub_nonneg.mpr (hkmono i hst), ?_⟩
      simp only [hkdef]
      split_ifs with hi
      · have hsH : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans hTH⟩
        have htH : t ∈ Icc 0 H := ⟨ht.1, ht.2.trans hTH⟩
        have hle := floorRegulator_le_add (pathCoordinate χ i) (s := projIcc 0 H hH s)
          (t := projIcc 0 H hH t) (monotone_projIcc hH hst) (M := M * (t - s)) (by
            intro ρ hsρ hρt
            have hρ : (ρ : ℝ) ∈ Icc 0 (T : ℝ) := ⟨ρ.property.1, by
              have : (ρ : ℝ) ≤ t := by
                have := hρt; rw [projIcc_of_mem hH htH] at this; exact this
              linarith [ht.2]⟩
            have hsρ' : s ≤ (ρ : ℝ) := by
              have := hsρ; rw [projIcc_of_mem hH hsH] at this; exact this
            have hρt' : (ρ : ℝ) ≤ t := by
              have := hρt; rw [projIcc_of_mem hH htH] at this; exact this
            have hb := hΧlip s ρ hs hρ hsρ'
            have hcoord := (norm_le_pi_norm (Χ ρ - Χ s) i)
            rw [Real.norm_eq_abs, Pi.sub_apply] at hcoord
            have hΧρ : Χ ρ i = pathCoordinate χ i ρ := by
              change χ (projIcc 0 H hH ρ) i = χ ρ i
              rw [projIcc_val]
            have hΧs : Χ s i = pathCoordinate χ i (projIcc 0 H hH s) := rfl
            have := (abs_le.mp (hcoord.trans hb)).1
            rw [← hΧρ, ← hΧs]
            nlinarith)
        linarith
      · simp only [sub_self]; nlinarith [hst]
    -- the paths are Lipschitz on [0,T], so the weighted distance is absolutely continuous
    have hXlip (s t : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) (ht : t ∈ Icc 0 (T : ℝ)) (hst : s ≤ t) :
        ‖X t - X s‖ ≤ 2 * M * (t - s) := by
      refine (pi_norm_le_iff_of_nonneg (by nlinarith)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, Pi.sub_apply, hXi, hXi]
      have h1 := (abs_le.mp ((norm_le_pi_norm (Χ t - Χ s) i).trans (hΧlip s t hs ht hst)))
      rw [Pi.sub_apply] at h1
      have h2 := hklip i s t hs ht hst
      rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    have hYlip (s t : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) (ht : t ∈ Icc 0 (T : ℝ)) (hst : s ≤ t) :
        ‖Y t - Y s‖ ≤ M * (t - s) := by
      have hsH : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans hTH⟩
      have htH : t ∈ Icc 0 H := ⟨ht.1, ht.2.trans hTH⟩
      have hint : IntervalIntegrable g volume 0 s := hg.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl hsH.2)
      have hint' : IntervalIntegrable g volume s t := hg.mono_set (by
        rw [uIcc_of_le hst, uIcc_of_le hH]; exact Icc_subset_Icc hsH.1 htH.2)
      rw [hYi t htH, hYi s hsH, ← intervalIntegral.integral_add_adjacent_intervals hint hint']
      rw [show b + ((∫ u in (0:ℝ)..s, g u) + ∫ u in s..t, g u) - (b + ∫ u in (0:ℝ)..s, g u) =
        ∫ u in s..t, g u by abel]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := M)
        (f := g) (fun u hu ↦ by
          rw [uIoc_of_le hst] at hu
          exact hgM ⟨u, hs.1.trans hu.1.le, hu.2.trans htH.2⟩)
      rwa [abs_of_nonneg (sub_nonneg.mpr hst)] at hb
    have hφlip : LipschitzOnWith ⟨W * (3 * M), by positivity⟩ φ (uIcc 0 (T : ℝ)) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
      rw [uIcc_of_le hT0] at ht hs
      change |φ t - φ s| ≤ W * (3 * M) * |t - s|
      have hgen (s t : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) (ht : t ∈ Icc 0 (T : ℝ)) (hst : s ≤ t) :
          |φ t - φ s| ≤ W * (3 * M) * |t - s| := by
        have h1 := abs_norm_sub_norm_le (L (X t - Y t)) (L (X s - Y s))
        rw [← map_sub] at h1
        have h2 := hWL ((X t - Y t) - (X s - Y s))
        have h3 : ‖(X t - Y t) - (X s - Y s)‖ ≤ 3 * M * (t - s) := by
          rw [show (X t - Y t) - (X s - Y s) = (X t - X s) - (Y t - Y s) by abel]
          refine (norm_sub_le _ _).trans ?_
          linarith [hXlip s t hs ht hst, hYlip s t hs ht hst]
        rw [abs_of_nonneg (sub_nonneg.mpr hst)]
        calc |φ t - φ s| ≤ W * ‖(X t - Y t) - (X s - Y s)‖ := h1.trans h2
          _ ≤ W * (3 * M * (t - s)) := mul_le_mul_of_nonneg_left h3 hW0
          _ = _ := by ring
      rcases le_total s t with hst | hts
      · exact hgen s t hs ht hst
      · rw [abs_sub_comm, abs_sub_comm t s]; exact hgen t s ht hs hts
    have hφac : AbsolutelyContinuousOnInterval φ 0 T := hφlip.absolutelyContinuousOnInterval
    -- each regulator is absolutely continuous on [0,T], hence differentiable almost everywhere
    have hkac (i : I) : AbsolutelyContinuousOnInterval (k i) 0 T := by
      refine (LipschitzOnWith.of_dist_le_mul (K := ⟨M, hM⟩) fun t ht s hs ↦ ?_)
        |>.absolutelyContinuousOnInterval
      rw [uIcc_of_le hT0] at ht hs
      change |k i t - k i s| ≤ M * |t - s|
      rcases le_total s t with hst | hts
      · have h := hklip i s t hs ht hst
        rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr hst)]; exact h.2
      · have h := hklip i t s ht hs hts
        rw [abs_sub_comm, abs_of_nonneg h.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
        exact h.2
    have hkd : ∀ᵐ s, s ∈ uIcc 0 (T : ℝ) → ∀ i, DifferentiableAt ℝ (k i) s := by
      have := ae_all_iff.mpr fun i ↦ (hkac i).ae_differentiableAt
      filter_upwards [this] with s hs hsI i using hs i hsI
    -- the derivative bound almost everywhere on (0,T)
    have hderiv : ∀ᵐ s, s ∈ Ioo 0 (T : ℝ) → DifferentiableAt ℝ φ s →
        deriv φ s ≤ μ * φ s + c + m s := by
      filter_upwards [hfd, hgd, hkd] with s hfs hgs hks hs hφs
      have hsT : s ∈ Icc 0 (T : ℝ) := ⟨hs.1.le, hs.2.le⟩
      have hsH : s ∈ Ioo 0 H := ⟨hs.1, lt_of_lt_of_le hs.2 hTH⟩
      have hsI : s ∈ uIcc 0 H := by rw [uIcc_of_le hH]; exact ⟨hsH.1.le, hsH.2.le⟩
      have hnear : ∀ᶠ r in 𝓝 s, r ∈ Icc 0 H := Icc_mem_nhds hsH.1 hsH.2
      have hΧd : HasDerivAt Χ (f s) s := by
        have h := (hfs hsI 0 (by rw [uIcc_of_le hH]; exact ⟨le_rfl, hH⟩)).const_add a
        refine h.congr_of_eventuallyEq ?_
        filter_upwards [hnear] with r hr using hΧv r hr
      have hYd : HasDerivAt Y (g s) s := by
        have h := (hgs hsI 0 (by rw [uIcc_of_le hH]; exact ⟨le_rfl, hH⟩)).const_add b
        refine h.congr_of_eventuallyEq ?_
        filter_upwards [hnear] with r hr using hYi r hr
      have hsT' : s ∈ uIcc 0 (T : ℝ) := by rw [uIcc_of_le hT0]; exact hsT
      set κ : I → ℝ := fun i ↦ deriv (k i) s with hκ
      have hkd' (i : I) : HasDerivAt (k i) (κ i) s := (hks hsT' i).hasDerivAt
      have hXd : HasDerivAt X (f s + κ) s := by
        refine hasDerivAt_pi.mpr fun i ↦ ?_
        have h := (hasDerivAt_pi.mp hΧd i).add (hkd' i)
        have he : (fun r ↦ X r i) = fun r ↦ Χ r i + k i r := funext fun r ↦ hXi r i
        rw [he]; exact h
      set d := X s - Y s with hd
      set D := f s + κ - g s with hD
      set aa := f s - g s with haa
      have hcase (i : I) : D i = aa i ∨ (aa i ≤ D i ∧ d i < 0) ∨ (d i = 0 ∧ D i = 0) := by
        have hDi : D i = aa i + κ i := by simp only [hD, haa, Pi.sub_apply, Pi.add_apply]; ring
        by_cases hκ0 : κ i = 0
        · left; rw [hDi, hκ0, add_zero]
        · right
          have hri : reflect i = true := by
            by_contra hri
            apply hκ0
            have : k i = fun _ ↦ 0 := by funext r; simp [hkdef, hri]
            simp [hκ, this]
          have hXs0 : X s i = 0 := by
            by_contra hne
            have hpos : 0 < X s i := lt_of_le_of_ne (hX0 s i hri) (Ne.symm hne)
            apply hκ0
            have hz := floorRegulator_hasDerivAt_zero hH (pathCoordinate χ i) hsH (by
              have : X s i = floorReflection (pathCoordinate χ i) (projIcc 0 H hH s) := by
                rw [hXp, ← hx]
                change (if reflect i = true then floorReflection (pathCoordinate χ i)
                  else pathCoordinate χ i) (projIcc 0 H hH s) = _
                simp only [hri, ite_true]
              rw [← this]; exact hpos)
            have hk' : k i = fun r ↦ floorRegulator (pathCoordinate χ i) (projIcc 0 H hH r) := by
              funext r; simp [hkdef, hri]
            have hki := hkd' i
            rw [hk'] at hki
            exact hki.unique hz
          have hκpos : 0 ≤ κ i := (hkmono i).deriv_nonneg
          rcases lt_or_eq_of_le (hY0 s i hri) with hYpos | hYz
          · left
            refine ⟨by rw [hDi]; linarith, ?_⟩
            simp only [hd, Pi.sub_apply, hXs0]; linarith
          · right
            have hXmin : IsLocalMin (fun r ↦ X r i) s :=
              Eventually.of_forall fun r ↦ by simp only [hXs0]; exact hX0 r i hri
            have hYmin : IsLocalMin (fun r ↦ Y r i) s :=
              Eventually.of_forall fun r ↦ by simp only [← hYz]; exact hY0 r i hri
            have hX' := hXmin.hasDerivAt_eq_zero (hasDerivAt_pi.mp hXd i)
            have hY' := hYmin.hasDerivAt_eq_zero (hasDerivAt_pi.mp hYd i)
            refine ⟨by simp only [hd, Pi.sub_apply, hXs0, ← hYz, sub_self], ?_⟩
            simp only [hD, Pi.sub_apply]
            rw [hX', hY', sub_self]
      obtain ⟨h₁, hh₁, hstep⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (weighted_regulator_step w hcase)
      obtain ⟨hdef, h₀, hh₀, hosl⟩ := (tubeR s hsT).2 hsH.2
      have hgs' : g s = F s (Y s) := by
        have := hgF ⟨s, hsH.1.le, hsH.2.le⟩
        rw [hYv ⟨s, hsH.1.le, hsH.2.le⟩]; exact this
      have hvd : HasDerivAt (fun r ↦ X r - Y r) D s := hXd.sub hYd
      have hφd : HasDerivAt φ (deriv φ s) s := hφs.hasDerivAt
      apply le_of_forall_pos_le_add
      intro ε hε
      have hε' : 0 < ε / (W + 1) := div_pos hε (by linarith)
      have hlo := (hasDerivAt_iff_isLittleO.mp hvd).def hε'
      have hev : ∀ᶠ r in 𝓝[>] s, slope φ s r ≤ μ * φ s + c + m s + ε := by
        filter_upwards [nhdsWithin_le_nhds hlo,
          Ioo_mem_nhdsGT (show s < s + min h₀ h₁ from by
            linarith [lt_min hh₀ (show 0 < h₁ from hh₁)])]
          with r hr1 hr2
        set h := r - s with hh
        have hh0 : 0 < h := by linarith [hr2.1]
        have hhlt : h < min h₀ h₁ := by linarith [hr2.2]
        have hrem : ‖L ((X r - Y r) - (X s - Y s) - h • D)‖ ≤ W * (ε / (W + 1) * h) := by
          refine (hWL _).trans (mul_le_mul_of_nonneg_left ?_ hW0)
          simpa [Real.norm_eq_abs, abs_of_pos hh0] using hr1
        have hs1 : ‖L (d + h • D)‖ ≤ ‖L (d + h • aa)‖ :=
          hstep ⟨hh0, hhlt.trans_le (min_le_right _ _)⟩
        have hs2 := hosl h ⟨hh0, hhlt.trans_le (min_le_left _ _)⟩
        have hsplit : d + h • aa = (d + h • (F s (X s) - F s (Y s))) +
            h • (f s - F s (X s)) := by
          simp only [haa, hgs', smul_sub]; abel
        have hφr : φ r ≤ ‖L (d + h • D)‖ + W * (ε / (W + 1) * h) := by
          have : X r - Y r = (d + h • D) + ((X r - Y r) - (X s - Y s) - h • D) := by
            simp only [hd]; abel
          change ‖L (X r - Y r)‖ ≤ _
          rw [this, map_add]
          exact (norm_add_le _ _).trans (add_le_add le_rfl hrem)
        have hstep2 : ‖L (d + h • aa)‖ ≤ (1 + h * μ) * φ s + h * (c + m s) := by
          rw [hsplit, map_add, map_smul]
          refine (norm_add_le _ _).trans (add_le_add hs2 ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
          exact mul_le_mul_of_nonneg_left hdef hh0.le
        have hWε : W * (ε / (W + 1) * h) ≤ ε * h := by
          rw [← mul_assoc, mul_div_assoc', mul_comm W ε, mul_div_assoc]
          have : W / (W + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hε.le hh0.le)]
        rw [slope_def_field, div_le_iff₀ (by linarith [hr2.1])]
        change φ r - φ s ≤ (μ * φ s + c + m s + ε) * h
        nlinarith [hφr, hs1, hstep2, hWε]
      exact le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hφd).mono_left
        (nhdsWithin_mono s (show Ioi s ⊆ {s}ᶜ from fun r hr ↦ ne_of_gt hr))) hev
    have hφ0 : φ 0 ≤ δ := by
      change ‖L (X 0 - Y 0)‖ ≤ δ
      rw [show X 0 = x ⟨0, le_rfl, hH⟩ from hXv ⟨0, le_rfl, hH⟩,
        show Y 0 = y ⟨0, le_rfl, hH⟩ from hYv ⟨0, le_rfl, hH⟩, hx0, hy0']
      exact hstart
    have hgr := ae_gronwall hT0 hφac (hm.mono_set (by
      rw [uIcc_of_le hT0, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl hTH))
      (fun s hs ↦ hm0 s ⟨hs.1, hs.2.trans hTH⟩) hφ0 hderiv
    intro t ht
    have hts : (t : ℝ) ∈ Icc 0 (T : ℝ) := ⟨t.property.1, ht⟩
    have h := hgr t hts
    have hmax : (0 : ℝ) ≤ max 1 (Real.exp (μ * t)) := le_max_of_le_left zero_le_one
    have hb := mul_le_mul_of_nonneg_left (hbudget t) hmax
    change ‖L (X t - Y t)‖ ≤ _ at h
    rw [hXv, hYv] at h
    linarith
  -- the path never reaches the tube's edge
  have hmaxH (t : HorizonTime H) : max 1 (Real.exp (μ * t)) ≤ max 1 (Real.exp (μ * H)) := by
    rcases le_total 0 μ with hμ | hμ
    · exact max_le_max le_rfl (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hμ))
    · exact max_le (le_max_left _ _) ((Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg hμ t.property.1)).trans (le_max_left _ _))
  have hbnd (t : HorizonTime H) : gronwallBound δ μ c t + max 1 (Real.exp (μ * t)) * Δ < r := by
    have h1 := gronwallBound_le_max (δ := δ) (μ := μ) (ε := c) (h := H) hc t.property
    have h2 := mul_le_mul_of_nonneg_right (hmaxH t) hΔ
    linarith
  let p : C(HorizonTime H, I → ℝ) := ⟨fun t ↦ L (x t - y t), by fun_prop⟩
  have hinside : ∀ t : HorizonTime H, ‖L (x t - y t)‖ < r := by
    by_contra hne
    push Not at hne
    have hp0 : ‖p ⟨0, le_rfl, hH⟩‖ < r := by
      change ‖L (x ⟨0, le_rfl, hH⟩ - y ⟨0, le_rfl, hH⟩)‖ < r
      rw [hx0, hy0']
      have : 0 ≤ max 1 (Real.exp (μ * H)) * Δ := mul_nonneg (le_max_of_le_left zero_le_one) hΔ
      linarith [le_max_left δ (gronwallBound δ μ c H)]
    obtain ⟨T, -, hT, hpre⟩ := continuousPath_first_exit hH p hp0 hne
    have h := key T hpre T le_rfl
    change ‖L (x T - y T)‖ = r at hT
    linarith [hbnd T]
  intro t
  exact ⟨key ⟨H, hH, le_rfl⟩ (fun s _ ↦ (hinside s).le) t t.property.2, hinside t⟩

end
end MindFormal
