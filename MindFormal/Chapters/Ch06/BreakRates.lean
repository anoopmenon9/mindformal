import MindFormal.Chapters.Ch06.BreakMembers
import MindFormal.Chapters.Ch06.ClauseProofs
import MindFormal.Chapters.Ch06.AccumulatedReserve
set_option linter.style.header false
set_option linter.style.whitespace false
set_option synthInstance.maxSize 4096

/-!
11.12 paragraph 4: the complete input rate (SB1) of the answer on each break member's own reference.
Through the break [0,1) the reference's world is u₀ = 0, u₁ = 1 with no focus, the drive is
u + q/100 and the residue zero, so the answer's complete raw input is Σⱼ W₀ⱼxⱼ. Every coordinate of
the reference is its start plus the integral of its complete drift, which along the path is
continuous; the input is therefore differentiable with rate 𝒢 = Σⱼ(Ẇ₀ⱼxⱼ + W₀ⱼẋⱼ), Ẇ the full II
drift with both writers and ẋⱼ = ν(Tⱼ − xⱼ). Its value at entry is decided exactly by the kernel,
and its sign persists on an interval [0,δ], on which the input is strictly monotone.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory RationalMind Filter Topology
open scoped NNReal

variable {D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)} {C : Certificate 2 1 (Fin 1) (Fin 1)}

/-- 11.12 paragraph 4: the break world, u₀ = 0, u₁ = 1. -/
def breakWorld : Fin 2 → ℝ := ![0, 1]

/-- 11.12 paragraph 4: through [0,1) the member's own reference reads the break world with no
focus. -/
theorem breakReference_input_mode (hF : BreakFacts D C) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (D.reference hF.admissible hF.wellPosed).input t = breakWorld ∧
    (D.reference hF.admissible hF.wellPosed).mode t = 0 := by
  have hm : t ∈ Ico (0 : ℝ) (D.breaks D.schedule.length) := by
    rw [hF.length, hF.breaks8]; push_cast; exact ht
  obtain ⟨k, hk, hkt⟩ := D.exists_piece_Ico hm
  have hp : D.pieceAt k ∈ D.schedule := by
    simp only [pieceAt, List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  constructor
  · change schedRead inputRead D.schedule 0 t = _
    rw [D.schedRead_on_piece inputRead hF.wellPosed hk hkt]
    obtain ⟨h0', h1'⟩ := hF.input _ hp
    funext i
    fin_cases i <;> simp [inputRead, h0', h1', reval, breakWorld]
  · change schedRead focusRead D.schedule 0 t = _
    rw [D.schedRead_on_piece focusRead hF.wellPosed hk hkt]
    funext i
    simp [focusRead, hF.focus _ hp i]

/-- 11.12: the member's complete drift along its own reference under the break world, no focus. -/
def breakDrift (hF : BreakFacts D C) (t : ℝ) : MindState (Fin 2) 1 (Fin 1) (Fin 1) :=
  assembledDrift (D.drift hF.admissible) breakWorld 0
    ((D.reference hF.admissible hF.wellPosed).path.IccExtend
      (D.horizon hF.wellPosed).coe_nonneg t)

theorem breakDrift_continuous (hF : BreakFacts D C) : Continuous (breakDrift hF) := by
  set R := D.reference hF.admissible hF.wellPosed
  set st := fun s ↦ R.path.IccExtend (D.horizon hF.wellPosed).coe_nonneg s
  have hst : Continuous st := (R.path.IccExtend _).continuous
  have hw : ‖breakWorld‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    fin_cases i <;> simp [breakWorld]
  have hwn : 0 ≤ breakWorld := fun i ↦ by fin_cases i <;> simp [breakWorld]
  have hq : ∀ i, (0 : Fin 2 → ℝ) i ∈ ({0, 1} : Set ℝ) := fun _ ↦ by simp
  have hq0 : ‖(0 : Fin 2 → ℝ)‖ ≤ 1 := by simp
  have hbound (s t : ℝ) : ‖breakDrift hF s - breakDrift hF t‖ ≤
      fullBoxLipschitz (D.drift hF.admissible) (D.physicalRegular hF.admissible) 1 ‖R.path‖ *
        ‖st s - st t‖ := by
    have h := physicalDrift_box_difference (D.drift hF.admissible)
      (D.physicalRegular hF.admissible) zero_le_one (norm_nonneg R.path) breakWorld 0 breakWorld 0
      (st s) (st t) hw hq0 (R.extend_norm_le s) hw hq0 (R.extend_norm_le t) hwn hwn hq hq
      (R.extend_physical s).2 (R.extend_physical t).2
    have h' : ‖breakDrift hF s - breakDrift hF t‖ ≤
        fullBoxLipschitz (D.drift hF.admissible) (D.physicalRegular hF.admissible) 1 ‖R.path‖ *
          (‖breakWorld - breakWorld‖ + ‖(0 : Fin 2 → ℝ) - 0‖ + ‖st s - st t‖) := h
    simpa using h'
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ hbound s t) ?_
  have := ((hst.tendsto t).sub_const (st t)).norm
  simpa using this.const_mul _

/-- 11.12: a coordinate of the reference written as its start plus the integral of the drift
along the path under the break world, at every real time. -/
def breakCoord (hF : BreakFacts D C) (c : CoordinateIndex (Fin 2) 1 (Fin 1) (Fin 1)) (t : ℝ) : ℝ :=
  (D.start c : ℝ) + ∫ u in (0:ℝ)..t, breakDrift hF u c

theorem breakCoord_hasDerivAt (hF : BreakFacts D C) (c : CoordinateIndex (Fin 2) 1 (Fin 1) (Fin 1))
    (t : ℝ) : HasDerivAt (breakCoord hF c) (breakDrift hF t c) t := by
  have hc : Continuous fun u ↦ breakDrift hF u c :=
    (continuous_apply c).comp (breakDrift_continuous hF)
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

theorem breakCoord_eq (hF : BreakFacts D C) (c : CoordinateIndex (Fin 2) 1 (Fin 1) (Fin 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (D.reference hF.admissible hF.wellPosed).path.IccExtend
      (D.horizon hF.wellPosed).coe_nonneg t c =
      breakCoord hF c t := by
  set R := D.reference hF.admissible hF.wellPosed
  have hH : (D.horizon hF.wellPosed : ℝ) = 1 := by
    change ((D.breaks D.schedule.length : ℚ) : ℝ) = 1
    rw [hF.length, hF.breaks8]; norm_num
  have htH : t ∈ Icc 0 (D.horizon hF.wellPosed : ℝ) := by rw [hH]; exact ht
  rw [learningReference_integral R c htH]
  unfold breakCoord
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_ne_point 1] with u hu1 hu
  rw [uIoc_of_le ht.1] at hu
  have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, lt_of_le_of_ne (hu.2.trans ht.2) hu1⟩
  obtain ⟨hi, hm⟩ := breakReference_input_mode hF hu'
  unfold learningForcing breakDrift
  rw [hi, hm]

/-- 11.12 (SB1): the answer's complete input rate along the extended reference: Σⱼ(Ẇ₀ⱼxⱼ +
W₀ⱼẋⱼ), the drifts the complete ones under the break world. -/
def breakRate (hF : BreakFacts D C) (t : ℝ) : ℝ :=
  ∑ j : Fin 2, (breakDrift hF t (.inl (0, j)) * breakCoord hF (.inr (.inl j)) t +
    breakCoord hF (.inl (0, j)) t * breakDrift hF t (.inr (.inl j)))

theorem breakRate_continuous (hF : BreakFacts D C) : Continuous (breakRate hF) := by
  have hd (c : CoordinateIndex (Fin 2) 1 (Fin 1) (Fin 1)) : Continuous fun t ↦ breakDrift hF t c :=
    (continuous_apply c).comp (breakDrift_continuous hF)
  have hc (c : CoordinateIndex (Fin 2) 1 (Fin 1) (Fin 1)) : Continuous (breakCoord hF c) :=
    continuous_iff_continuousAt.mpr fun t ↦ (breakCoord_hasDerivAt hF c t).continuousAt
  unfold breakRate
  fun_prop

/-- 11.12: the extended input Σⱼ W₀ⱼxⱼ has the rate at every time. -/
theorem breakInput_hasDerivAt (hF : BreakFacts D C) (t : ℝ) :
    HasDerivAt
      (fun s ↦ ∑ j : Fin 2, breakCoord hF (.inl (0, j)) s * breakCoord hF (.inr (.inl j)) s)
      (breakRate hF t) t := by
  unfold breakRate
  apply HasDerivAt.fun_sum
  intro j _
  have h := (breakCoord_hasDerivAt hF (.inl (0, j)) t).mul
    (breakCoord_hasDerivAt hF (.inr (.inl j)) t)
  convert h using 1

/-- 11.12: on [0,1) the reference's complete raw input of the answer is the extended Σⱼ W₀ⱼxⱼ. -/
theorem breakInput_eq (hF : BreakFacts D C) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    let R := D.reference hF.admissible hF.wellPosed
    let st := fun s ↦ R.path.IccExtend (D.horizon hF.wellPosed).coe_nonneg s
    rawInput (fun j ↦ (D.drift hF.admissible).drive (R.input t j) (R.mode t j)
        (mindValue (st t) j)) (fun j ↦ (D.drift hF.admissible).residue (mindTrace (st t) j))
        (mindRelation (st t)) (mindActivity (st t)) 0 =
      ∑ j : Fin 2, breakCoord hF (.inl (0, j)) t * breakCoord hF (.inr (.inl j)) t := by
  intro R st
  obtain ⟨hi, hm⟩ := breakReference_input_mode hF ht
  have hdr := hF.drive
  have hdrive (u q : ℝ) (v : Fin 1 → Fin 1 → ℝ) :
      (D.drift hF.admissible).drive u q v = u + q / 100 := by
    change (D.driveInput : ℝ) * u + (D.driveFocus : ℝ) * q = _
    rw [hdr.1, hdr.2]; push_cast; ring
  have hres (r : Fin 1 → ℝ) : (D.drift hF.admissible).residue r = 0 := by
    change ∑ l, ((D.residue l : ℚ) : ℝ) * r l = 0
    simp [hF.residue]
  have hi' : R.input t = breakWorld := hi
  have hm' : R.mode t = 0 := hm
  unfold rawInput
  simp only [hdrive, hres, hi', hm', breakWorld]
  have hc (c : CoordinateIndex (Fin 2) 1 (Fin 1) (Fin 1)) : st t c = breakCoord hF c t :=
    breakCoord_eq hF c ⟨ht.1, ht.2.le⟩
  simp [mindRelation, mindActivity, hc]

/-- 11.12: the rate at entry is the rational the drift expressions give at the member's start. -/
def breakRateQ (D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)) : ℚ :=
  let ρ := Sum.elim D.start (Sum.elim (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1)
    (fun _ : Fin 2 ↦ (0 : ℚ)))
  ∑ j : Fin 2, ((D.driftE (.inl (0, j))).evalQ ρ * D.start (.inr (.inl j)) +
    D.start (.inl (0, j)) * (D.driftE (.inr (.inl j))).evalQ ρ)

theorem breakRate_zero (hF : BreakFacts D C) : breakRate hF 0 = breakRateQ D := by
  set R := D.reference hF.admissible hF.wellPosed
  have h0 : R.path.IccExtend (D.horizon hF.wellPosed).coe_nonneg 0 = fun c ↦ (D.start c : ℝ) := by
    funext c
    rw [learningReference_integral R c ⟨le_rfl, (D.horizon hF.wellPosed).coe_nonneg⟩]
    simp
    rfl
  have hc0 (c : CoordinateIndex (Fin 2) 1 (Fin 1) (Fin 1)) : breakCoord hF c 0 = D.start c := by
    simp [breakCoord]
  have hs : ∀ i l, 0 ≤ mindTrace (fun c ↦ (D.start c : ℝ)) i l := by
    intro i l
    change (0 : ℝ) ≤ (D.start (.inr (.inr (.inr (i, l)))) : ℝ)
    exact_mod_cast hF.wellPosed.start_trace i l
  have hcast : (fun v ↦ ((Sum.elim D.start (Sum.elim (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1)
      (fun _ : Fin 2 ↦ (0 : ℚ))) v : ℚ) : ℝ)) =
      Sum.elim (fun c ↦ (D.start c : ℝ)) (Sum.elim breakWorld (0 : Fin 2 → ℝ)) := by
    funext v
    rcases v with v | (i | i)
    · rfl
    · fin_cases i <;> simp [breakWorld]
    · simp
  have hd (c : CoordinateIndex (Fin 2) 1 (Fin 1) (Fin 1)) : breakDrift hF 0 c =
      ((D.driftE c).evalQ (Sum.elim D.start (Sum.elim
        (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1) (fun _ : Fin 2 ↦ (0 : ℚ)))) : ℝ) := by
    unfold breakDrift
    rw [h0, D.drift_eval hF.admissible breakWorld 0 _ hs c, RExpr.evalQ_cast, hcast]
  unfold breakRate breakRateQ
  simp only [hd, hc0]
  push_cast
  rfl

/-- 11.12 paragraph 4, THE COMPLETE INPUT RATE AND ITS SIGN. On the member's own reference the
answer's complete raw input has, at every time of [0,δ) inside the break, derivative the complete
rate Σⱼ(Ẇ₀ⱼxⱼ + W₀ⱼẋⱼ); that rate tends at entry to the rational value given by the drift at
the start; and if this value is positive (negative), then for some δ ∈ (0,1) the rate is positive
(negative) on [0,δ] and the input strictly increases (decreases) there. -/
theorem breakRate_sign (hF : BreakFacts D C) :
    let R := D.reference hF.admissible hF.wellPosed
    let st := fun s ↦ R.path.IccExtend (D.horizon hF.wellPosed).coe_nonneg s
    let I := fun t ↦ rawInput (fun j ↦ (D.drift hF.admissible).drive (R.input t j) (R.mode t j)
        (mindValue (st t) j)) (fun j ↦ (D.drift hF.admissible).residue (mindTrace (st t) j))
        (mindRelation (st t)) (mindActivity (st t)) 0
    (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt I (breakRate hF t) t) ∧
    Tendsto (breakRate hF) (𝓝[≥] 0) (𝓝 (breakRateQ D)) ∧
    (0 < breakRateQ D → ∃ δ, 0 < δ ∧ δ < 1 ∧ (∀ t ∈ Icc 0 δ, 0 < breakRate hF t) ∧
      StrictMonoOn I (Icc 0 δ)) ∧
    (breakRateQ D < 0 → ∃ δ, 0 < δ ∧ δ < 1 ∧ (∀ t ∈ Icc 0 δ, breakRate hF t < 0) ∧
      StrictAntiOn I (Icc 0 δ)) := by
  intro R st I
  set Ĩ := fun s ↦ ∑ j : Fin 2, breakCoord hF (.inl (0, j)) s * breakCoord hF (.inr (.inl j)) s
  have hI : ∀ t ∈ Ico (0 : ℝ) 1, I t = Ĩ t := fun t ht ↦ breakInput_eq hF ht
  have hrc := breakRate_continuous hF
  have hr0 := breakRate_zero hF
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt I (breakRate hF t) t := by
    intro t ht
    refine (breakInput_hasDerivAt hF t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hI s ⟨hs.1.le, hs.2⟩
  have hlim : Tendsto (breakRate hF) (𝓝[≥] 0) (𝓝 (breakRateQ D)) := by
    rw [← hr0]; exact hrc.continuousAt.continuousWithinAt
  -- the sign persists on a short interval
  have hpersist (P : ℝ → Prop) (hP : IsOpen {x | P x}) (h0 : P (breakRate hF 0)) :
      ∃ δ, 0 < δ ∧ δ < 1 ∧ ∀ t ∈ Icc 0 δ, P (breakRate hF t) := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), P (breakRate hF t) :=
      hrc.continuousAt.eventually (hP.mem_nhds h0)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨min (ε / 2) (1 / 2), by positivity, by
      have := min_le_right (ε / 2) (1 / 2); linarith, fun t ht ↦ hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have := min_le_left (ε / 2) (1 / 2)
    linarith [ht.2]
  have hmonoEq (δ : ℝ) (hδ : δ < 1) : EqOn I Ĩ (Icc 0 δ) := fun t ht ↦ hI t ⟨ht.1, ht.2.trans_lt hδ⟩
  refine ⟨hderiv, hlim, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · obtain ⟨δ, hδ0, hδ1, hδ⟩ := hpersist (fun x ↦ 0 < x) (isOpen_lt' 0)
      (by rw [hr0]; exact_mod_cast hpos)
    refine ⟨δ, hδ0, hδ1, hδ, ?_⟩
    have hmono : StrictMonoOn Ĩ (Icc 0 δ) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 δ)
      · exact fun t _ ↦ (breakInput_hasDerivAt hF t).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(breakInput_hasDerivAt hF t).deriv]
        exact hδ t ⟨ht.1.le, ht.2.le⟩
    exact hmono.congr (hmonoEq δ hδ1).symm
  · obtain ⟨δ, hδ0, hδ1, hδ⟩ := hpersist (fun x ↦ x < 0) (isOpen_gt' 0)
      (by rw [hr0]; exact_mod_cast hneg)
    refine ⟨δ, hδ0, hδ1, hδ, ?_⟩
    have hanti : StrictAntiOn Ĩ (Icc 0 δ) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 δ)
      · exact fun t _ ↦ (breakInput_hasDerivAt hF t).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(breakInput_hasDerivAt hF t).deriv]
        exact hδ t ⟨ht.1.le, ht.2.le⟩
    exact hanti.congr (hmonoEq δ hδ1).symm

/-- 11.12 paragraph 4: the growth member's rate at entry, 16337/5050000 (the table's 3227/1010000
plus 1/25000 from the answer's entering trace 1/100), and the decay member's, −173/42000. -/
theorem breakRates_entry : breakRateQ breakGrowRational = 16337/5050000 ∧
    breakRateQ breakDecayRational = -173/42000 := by
  decide +kernel

end
end MindFormal
