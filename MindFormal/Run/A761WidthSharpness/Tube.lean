import MindFormal.Run.CountableContinuationRepair.SharpPath
import MindFormal.Equations.BoxCoefficients
import MindFormal.Tools.Corridor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The controlled-path transfer on a run's pathwise native equations. A deterministic
controlled path `S` solves the complete drift with a continuous control in place of the
innovation, the control vanishing on the traces (which follow D4 exactly), from the run's
own start. If the run's innovation stays within `ζ` of the control, the controlled
path's activities stay above `δ`, and the run reads the controlled path's focus mode as
long as it stays within `δ` of it, then the run stays within `ζ e^{Lt} < δ` of the
controlled path throughout, with `L` the drift's proved Lipschitz constant on the box
around the controlled path. No activity push occurs, and the run's mode is the controlled
one throughout. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The activity push of a coordinate (zero off the activities). -/
def pushTerm (P : SharpPath N n T Λ) (s : ℝ) : CoordinateIndex (Fin N) n T Λ → ℝ
  | .inr (.inl i) => P.realPush s i
  | _ => 0

/-- Every coordinate's equation from zero: start, integrated complete drift, innovation and,
on the activities, the floor push. -/
theorem coord_eq (P : SharpPath N n T Λ) (c : CoordinateIndex (Fin N) n T Λ)
    {s : ℝ} (hs : 0 ≤ s) :
    P.state s c = P.state 0 c +
      (∫ u in (0 : ℝ)..s, assembledDrift P.data (P.input u) (P.pulse u) (P.state u) c) +
      P.driver s.toNNReal c + pushTerm P s c := by
  have hd0 : P.driver (0 : ℝ).toNNReal c = 0 := by
    rw [Real.toNNReal_zero, P.driver_zero]; rfl
  rcases c with ij | (i | (ibt | il))
  · have h := P.increment (.inl ij) rfl le_rfl hs
    rw [hd0] at h
    simp only [pushTerm]
    linarith
  · have h := P.activity_increment i le_rfl hs
    have hp0 := (P.reflection_field i).1
    rw [hd0, hp0] at h
    simp only [pushTerm]
    change mindActivity (P.state s) i = mindActivity (P.state 0) i + _ + _ + _
    have he : (∫ u in (0 : ℝ)..s, P.data.activity.ν *
        (P.target i u - mindActivity (P.state u) i)) =
        ∫ u in (0 : ℝ)..s, assembledDrift P.data (P.input u) (P.pulse u) (P.state u)
          (.inr (.inl i)) := rfl
    rw [he] at h
    linarith
  · have h := P.increment (.inr (.inr (.inl ibt))) rfl le_rfl hs
    rw [hd0] at h
    simp only [pushTerm]
    linarith
  · have h := P.increment (.inr (.inr (.inr il))) rfl le_rfl hs
    rw [hd0] at h
    simp only [pushTerm]
    linarith

/-- **The controlled-path transfer.** See the module docstring. -/
theorem controlled_transfer (P : SharpPath N n T Λ) (hd : PhysicalCoefficientRegularity P.data)
    {t δ ζ U R : ℝ} (ht : 0 ≤ t) (hζ : 0 ≤ ζ)
    (S : ℝ → MindState (Fin N) n T Λ) (hS : Continuous S)
    (q : ℝ → Fin N → ℝ) (hq : ∀ s i, q s i ∈ ({0, 1} : Set ℝ))
    (ctrl : ℝ → MindState (Fin N) n T Λ)
    (hint : ∀ c, IntervalIntegrable
      (fun u ↦ assembledDrift P.data (P.input u) (q u) (S u) c) volume 0 t)
    (hSeq : ∀ s ∈ Icc 0 t, ∀ c, S s c = S 0 c +
      (∫ u in (0 : ℝ)..s, assembledDrift P.data (P.input u) (q u) (S u) c) + ctrl s c)
    (hstart : P.state 0 = S 0)
    (hdrv : ∀ s ∈ Icc 0 t, ∀ c, |P.driver s.toNNReal c - ctrl s c| ≤ ζ)
    (hU : ∀ s ∈ Icc 0 t, ‖P.input s‖ ≤ U)
    (hR : ∀ s ∈ Icc 0 t, ‖S s‖ + δ ≤ R)
    (hpos : ∀ s ∈ Icc 0 t, ∀ i, δ < mindActivity (S s) i)
    (hStr : ∀ s ∈ Icc 0 t, ∀ i, 0 ≤ mindTrace (S s) i)
    (hmode : ∀ τ ∈ Icc 0 t, (∀ s ∈ Icc 0 τ, ‖P.state s - S s‖ ≤ δ) →
      ∀ s ∈ Icc 0 τ, P.pulse s = q s)
    (hsmall : ζ * Real.exp ((fullBoxLipschitz P.data hd U R : ℝ) * t) < δ) :
    (∀ s ∈ Icc 0 t, ‖P.state s - S s‖ < δ) ∧ ∀ s ∈ Icc 0 t, P.pulse s = q s := by
  set L : ℝ := (fullBoxLipschitz P.data hd U R : ℝ) with hLdef
  have hL : 0 ≤ L := (fullBoxLipschitz P.data hd U R).coe_nonneg
  have hδ : 0 < δ := lt_of_le_of_lt (mul_nonneg hζ (Real.exp_pos _).le) hsmall
  set g : ℝ → ℝ := fun s ↦ ‖P.state s - S s‖ with hgdef
  have hgc : Continuous g := (P.state.continuous.sub hS).norm
  have hg0 : g 0 = 0 := by simp [hgdef, hstart]
  -- the estimate on any prefix where the run stays within δ
  have key : ∀ τ ∈ Icc 0 t, (∀ s ∈ Icc 0 τ, g s ≤ δ) →
      ∀ s ∈ Icc 0 τ, g s ≤ ζ * Real.exp (L * s) := by
    intro τ hτ hclose
    have hmode' := hmode τ hτ hclose
    have hτt : τ ≤ t := hτ.2
    -- the push vanishes on [0, τ]
    have hpush : ∀ s ∈ Icc 0 τ, ∀ c, pushTerm P s c = 0 := by
      intro s hs c
      rcases c with ij | (i | (ibt | il)) <;> try rfl
      simp only [pushTerm]
      rw [← (P.reflection_field i).1]
      refine ((P.reflection_field i).2.2.2 0 s le_rfl hs.1 fun u hu ↦ ?_).symm
      have hu' : u ∈ Icc 0 t := ⟨hu.1, hu.2.trans (hs.2.trans hτt)⟩
      have h1 := hpos u hu' i
      have h2 := hclose u ⟨hu.1, hu.2.trans hs.2⟩
      have h3 : |mindActivity (P.state u) i - mindActivity (S u) i| ≤ g u :=
        norm_le_pi_norm (P.state u - S u) (.inr (.inl i))
      have := (abs_le.mp h3).1
      linarith
    -- Lipschitz bound on the integrand
    have hlip : ∀ u ∈ Icc 0 τ, ‖assembledDrift P.data (P.input u) (q u) (P.state u) -
        assembledDrift P.data (P.input u) (q u) (S u)‖ ≤ L * g u := by
      intro u hu
      have hu' : u ∈ Icc 0 t := ⟨hu.1, hu.2.trans hτt⟩
      have hl := physicalDrift_box_lipschitz P.data hd (R := R) (P.input u) (q u) (hU u hu')
        (P.input_nonneg u) (hq u)
      have hmemP : P.state u ∈
          {s : MindState (Fin N) n T Λ | ‖s‖ ≤ R ∧ ∀ i, 0 ≤ mindTrace s i} := by
        refine ⟨?_, fun i ↦ (P.physical u).2 i⟩
        have := norm_le_insert' (P.state u) (S u)
        have h2 := hclose u hu
        have h3 := hR u hu'
        calc ‖P.state u‖ ≤ ‖S u‖ + ‖P.state u - S u‖ := by
              have := norm_sub_norm_le (P.state u) (S u); linarith
          _ ≤ ‖S u‖ + δ := by linarith
          _ ≤ R := h3
      have hmemS : S u ∈ {s : MindState (Fin N) n T Λ | ‖s‖ ≤ R ∧ ∀ i, 0 ≤ mindTrace s i} :=
        ⟨by linarith [hR u hu', hδ.le], hStr u hu'⟩
      have h := hl.dist_le_mul _ hmemP _ hmemS
      simpa [dist_eq_norm] using h
    -- each coordinate
    have hcoord : ∀ s ∈ Icc 0 τ, ∀ c, |(P.state s - S s) c| ≤ ζ + L * ∫ u in (0 : ℝ)..s, g u := by
      intro s hs c
      have hs' : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans hτt⟩
      have hP := coord_eq P c hs.1
      have hSs := hSeq s hs' c
      rw [hpush s hs c, add_zero] at hP
      have hcongr : (∫ u in (0 : ℝ)..s,
          assembledDrift P.data (P.input u) (P.pulse u) (P.state u) c) =
          ∫ u in (0 : ℝ)..s, assembledDrift P.data (P.input u) (q u) (P.state u) c := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hs.1] at hu
        simp only
        rw [hmode' u ⟨hu.1, hu.2.trans hs.2⟩]
      have hiP : IntervalIntegrable
          (fun u ↦ assembledDrift P.data (P.input u) (q u) (P.state u) c) volume 0 s := by
        have := P.drift_integrable c le_rfl hs.1
        refine this.congr ?_
        rw [uIoc_of_le hs.1]
        intro u hu
        simp only
        rw [hmode' u ⟨hu.1.le, hu.2.trans hs.2⟩]
      have hiS : IntervalIntegrable
          (fun u ↦ assembledDrift P.data (P.input u) (q u) (S u) c) volume 0 s :=
        (hint c).mono_set (by
          rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hs'.2)
      have hdiff : (P.state s - S s) c =
          (∫ u in (0 : ℝ)..s, (assembledDrift P.data (P.input u) (q u) (P.state u) c -
            assembledDrift P.data (P.input u) (q u) (S u) c)) +
          (P.driver s.toNNReal c - ctrl s c) := by
        rw [intervalIntegral.integral_sub hiP hiS, Pi.sub_apply, hP, hSs, hcongr,
          congrFun hstart c]
        ring
      rw [hdiff]
      have hbd : |∫ u in (0 : ℝ)..s, (assembledDrift P.data (P.input u) (q u) (P.state u) c -
            assembledDrift P.data (P.input u) (q u) (S u) c)| ≤ ∫ u in (0 : ℝ)..s, L * g u := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le hs.1
        · refine Filter.Eventually.of_forall fun u hu ↦ ?_
          have h1 := hlip u ⟨hu.1.le, hu.2.trans hs.2⟩
          have h2 := norm_le_pi_norm (assembledDrift P.data (P.input u) (q u) (P.state u) -
            assembledDrift P.data (P.input u) (q u) (S u)) c
          simp only [Pi.sub_apply] at h2
          exact h2.trans h1
        · exact (continuous_const.mul hgc).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul] at hbd
      exact (abs_add_le _ _).trans (by linarith [hdrv s hs' c])
    have hineq : ∀ s ∈ Icc 0 τ, g s ≤ ζ + L * ∫ u in (0 : ℝ)..s, g u := by
      intro s hs
      have hn : 0 ≤ ζ + L * ∫ u in (0 : ℝ)..s, g u := by
        have : 0 ≤ ∫ u in (0 : ℝ)..s, g u :=
          intervalIntegral.integral_nonneg hs.1 fun u _ ↦ norm_nonneg _
        positivity
      exact (pi_norm_le_iff_of_nonneg hn).mpr fun c ↦ by
        rw [Real.norm_eq_abs]; exact hcoord s hs c
    exact pathwise_integral_gronwall hζ hL g hgc (fun s _ ↦ norm_nonneg _) hineq
  -- the bootstrap
  have hlt : ∀ s ∈ Icc 0 t, g s < δ := by
    by_contra hcon
    push Not at hcon
    set Bad := {s | s ∈ Icc 0 t ∧ δ ≤ g s} with hBad
    have hne : Bad.Nonempty := hcon
    have hcl : IsClosed Bad := isClosed_Icc.inter (isClosed_le continuous_const hgc)
    have hbdd : BddBelow Bad := ⟨0, fun s hs ↦ hs.1.1⟩
    set τ := sInf Bad with hτdef
    have hτ : τ ∈ Bad := hcl.csInf_mem hne hbdd
    have hbefore : ∀ s ∈ Icc 0 t, s < τ → g s < δ := by
      intro s hs hsτ
      by_contra hn
      push Not at hn
      exact absurd (csInf_le hbdd ⟨hs, hn⟩) (not_le.mpr hsτ)
    have hτpos : 0 < τ := by
      rcases hτ.1.1.lt_or_eq with h | h
      · exact h
      · exfalso
        have := hτ.2
        rw [← h, hg0] at this
        linarith
    have hτle : g τ ≤ δ := by
      have hlim : Filter.Tendsto g (nhdsWithin τ (Iio τ)) (nhds (g τ)) :=
        hgc.continuousAt.continuousWithinAt.tendsto
      apply le_of_tendsto hlim
      have hmem : Ioo 0 τ ∈ nhdsWithin τ (Iio τ) := Ioo_mem_nhdsLT hτpos
      filter_upwards [hmem] with s hs
      exact (hbefore s ⟨hs.1.le, hs.2.le.trans hτ.1.2⟩ hs.2).le
    have hclose : ∀ s ∈ Icc 0 τ, g s ≤ δ := by
      intro s hs
      rcases hs.2.lt_or_eq with h | h
      · exact (hbefore s ⟨hs.1, hs.2.trans hτ.1.2⟩ h).le
      · rw [h]; exact hτle
    have hk := key τ hτ.1 hclose τ ⟨hτ.1.1, le_rfl⟩
    have hexp : ζ * Real.exp (L * τ) ≤ ζ * Real.exp (L * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.1.2 hL)) hζ
    linarith [hτ.2]
  refine ⟨hlt, ?_⟩
  exact hmode t ⟨ht, le_rfl⟩ fun s hs ↦ (hlt s hs).le

end
end MindFormal.A761WidthSharpness
