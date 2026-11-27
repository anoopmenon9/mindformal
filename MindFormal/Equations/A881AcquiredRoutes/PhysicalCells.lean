import MindFormal.Equations.A881AcquiredRoutes.BranchIdentification
import MindFormal.Tools.A881AcquiredRoutes.ClosedSegments
set_option linter.style.header false

/-! A held cell is specified in physical time by Equation I and its
raw/target signs.  Its projective representation is a conclusion.  Cells
may be degenerate: that convention includes an accumulation's continuous
limit without pretending that infinitely many changes are a finite calculation. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set

variable {I : Type*} [Fintype I] [DecidableEq I]

structure HeldCell (x : ℝ → I → ℝ) where
  branch : Branch I
  start : ℝ
  duration : ℝ
  duration_nonneg : 0 ≤ duration
  sigma_positive : 0 < branch.σ
  nu_positive : 0 < branch.ν
  g_nonneg : 0 ≤ branch.g
  target_subset : branch.J ⊆ branch.K
  entering : x start = branch.entering
  signs : ∀ t ∈ Icc (0 : ℝ) duration, branch.PhysicalSigns (x (start + t))
  equation : ∀ t ∈ Ico (0 : ℝ) duration, ∀ i,
    HasDerivWithinAt (fun s => x (start + s) i)
      (branch.ν * (branch.targetAt (x (start + t)) i - x (start + t) i)) (Ici t) t

def HeldCell.localClock {x : ℝ → I → ℝ} (c : HeldCell x) : ℝ → ℝ :=
  accumulatedClock (fun s => c.branch.ν / c.branch.poolAt (x (c.start + s)))

omit [DecidableEq I] in
theorem HeldCell.clock_continuous {x : ℝ → I → ℝ} (hx : Continuous x) (c : HeldCell x) :
    Continuous c.localClock := by
  have hp (s : ℝ) : 0 < c.branch.poolAt (x (c.start + s)) :=
    pool_pos _ _ c.sigma_positive (fun _ => le_max_right _ _)
  have ha : Continuous (fun s => c.branch.ν / c.branch.poolAt (x (c.start + s))) := by
    apply Continuous.div continuous_const _ (fun s => (hp s).ne')
    unfold Branch.poolAt pool rawInput
    fun_prop
  exact continuous_iff_continuousAt.mpr fun s =>
    (accumulatedClock_derivative _ ha s).continuousAt

theorem HeldCell.identification {x : ℝ → I → ℝ} (hx : Continuous x) (c : HeldCell x) :
    StrictMonoOn c.localClock (Icc (0 : ℝ) c.duration) ∧
      ∀ t ∈ Icc (0 : ℝ) c.duration,
        c.branch.V (c.localClock t) = Real.exp (c.branch.ν * t) ∧
        c.branch.x (c.localClock t) = x (c.start + t) ∧
        c.branch.time (c.localClock t) = t := by
  apply c.branch.identify_physical c.sigma_positive c.nu_positive c.g_nonneg
    c.target_subset c.duration_nonneg (fun s => x (c.start + s))
    (by fun_prop) (by simpa using c.entering) c.signs c.equation

omit [DecidableEq I] in
theorem HeldCell.localClock_zero {x : ℝ → I → ℝ} (c : HeldCell x) : c.localClock 0 = 0 := by
  simp [HeldCell.localClock, accumulatedClock]

omit [DecidableEq I] in
theorem HeldCell.clock_surjective {x : ℝ → I → ℝ} (hx : Continuous x) (c : HeldCell x)
    {ℓ : ℝ} (hℓ : ℓ ∈ Icc (0 : ℝ) (c.localClock c.duration)) :
    ∃ t ∈ Icc (0 : ℝ) c.duration, c.localClock t = ℓ := by
  apply intermediate_value_Icc c.duration_nonneg (c.clock_continuous hx).continuousOn
  simpa only [c.localClock_zero] using hℓ

def HeldCell.segment {x : ℝ → I → ℝ} (hx : Continuous x) (c : HeldCell x) : ClosedSegment I where
  branch := c.branch
  start := c.start
  length := c.localClock c.duration
  length_nonneg := by
    have hh := (c.identification hx).1.monotoneOn ⟨le_rfl, c.duration_nonneg⟩
      ⟨c.duration_nonneg, le_rfl⟩ c.duration_nonneg
    simpa only [c.localClock_zero] using hh
  sigma_positive := c.sigma_positive
  nu_positive := c.nu_positive
  raw_nonneg := by
    intro ℓ hℓ i hi
    obtain ⟨t, ht, rfl⟩ := c.clock_surjective hx hℓ
    obtain ⟨hv, hxt, _⟩ := (c.identification hx).2 t ht
    have hVp : 0 < c.branch.V (c.localClock t) := hv ▸ Real.exp_pos _
    have hraw := (c.signs t ht).raw_on i hi
    rw [← hxt, ← c.branch.raw_div hVp.ne'] at hraw
    rw [le_div_iff₀ hVp] at hraw
    simpa only [zero_mul] using hraw

theorem HeldCell.segment_at {x : ℝ → I → ℝ} (hx : Continuous x) (c : HeldCell x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) c.duration) :
    c.localClock t ∈ Icc (0 : ℝ) (c.segment hx).length ∧
      (c.segment hx).clock (c.localClock t) = c.start + t ∧
      c.branch.x (c.localClock t) = x (c.start + t) := by
  have hm := (c.identification hx).1.monotoneOn
  refine ⟨⟨?_, hm ht ⟨c.duration_nonneg, le_rfl⟩ ht.2⟩, ?_,
    ((c.identification hx).2 t ht).2.1⟩
  · simpa only [c.localClock_zero] using hm ⟨le_rfl, c.duration_nonneg⟩ ht ht.1
  · exact congrArg (c.start + ·) ((c.identification hx).2 t ht).2.2

theorem HeldCell.segment_point {x : ℝ → I → ℝ} (hx : Continuous x) (c : HeldCell x)
    {ℓ : ℝ} (hℓ : ℓ ∈ Icc (0 : ℝ) (c.segment hx).length) :
    ∃ t ∈ Icc (0 : ℝ) c.duration,
      (c.segment hx).clock ℓ = c.start + t ∧
      c.branch.x ℓ = x (c.start + t) := by
  obtain ⟨t, ht, rfl⟩ := c.clock_surjective hx hℓ
  exact ⟨t, ht, ((c.segment_at hx ht).2)⟩

/-- Coverage is a statement about actual physical branch intervals,
including endpoints, rather than an assumed formula or an assumed winner.
`S` is finite only when a finite calculation is being claimed. -/
structure HeldAtlas (x : ℝ → I → ℝ) (H : ℝ) (S : Type*) where
  cell : S → HeldCell x
  contained : ∀ s t, t ∈ Icc (0 : ℝ) (cell s).duration → (cell s).start + t ∈ Icc 0 H
  cover : ∀ t ∈ Icc (0 : ℝ) H,
    ∃ s u, u ∈ Icc (0 : ℝ) (cell s).duration ∧ (cell s).start + u = t

theorem HeldAtlas.no_hit_iff {x : ℝ → I → ℝ} (hx : Continuous x)
    {H : ℝ} {S : Type*} (A : HeldAtlas x H S) (i : I) (h : ℝ) :
    (∀ t ∈ Icc (0 : ℝ) H, x t i < h) ↔
      ∀ s ℓ, ℓ ∈ Icc (0 : ℝ) ((A.cell s).segment hx).length →
        (A.cell s).branch.F i h ℓ < 0 := by
  constructor
  · intro hh s ℓ hℓ
    obtain ⟨t, ht, _, hxt⟩ := (A.cell s).segment_point hx hℓ
    apply ((A.cell s).branch.below_iff i h
      (((A.cell s).segment hx).branch.V_positive
        ((A.cell s).segment hx).length_nonneg ((A.cell s).segment hx).raw_nonneg ℓ hℓ)).mp
    simpa only [hxt] using hh _ (A.contained s t ht)
  · intro hh t ht
    obtain ⟨s, u, hu, rfl⟩ := A.cover t ht
    have hs := (A.cell s).segment_at hx hu
    have hn := ((A.cell s).branch.below_iff i h
      (((A.cell s).segment hx).branch.V_positive
        ((A.cell s).segment hx).length_nonneg ((A.cell s).segment hx).raw_nonneg
          _ hs.1)).mpr (hh s _ hs.1)
    simpa only [hs.2.2] using hn

end
end MindFormal.A881AcquiredRoutes
