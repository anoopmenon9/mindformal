import MindFormal.Equations.A881AcquiredRoutes.PhysicalCells
import MindFormal.Equations.NativeComparison
import MindFormal.Run.PhysicalCoupledFlow
set_option linter.style.header false

/-! The stated zero-innovation, frozen-bank comparison, with activity-only
native reads.  The two records are constructed from its continuous path;
neither a winner sequence nor a pulse calendar is a field.  The world is
read through the actual constructed action record's strict past. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

structure NativeComparison (N : ℕ) where
  H : ℝ
  horizon_nonneg : 0 ≤ H
  x : ℝ → Fin N → ℝ
  continuous : Continuous x
  nonnegative : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, 0 ≤ x t i
  activity : ActivityParameters
  G : Matrix (Fin N) (Fin N) ℝ
  d : ℝ
  d_positive : 0 < d
  α : ℝ
  ι : ℝ
  ω : ℝ
  outputs : Fin N → Bool
  pause : Bool → ℝ
  pause_positive : ∀ c, 0 < pause c
  world : PhysicalWorld H N

variable {N : ℕ}

def NativeComparison.guard (D : NativeComparison N) (c : Bool) (t : ℝ) (i : Fin N) : ℝ :=
  if c then min (D.x t i - D.α) (D.x t i - D.ι)
    else if D.outputs i then D.x t i - D.ω else -1

def NativeComparison.clock (D : NativeComparison N) (c : Bool) :=
  nativeScheduleOfPaths (D.guard c) D.x D.H (D.pause c) (D.pause_positive c) (by
    intro i
    have hx : Continuous (fun t => D.x t i) := (continuous_apply i).comp D.continuous
    cases c
    · change ContinuousOn (fun t => if D.outputs i then D.x t i - D.ω else -1) (Ici 0)
      split_ifs
      · exact (hx.sub continuous_const).continuousOn
      · exact continuousOn_const
    · change ContinuousOn (fun t => min (D.x t i - D.α) (D.x t i - D.ι)) (Ici 0)
      exact ((hx.sub continuous_const).min (hx.sub continuous_const)).continuousOn)

def NativeComparison.pulse (D : NativeComparison N) := nativeFocusPulse (D.clock true)
def NativeComparison.history (D : NativeComparison N) := nativeActionHistory (D.clock false)
def NativeComparison.input (D : NativeComparison N) := D.world.input D.history
def NativeComparison.drive (D : NativeComparison N) (t : ℝ) (i : Fin N) :=
  D.input t i + D.d * D.pulse t i

def NativeComparison.target (D : NativeComparison N) (t : ℝ) (i : Fin N) :=
  normalizedTarget D.activity.σ D.activity.g
    (fun j => max (rawInput (D.drive t) 0 D.G (D.x t) j) 0) i

def NativeComparison.Equation (D : NativeComparison N) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) D.H, ∀ i,
    HasDerivWithinAt (fun s => D.x s i) (D.activity.ν * (D.target t i - D.x t i)) (Ici t) t

theorem NativeComparison.eligibility (D : NativeComparison N) (t : ℝ) (i : Fin N) :
    0 ≤ D.guard true t i ↔ max D.α D.ι ≤ D.x t i := by
  simp only [NativeComparison.guard, ite_true, le_min_iff, sub_nonneg,
    max_le_iff]

theorem NativeComparison.ineligible (D : NativeComparison N) (t : ℝ) (i : Fin N) :
    D.guard true t i < 0 ↔ D.x t i < max D.α D.ι := by
  exact lt_iff_lt_of_le_iff_le (D.eligibility t i)

theorem NativeComparison.zero_awareness (D : NativeComparison N) (hα : D.α = 0) (i : Fin N) :
    firstContact (fun t => D.x t i - D.α) D.H = some 0 := by
  have hx := D.continuous
  apply firstContact_entry (by fun_prop) D.horizon_nonneg
  rw [hα, sub_zero]
  exact D.nonnegative 0 ⟨le_rfl, D.horizon_nonneg⟩ i

/-- R3 after the actual n-th refractory release.  A native event's time
is the first closed contact of its own eligible level, including tangency
and a contact exactly at release or the horizon. -/
theorem NativeComparison.event_first_root (D : NativeComparison N)
    {n : ℕ} {t : ℝ} {i : Fin N}
    (he : ((D.clock true).search n).event = some (t, i)) :
    firstContact (fun u => D.x ((D.clock true).release n + u) i - max D.α D.ι)
      (D.H - (D.clock true).release n) = some (t - (D.clock true).release n) := by
  have hx := D.continuous
  have ha := ((D.clock true).search n).attained t i he
  apply (firstContact_some (by fun_prop)).mpr
  refine ⟨⟨by linarith [ha.1], by linarith [ha.2.1]⟩, ?_, ?_⟩
  · have hh := (D.eligibility t i).mp ha.2.2
    simp only [add_sub_cancel] 
    linarith
  · intro u hu hut
    have hh := ((D.clock true).search n).earliest t i he
      ((D.clock true).release n + u) (by linarith [hu.1]) (by linarith) i
    have hn := (D.ineligible _ i).mp hh
    linarith

theorem NativeComparison.event_rule (D : NativeComparison N) (c : Bool) (n : ℕ)
    (t : ℝ) (i : Fin N) :
    ((D.clock c).search n).event = some (t, i) ↔
      (D.clock c).release n ≤ t ∧ t ≤ D.H ∧ 0 ≤ D.guard c t i ∧
      (∀ s, (D.clock c).release n ≤ s → s < t → ∀ j, D.guard c s j < 0) ∧
      (∀ j, 0 ≤ D.guard c t j → D.x t j ≤ D.x t i) ∧
      (∀ j, 0 ≤ D.guard c t j → D.x t j = D.x t i → i ≤ j) :=
  native_event_iff ((D.clock c).search n) i

theorem NativeComparison.calendar (D : NativeComparison N) :
    (∀ c n t i, ((D.clock c).search n).event = some (t, i) →
      (D.clock c).release (n + 1) = t + D.pause c) ∧
    (∀ t i, D.pulse t i =
      if ∃ n s, ((D.clock true).search n).event = some (s, i) ∧
        s ≤ t ∧ t < s + D.pause true then 1 else 0) ∧
    (∀ t, D.input t = D.world.read (max t 0) (actionPast (max t 0) D.history)) ∧
    (∀ c, Set.Finite {n | ((D.clock c).search n).event ≠ none} ∧
      Set.ncard {n | ((D.clock c).search n).event ≠ none} ≤ 1 + ⌊D.H / D.pause c⌋₊) := by
  exact ⟨fun c => (D.clock c).next_release, fun _ _ => rfl, fun _ => rfl,
    fun c => native_schedule_finite_count (D.clock c)⟩

/-- A valid native held cell cannot run through an IV/V event or a focus
expiry, even if that event happens to leave a numerical coefficient equal.
Input constancy is tested on the declared causal world's actual record. -/
structure NativeCell (D : NativeComparison N) where
  held : HeldCell D.x
  bank : held.branch.G = D.G
  sigma : held.branch.σ = D.activity.σ
  nu : held.branch.ν = D.activity.ν
  cutoff : held.branch.g = D.activity.g
  drive_held : ∀ t ∈ Ico (0 : ℝ) held.duration,
    D.drive (held.start + t) = held.branch.e
  input_held : ∀ t ∈ Ico (0 : ℝ) held.duration,
    D.input (held.start + t) = D.input held.start
  no_event_inside : ∀ c n t i, ((D.clock c).search n).event = some (t, i) →
    t ∉ Ioo held.start (held.start + held.duration)
  no_expiry_inside : ∀ n t i, ((D.clock true).search n).event = some (t, i) →
    t + D.pause true ∉ Ioo held.start (held.start + held.duration)

/-- Each valid cell is identified with R2. Its final activity is exactly
the entering activity of any consecutive cell; no reset is inserted. -/
theorem NativeCell.projective (D : NativeComparison N) (c : NativeCell D) :
    StrictMonoOn c.held.localClock (Icc (0 : ℝ) c.held.duration) ∧
      ∀ t ∈ Icc (0 : ℝ) c.held.duration,
        c.held.branch.V (c.held.localClock t) = Real.exp (D.activity.ν * t) ∧
        c.held.branch.x (c.held.localClock t) = D.x (c.held.start + t) ∧
        c.held.branch.time (c.held.localClock t) = t := by
  simpa only [c.nu] using c.held.identification D.continuous

theorem NativeCell.restart (D : NativeComparison N) (c e : NativeCell D)
    (he : e.held.start = c.held.start + c.held.duration) :
    c.held.branch.x (c.held.localClock c.held.duration) = e.held.branch.entering := by
  rw [((c.held.identification D.continuous).2 _ ⟨c.held.duration_nonneg, le_rfl⟩).2.1,
    ← he, e.held.entering]

end
end MindFormal.A881AcquiredRoutes
