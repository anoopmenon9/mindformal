import MindFormal.Chapters.Ch06.SearchPassage
import MindFormal.Run.EvaluatedGlobalRun
import MindFormal.Equations.NativeReads
import MindFormal.Run.LearningBrownianEvent
import MindFormal.Run.LearningRun
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- SW1 SW16, SB1 SB9: a full-state diagnostic at the reference's current
input and mode. The supplied local sensitivity is on the whole enclosing box;
it is a coefficient bound, not a distance between solved paths. -/
structure SearchRead (C : LearningRun Ω N n T Λ J 𝒩) where
  read : Ω → ℝ → MindState (Fin N) n T Λ → ℝ
  constant : ℝ
  nonneg : 0 ≤ constant
  sensitivity : ∀ z t, t ∈ Icc 0 (C.horizon : ℝ) → ∀ x y,
    ‖x‖ ≤ C.control.B+C.control.C → ‖y‖ ≤ C.control.B+C.control.C →
    |read z t x-read z t y| ≤ constant*‖x-y‖

/-- SW1 SW16, SB1 SB9: the diagnostic evaluated on the actual full state. -/
def SearchRead.actual {C : LearningRun Ω N n T Λ J 𝒩} (F : SearchRead C)
    (z : Ω) (t : ℝ) : ℝ := F.read z t ((C.data.toPhysicalNoiseData.globalData z).state t)

/-- SW1 SW16, SB1 SB9: the diagnostic on the verified continuing reference. -/
def SearchRead.reference {C : LearningRun Ω N n T Λ J 𝒩} (F : SearchRead C)
    (z : Ω) (t : ℝ) : ℝ := F.read z t ((C.reference z).path.IccExtend C.horizon.coe_nonneg t)

/-- SW1 SW16, SB1 SB9: the source local sensitivity and the constructed
learning corridor give diagnostic error L*E. All learning terms are retained
in the verified reference. No instantaneous input/mode match is inferred
from the integrated input/mode budget; applications identify it separately. -/
theorem search_read_distance (C : LearningRun Ω N n T Λ J 𝒩) (F : SearchRead C)
    (z : Ω) (hz : z ∈ C.good) (t : ℝ) (ht : t ∈ Icc 0 (C.horizon : ℝ)) :
    |F.actual z t-F.reference z t| ≤ F.constant*C.control.error := by
  have hb := (learning_good_spec C.control).2.2 z hz t ht
  have hr : ‖(C.reference z).path.IccExtend C.horizon.coe_nonneg t‖ ≤
      C.control.B+C.control.C := by
    change ‖Set.IccExtend C.horizon.coe_nonneg (C.reference z).path t‖ ≤ _
    rw [Set.IccExtend_of_mem C.horizon.coe_nonneg _ ht]
    exact (C.control.reference_bound z ⟨t,ht⟩).trans
      (le_add_of_nonneg_right C.control.hC)
  exact (F.sensitivity z t ht _ _ hb.2 hr).trans
    (mul_le_mul_of_nonneg_left hb.1 F.nonneg)

/-- SW1 SW16: the actual complete normalized target, including the actual
world, native focus, all signed relations, values, traces and pool contributors. -/
def searchActualTarget (C : LearningRun Ω N n T Λ J 𝒩) (i : Fin N) (z : Ω) (t : ℝ) : ℝ :=
  normalizedTarget C.data.toPhysicalNoiseData.data.activity.σ
    C.data.toPhysicalNoiseData.data.activity.g
    ((C.data.toPhysicalNoiseData.globalData z).J t) i

/-- SW1 SW16, SB1 SB9: the reference diagnostic uses its own complete
input and mode, at every hypothetical state, not just at the actual endpoints. -/
def searchReferenceInputs (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (t : ℝ)
    (state : MindState (Fin N) n T Λ) : Fin N → ℝ :=
  assembledInputs C.data.toPhysicalNoiseData.data
    ((C.reference z).input t) ((C.reference z).mode t) state

/-- SW1 SW16, SB1 SB9: pointwise world-input and native-mode matching
is a separate premise for instantaneous complete-input reads. -/
def SearchModeMatch (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (t : ℝ) : Prop :=
  (C.data.toPhysicalNoiseData.globalData z).input t = (C.reference z).input t ∧
  (C.data.toPhysicalNoiseData.globalData z).pulse t = (C.reference z).mode t

/-- SW1 SW16: the diagnostic is I's complete normalized target on ALL
states, and actual/reference inputs and modes match at t. These coefficient
identities derive its actual-read identification; an arbitrary diagnostic
fitted to the desired reference margin is not accepted. -/
theorem search_target_read_identification (C : LearningRun Ω N n T Λ J 𝒩) (i : Fin N)
    (F : SearchRead C)
    (sourceTargetRead : ∀ z t state, F.read z t state =
      normalizedTarget C.data.toPhysicalNoiseData.data.activity.σ
        C.data.toPhysicalNoiseData.data.activity.g (searchReferenceInputs C z t state) i)
    (z : Ω) (t : ℝ) (matching : SearchModeMatch C z t) :
    F.actual z t = searchActualTarget C i z t := by
  unfold SearchRead.actual searchActualTarget
  rw [sourceTargetRead]
  simp only [searchReferenceInputs,PhysicalGlobalData.J,matching.1,matching.2]
  rfl

/-- SW1 SW16: strict reference target margins beyond L*E and native
awareness/qualification/ranking margins imply actual loss-to-return of target
capacity and the executable cue win, with probability at least 1-epsilon.
instantaneousModeMatching identifies the full target diagnostic with the
actual world/focus modes at the two endpoints; this is explicitly supplied,
not inferred from integrated mode error. The reference diagnostic must be
the source complete target. This does not assert every noisy increment has
the reference drift sign or that a momentary positive target guarantees a hit. -/
theorem live_SW1 (C : LearningRun Ω N n T Λ J 𝒩) (i cue : Fin N)
    (hY : LocallyLipschitz C.data.reads.attention) (k : ℕ)
    (F : SearchRead C) {s t need : ℝ}
    (hs : s ∈ Icc 0 (C.horizon : ℝ)) (ht : t ∈ Icc 0 (C.horizon : ℝ))
    (sourceTargetRead : ∀ z r state, F.read z r state =
      normalizedTarget C.data.toPhysicalNoiseData.data.activity.σ
        C.data.toPhysicalNoiseData.data.activity.g (searchReferenceInputs C z r state) i)
    (instantaneousModeMatching : ∀ z ∈ C.good,
      SearchModeMatch C z s ∧ SearchModeMatch C z t)
    (sourceTargetMargins : ∀ z ∈ C.good,
      F.reference z s+F.constant*C.control.error < need ∧
      need+F.constant*C.control.error < F.reference z t)
    (sourceCueMargins : ∀ z ∈ C.good,
      (C.focus z).release k ∈ Icc 0 (C.horizon : ℝ) ∧
      LearningFocusMargin C hY z cue ((C.focus z).release k)) :
    1-C.control.failure ≤ C.data.μ.real {z |
      searchActualTarget C i z s < need ∧ need < searchActualTarget C i z t ∧
      ((C.focus z).search k).event = some ((C.focus z).release k,cue)} := by
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  have ds := abs_le.mp (search_read_distance C F z hz s hs)
  have dt := abs_le.mp (search_read_distance C F z hz t ht)
  have hm := sourceTargetMargins z hz
  rw [search_target_read_identification C i F sourceTargetRead z s
    (instantaneousModeMatching z hz).1] at ds
  rw [search_target_read_identification C i F sourceTargetRead z t
    (instantaneousModeMatching z hz).2] at dt
  exact ⟨by linarith [ds.2],by linarith [dt.1],
    learningRun_focus_release C hY z hz k cue (sourceCueMargins z hz).1 (sourceCueMargins z hz).2⟩

/-- SW1 SW16, SB1 SB8, SI1 SI4: a protected-access prefix with its actual
IV qualification and ranking margins, and a subsequent raised reference
activity at a deadline, yields an actual native cue return AND actual
awareness by that deadline, on the same event. Access and subsequent writing
are in the continuing reference/control; a counterfactual held cue is not used. -/
theorem live_search_protected_access (C : LearningRun Ω N n T Λ J 𝒩) (i cue : Fin N)
    (hY : LocallyLipschitz C.data.reads.attention) (k : ℕ) {t need : ℝ}
    (ht : t ∈ Icc 0 (C.horizon : ℝ))
    (protectedAccess : ∀ z ∈ C.good,
      (C.focus z).release k ∈ Icc 0 t ∧
      LearningFocusMargin C hY z cue ((C.focus z).release k))
    (protectedClimb : ∀ z ∈ C.good,
      need+C.control.error ≤ C.refCoordinate z (.inr (.inl i)) t) :
    1-C.control.failure ≤ C.data.μ.real {z |
      ((C.focus z).search k).event = some ((C.focus z).release k,cue) ∧
      ∃ r ∈ Icc 0 t, need ≤ C.coordinate z (.inr (.inl i)) r} := by
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  have ha := protectedAccess z hz
  have hd := (abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl i)) t ht)).1
  refine ⟨learningRun_focus_release C hY z hz k cue ⟨ha.1.1,ha.1.2.trans ht.2⟩ ha.2,
    t,⟨ht.1,le_rfl⟩,?_⟩
  linarith [protectedClimb z hz]

/-- SB1 SB4/SB9: the actual signed complete-pool reserve, nonsingular
even when useful input is zero. q is g plus the required activity. -/
def searchActualReserve (C : LearningRun Ω N n T Λ J 𝒩) (i : Fin N)
    (q : ℝ) (z : Ω) (t : ℝ) : ℝ :=
  let G := C.data.toPhysicalNoiseData.globalData z
  G.J t i-q*pool G.data.activity.σ (G.J t)

/-- SB1 SB9: the source reserve margin, with its full signed-input
sensitivity and matched instantaneous modes, forces the actual full target
above need with probability at least 1-epsilon. q=g+need, need>0, and
sourceReserveIdentification identifies the diagnostic with the complete
reserve, not with a desired event. It remains supplied when mode matching
and the concrete box sensitivity have not been instantiated. -/
theorem live_SB1 (C : LearningRun Ω N n T Λ J 𝒩) (i : Fin N) (F : SearchRead C)
    {need t : ℝ} (_hn : 0 < need) (ht : t ∈ Icc 0 (C.horizon : ℝ))
    (sourceReserveIdentification : ∀ z r state, F.read z r state =
      searchReferenceInputs C z r state i-
        (C.data.toPhysicalNoiseData.data.activity.g+need)*
          pool C.data.toPhysicalNoiseData.data.activity.σ (searchReferenceInputs C z r state))
    (instantaneousModeMatching : ∀ z ∈ C.good, SearchModeMatch C z t)
    (sourceReserveMargin : ∀ z ∈ C.good, F.constant*C.control.error < F.reference z t) :
    1-C.control.failure ≤ C.data.μ.real {z | need < searchActualTarget C i z t} := by
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hd := (abs_le.mp (search_read_distance C F z hz t ht)).1
  have hm := sourceReserveMargin z hz
  have hp := pool_pos C.data.toPhysicalNoiseData.data.activity.σ
    ((C.data.toPhysicalNoiseData.globalData z).J t)
    C.data.toPhysicalNoiseData.data.activity.σ_pos
    (fun _ ↦ C.data.toPhysicalNoiseData.data.transform.nonneg _)
  unfold SearchRead.actual at hd
  rw [sourceReserveIdentification] at hd
  have hinput : searchReferenceInputs C z t
      ((C.data.toPhysicalNoiseData.globalData z).state t) =
        (C.data.toPhysicalNoiseData.globalData z).J t := by
    simp only [searchReferenceInputs,PhysicalGlobalData.J,
      (instantaneousModeMatching z hz).1,(instantaneousModeMatching z hz).2]
    rfl
  rw [hinput] at hd
  change need < max (_ / _ - _) 0
  apply lt_max_of_lt_left
  apply (lt_sub_iff_add_lt).mpr
  apply (lt_div_iff₀ hp).mpr
  change -(F.constant*C.control.error) ≤
    (C.data.toPhysicalNoiseData.globalData z).J t i-
    (C.data.toPhysicalNoiseData.data.activity.g+need)*
    pool C.data.toPhysicalNoiseData.data.activity.σ
      ((C.data.toPhysicalNoiseData.globalData z).J t)-F.reference z t at hd
  nlinarith

/-- SB1 SB1 stochastic version: stochasticProductCovariance is the exact
unproved product formula for EACH constructed W_ij*x_j, with the two Ito
integrals and quadratic-covariation increments supplied as XdW, Wdx, cov.
Their construction/identification as those stochastic integrals remains open.
Given that intermediate identity, the complete raw-input increment retains
drive, residue, every row term and covariance, including all mode/world jumps.
No derivative of Brownian paths or monotonic noisy increment is asserted. -/
theorem live_SB1_stochastic_product (C : LearningRun Ω N n T Λ J 𝒩) (i : Fin N)
    (XdW Wdx cov : Ω → Fin N → ℝ) (s t : ℝ)
    (stochasticProductCovariance : ∀ z j,
      let G := C.data.toPhysicalNoiseData.globalData z
      G.W t i j*G.x t j-G.W s i j*G.x s j = XdW z j+Wdx z j+cov z j) :
    ∀ z, let G := C.data.toPhysicalNoiseData.globalData z
      rawInput (G.e t) (G.residue t) (G.W t) (G.x t) i-
        rawInput (G.e s) (G.residue s) (G.W s) (G.x s) i =
      (G.e t i-G.e s i)+(G.residue t i-G.residue s i)+
        ∑ j, (XdW z j+Wdx z j+cov z j) := by
  intro z
  have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun j _ ↦ stochasticProductCovariance z j)
  dsimp only at hh ⊢
  simp only [rawInput,Finset.sum_sub_distrib] at hh ⊢
  linarith

end
end MindFormal
