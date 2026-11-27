import MindFormal.Chapters.Ch13.ProspectComparisons
import MindFormal.Chapters.Ch13.ProspectCurves
import MindFormal.Chapters.Ch13.ProspectDimension
import MindFormal.Chapters.Ch13.ProspectDirections
import MindFormal.Chapters.Ch13.ProspectExposure
import MindFormal.Chapters.Ch13.ProspectFeedback
import MindFormal.Chapters.Ch13.ProspectFields
import MindFormal.Chapters.Ch13.ProspectGeometry
import MindFormal.Chapters.Ch13.ProspectMenus
import MindFormal.Chapters.Ch13.ProspectReadTests
import MindFormal.Chapters.Ch13.ProspectRouting
import MindFormal.Chapters.Ch13.ProspectTransfer
import MindTag
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option linter.unusedVariables false


/-! ORDER L46: new readings. All tags await an independent read. -/
namespace MindFormal
noncomputable section
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8
attribute [local instance] Classical.decEq

/-- 15.7; ORDER L46. The simultaneous content/value drift is an outer product with one common
teaching vector; every cross-content minor vanishes. P: N, n, T, Λ, J, _inst, I, u, q, s, a. No
additional E conditions. Named E binders: none. No U step is supplied. -/
@[clause "15.7" 7]
theorem result_15_7_shared_drift_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3}
      [_inst : Fintype Λ] (I : MindFormal.EquationInstance N n T Λ J) (u q : Fin N → ℝ)
      (s : MindFormal.MindState (Fin N) n T Λ) (a : T),
      (∃ (teaching : Fin n → ℝ),
          ∀ (i : Fin N) (b : Fin n),
            MindFormal.assembledDrift I.drift u q s (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) =
              I.presence (MindFormal.mindTrace s i) * teaching b) ∧
        ∀ (i j : Fin N) (b : Fin n),
          I.presence (MindFormal.mindTrace s j) *
                MindFormal.assembledDrift I.drift u q s (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) -
              I.presence (MindFormal.mindTrace s i) *
                MindFormal.assembledDrift I.drift u q s (Sum.inr (Sum.inr (Sum.inl (j, b, a)))) =
            0 :=
  @MindFormal.Prospect.shared_value_directions

/-- 15.7; ORDER L46. For every positive dimension, including scalar value, a data-built admitted
identity response is odd. Admission and noise fields are proved, not supplied. P: n. No
additional E conditions; the existential admission is derived. Named E binders: none. No U step
is supplied. -/
@[clause "15.7" 8]
theorem result_15_7_dimension_L46 :
    ∀ (n : ℕ),
      ∃ (I : MindFormal.EquationInstance 1 (n + 1) Unit Unit (MindFormal.CoordinateIndex (Fin 1) (n + 1) Unit Unit)),
        MindFormal.InstanceAdmission I ∧
          (∀ (z : Fin (n + 1) → ℝ), I.response z = z) ∧
            ∀ (presence : ℝ) (z : Fin (n + 1) → ℝ) (b : Fin (n + 1)),
              presence * I.η b * I.response (-z) b = -(presence * I.η b * I.response z b) :=
  @MindFormal.Prospect.dimension_family

/-- 16.17; ORDER L46. PT1.1 rearranges the actual full vector residual and III drift using all
presence velocities, horizons and kinds. P: N, n, T, Λ, J, _inst, I, u, q, s, i, a, b. No
additional E conditions. Named E binders: none. No U step is supplied. -/
@[clause "16.17" 2]
theorem result_16_17_vector_reference_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [_inst : Fintype Λ]
      (I : MindFormal.EquationInstance N n T Λ J) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (i : Fin N)
      (a : T) (b : Fin n),
      MindFormal.assembledResidual I.drift u s a b =
          I.drift.reward u b - MindFormal.Prospect.predictionReference I.drift s a b ∧
        MindFormal.assembledDrift I.drift u q s (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) =
          I.presence (MindFormal.mindTrace s i) * I.η b *
            I.response (fun (b' : Fin n) => I.drift.reward u b' - MindFormal.Prospect.predictionReference I.drift s a b') b :=
  @MindFormal.Prospect.vector_reference

/-- 16.17; ORDER L46. PT1.2 is the full projected scalar-error drift under the independently matched
delivery, reference and linear-response accounting. P: N, n, T, Λ, J, _inst, _inst_1, I, u, q, s,
γ, offset, slope, ζ, outcome, reference, i. E: h_delivery, h_reference, h_response. Named E
binders: h_delivery, h_reference, h_response. No U step is supplied. -/
@[clause "16.17" 3]
theorem result_16_17_scalar_reference_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [_inst : Fintype Λ]
      [_inst_1 : Fintype T] (I : MindFormal.EquationInstance N n T Λ J) (u q : Fin N → ℝ)
      (s : MindFormal.MindState (Fin N) n T Λ) (γ : T → Fin n → ℝ) (offset slope ζ : Fin n → ℝ) (outcome reference : ℝ)
      (h_delivery : ∀ (b : Fin n), I.drift.reward u b = offset b + slope b * outcome)
      (h_reference :
        ∀ (a : T) (b : Fin n), MindFormal.Prospect.predictionReference I.drift s a b = offset b + slope b * reference)
      (h_response : ∀ (z : Fin n → ℝ) (b : Fin n), I.response z b = ζ b * z b) (i : Fin N),
      ∑ a : T, ∑ b : Fin n, γ a b * MindFormal.assembledDrift I.drift u q s (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) =
        (I.presence (MindFormal.mindTrace s i) * ∑ a : T, ∑ b : Fin n, γ a b * I.η b * ζ b * slope b) *
          (outcome - reference) :=
  @MindFormal.Prospect.scalar_reduction

/-- 16.17; ORDER L46. PT1.5 computes each signed full forecast and the positive first and negative
second magnitude derivatives on the named bounded comparison interval. P: N, n, T, Λ, J, _inst,
_inst_1, I, projection, u, q, s, code, P, H, baseline, D, d, γ, side. E: hP, hD, hA, hactive,
h_fields, h_presence, h_reads, h_other; every other contributor remains in the common baseline.
Named E binders: hP, hD, hA, hactive, h_fields, h_presence, h_reads, h_other. No U step is
supplied. -/
@[clause "16.17" 5]
theorem result_16_17_two_sided_curve_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] (I : MindFormal.EquationInstance N n T Λ J) (projection : T → Fin n → ℝ)
      (u q : Bool → ℝ → Fin N → ℝ) (s : Bool → ℝ → MindFormal.MindState (Fin N) n T Λ) (code : Bool → Fin N)
      (P H baseline : ℝ) (D d γ : Bool → ℝ) (hP : 0 < P) (hD : ∀ (side : Bool), 0 < D side)
      (hA : ∀ (side : Bool), 0 < γ side * (d side - I.activity.g * D side))
      (hactive : ∀ (side : Bool), ∀ h ∈ Set.Icc 0 H, 0 ≤ (d side - I.activity.g * D side) * h)
      (h_fields :
        ∀ (side : Bool),
          ∀ h ∈ Set.Icc 0 H,
            MindFormal.assembledInputs I.drift (u side h) (q side h) (s side h) (code side) =
                I.activity.g * P + d side * h ∧
              MindFormal.pool I.activity.σ (MindFormal.assembledInputs I.drift (u side h) (q side h) (s side h)) =
                P + D side * h)
      (h_presence :
        ∀ (side : Bool),
          ∀ h ∈ Set.Icc 0 H,
            I.presence (MindFormal.mindTrace (s side h) (code side)) =
              MindFormal.normalizedTarget I.activity.σ I.activity.g
                (MindFormal.assembledInputs I.drift (u side h) (q side h) (s side h)) (code side))
      (h_reads :
        ∀ (side : Bool),
          ∀ h ∈ Set.Icc 0 H,
            ∑ a : T, ∑ b : Fin n, projection a b * MindFormal.mindValue (s side h) (code side) b a =
              (if side = Bool.true then 1 else -1) * γ side)
      (h_other :
        ∀ (side : Bool),
          ∀ h ∈ Set.Icc 0 H,
            ∑ j ∈ Finset.univ.erase (code side),
                I.presence (MindFormal.mindTrace (s side h) j) *
                  ∑ a : T, ∑ b : Fin n, projection a b * MindFormal.mindValue (s side h) j b a =
              baseline)
      (side : Bool),
      ∀ h ∈ Set.Icc 0 H,
        MindFormal.Prospect.projectedForecast I projection (s side h) - baseline =
            (if side = Bool.true then 1 else -1) *
              MindFormal.Prospect.branch (γ side * (d side - I.activity.g * D side)) P (D side) h ∧
          HasDerivAt (MindFormal.Prospect.branch (γ side * (d side - I.activity.g * D side)) P (D side))
              (MindFormal.Prospect.branchSlope (γ side * (d side - I.activity.g * D side)) P (D side) h) h ∧
            HasDerivAt (MindFormal.Prospect.branchSlope (γ side * (d side - I.activity.g * D side)) P (D side))
                (MindFormal.Prospect.branchCurvature (γ side * (d side - I.activity.g * D side)) P (D side) h) h ∧
              0 < MindFormal.Prospect.branchSlope (γ side * (d side - I.activity.g * D side)) P (D side) h ∧
                MindFormal.Prospect.branchCurvature (γ side * (d side - I.activity.g * D side)) P (D side) h < 0 :=
  @MindFormal.Prospect.two_sided_curve

/-- 16.17; ORDER L46. PT1.6 gives separate exact magnitude and local-slope ratios and dominance
tests, including the slope test at the reference, from the complete actual fields. P: N, n, T, Λ,
J, _inst, _inst_1, I, projection, u, q, s, code, P, H, baseline, D, d, γ. E: hP, hD, hA, hactive,
h_fields, h_presence, h_reads, h_other. Named E binders: hP, hD, hA, hactive, h_fields,
h_presence, h_reads, h_other. No U step is supplied. -/
@[clause "16.17" 6 7]
theorem result_16_17_loss_tests_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] (I : MindFormal.EquationInstance N n T Λ J) (projection : T → Fin n → ℝ)
      (u q : Bool → ℝ → Fin N → ℝ) (s : Bool → ℝ → MindFormal.MindState (Fin N) n T Λ) (code : Bool → Fin N)
      (P H baseline : ℝ) (D d γ : Bool → ℝ) (hP : 0 < P) (hD : ∀ (side : Bool), 0 < D side)
      (hA : ∀ (side : Bool), 0 < γ side * (d side - I.activity.g * D side))
      (hactive : ∀ (side : Bool), ∀ h ∈ Set.Icc 0 H, 0 ≤ (d side - I.activity.g * D side) * h)
      (h_fields :
        ∀ (side : Bool),
          ∀ h ∈ Set.Icc 0 H,
            MindFormal.assembledInputs I.drift (u side h) (q side h) (s side h) (code side) =
                I.activity.g * P + d side * h ∧
              MindFormal.pool I.activity.σ (MindFormal.assembledInputs I.drift (u side h) (q side h) (s side h)) =
                P + D side * h)
      (h_presence :
        ∀ (side : Bool),
          ∀ h ∈ Set.Icc 0 H,
            I.presence (MindFormal.mindTrace (s side h) (code side)) =
              MindFormal.normalizedTarget I.activity.σ I.activity.g
                (MindFormal.assembledInputs I.drift (u side h) (q side h) (s side h)) (code side))
      (h_reads :
        ∀ (side : Bool),
          ∀ h ∈ Set.Icc 0 H,
            ∑ a : T, ∑ b : Fin n, projection a b * MindFormal.mindValue (s side h) (code side) b a =
              (if side = Bool.true then 1 else -1) * γ side)
      (h_other :
        ∀ (side : Bool),
          ∀ h ∈ Set.Icc 0 H,
            ∑ j ∈ Finset.univ.erase (code side),
                I.presence (MindFormal.mindTrace (s side h) j) *
                  ∑ a : T, ∑ b : Fin n, projection a b * MindFormal.mindValue (s side h) j b a =
              baseline),
      ∀ h ∈ Set.Ioc 0 H,
        have Ap := γ Bool.true * (d Bool.true - I.activity.g * D Bool.true);
        have Am := γ Bool.false * (d Bool.false - I.activity.g * D Bool.false);
        have gain := MindFormal.Prospect.projectedForecast I projection (s Bool.true h) - baseline;
        have loss := -(MindFormal.Prospect.projectedForecast I projection (s Bool.false h) - baseline);
        loss / gain = Am / Ap * ((P + D Bool.true * h) / (P + D Bool.false * h)) ∧
          (gain < loss ↔ 1 < Am / Ap * ((P + D Bool.true * h) / (P + D Bool.false * h))) ∧
            MindFormal.Prospect.branchSlope Am P (D Bool.false) h / MindFormal.Prospect.branchSlope Ap P (D Bool.true) h =
                Am / Ap * ((P + D Bool.true * h) / (P + D Bool.false * h)) ^ 2 ∧
              (MindFormal.Prospect.branchSlope Ap P (D Bool.true) h <
                    MindFormal.Prospect.branchSlope Am P (D Bool.false) h ↔
                  1 < Am / Ap * ((P + D Bool.true * h) / (P + D Bool.false * h)) ^ 2) ∧
                (MindFormal.Prospect.branchSlope Ap P (D Bool.true) 0 <
                    MindFormal.Prospect.branchSlope Am P (D Bool.false) 0 ↔
                  Ap < Am) :=
  @MindFormal.Prospect.complete_loss_tests

/-- 16.17; ORDER L46. PT1.9 computes the actual settled episodic exposure weight throughout [0,1],
proves strict increase, endpoints, symmetry and both half-interval distortions. P: N, n, T, Λ, K,
_inst, I, u, q, s, code, A, d, J. E: hA, hJ, hJd, hfloor, hstrong, h_load, h_presence. These are
the named complete-load and settled-presence comparison holds, not the moving actual learner.
Named E binders: hA, hJ, hJd, hfloor, hstrong, h_load, h_presence. No U step is supplied. -/
@[clause "16.17" 9 10]
theorem result_16_17_settled_weights_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {K : Type u_3} [_inst : Fintype Λ]
      (I : MindFormal.EquationInstance N n T Λ K) (u q : Bool → ℝ → Fin N → ℝ)
      (s : Bool → ℝ → MindFormal.MindState (Fin N) n T Λ) (code : Fin N) (A d J : ℝ) (hA : 0 < A) (hJ : 0 < J) (hJd : J < d)
      (hfloor : I.activity.g * (d + 1) < J) (hstrong : I.activity.g / 4 < d * (J - I.activity.g * (d + 1)))
      (h_load :
        ∀ (side : Bool),
          ∀ p ∈ Set.Icc 0 1,
            MindFormal.assembledInputs I.drift (u side p) (q side p) (s side p) code = A * J ∧
              MindFormal.pool I.activity.σ (MindFormal.assembledInputs I.drift (u side p) (q side p) (s side p)) =
                A * (d + if side = Bool.true then p else 1 - p))
      (h_presence :
        ∀ (side : Bool),
          ∀ p ∈ Set.Icc 0 1,
            I.presence (MindFormal.mindTrace (s side p) code) =
              MindFormal.normalizedTarget I.activity.σ I.activity.g
                (MindFormal.assembledInputs I.drift (u side p) (q side p) (s side p)) code),
      (∀ p ∈ Set.Icc 0 1, MindFormal.Prospect.settledExposure I s code p = MindFormal.Prospect.weight d J I.activity.g p) ∧
        StrictMonoOn (MindFormal.Prospect.settledExposure I s code) (Set.Icc 0 1) ∧
          MindFormal.Prospect.settledExposure I s code 0 = 0 ∧
            MindFormal.Prospect.settledExposure I s code 1 = 1 ∧
              (∀ p ∈ Set.Icc 0 1,
                  MindFormal.Prospect.settledExposure I s code (1 - p) =
                    1 - MindFormal.Prospect.settledExposure I s code p) ∧
                (∀ p ∈ Set.Ioo 0 (1 / 2), p < MindFormal.Prospect.settledExposure I s code p) ∧
                  ∀ p ∈ Set.Ioo (1 / 2) 1, MindFormal.Prospect.settledExposure I s code p < p :=
  @MindFormal.Prospect.settled_weights

/-- 16.17; ORDER L46. PT1.10--12 gives the full forecast cardinal identity and actual local-read
calibration for an arbitrary finite catalogue embedded in the full content bank. It constructs
native comparison searches, proves their winner iff the exact score/deadline/priority test,
proves deferral iff every endpoint is below requirement, and retains arbitrary releases with
their full current maximum/priority test. P: N, n, M, K, O, T, Λ, J, _inst, _inst_1, I, port,
outcomes, options, projection, codes, weights, V, standalone, mass, baseline, offset, χ, target,
u, q, deadline. E: h_standalone, h_routing, h_local, h_target, hT, hχ, hH, hneed. The routing and
local-read conditions are the source's independent encoding conditions; the race event is
derived. The held reference is transferred to the moving learner by clause 19. P port is the
ordered embedding of tested option contents, preserving the original priority. All other contents
remain in the forecast/pool; they are not forced to be tested options. Named E binders:
h_standalone, h_routing, h_local, h_target, hT, hχ, hH, hneed. No U step is supplied. -/
@[clause "16.17" 12]
theorem result_16_17_finite_comparison_L46 :
    ∀ {N n M K O : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3}
      [_inst : Fintype T] [_inst_1 : Fintype Λ] (I : MindFormal.EquationInstance N n T Λ J) (port : Fin O ↪o Fin N)
      (outcomes : Fin M → Fin O → MindFormal.MindState (Fin N) n T Λ) (options : Fin M → MindFormal.MindState (Fin N) n T Λ)
      (projection : T → Fin n → ℝ) (codes : Finset (Fin N)) (weights : Fin M → Fin O → Fin K → ℝ) (V : Fin K → ℝ)
      (standalone : Fin K → Fin N → ℝ) (mass baseline offset χ target : ℝ) (u q : Fin M → Fin N → ℝ) (deadline : Fin M → ℝ)
      (h_standalone :
        ∀ (m : Fin M) (i : Fin O) (j : Fin K),
          ∑ c ∈ codes, standalone j c * ∑ a : T, ∑ b : Fin n, projection a b * MindFormal.mindValue (outcomes m i) c b a =
            V j)
      (h_routing :
        ∀ (m : Fin M) (i : Fin O),
          MindFormal.Prospect.routingResidual (fun (c : Fin N) => I.presence (MindFormal.mindTrace (outcomes m i) c))
              (fun (c : Fin N) => ∑ a : T, ∑ b : Fin n, projection a b * MindFormal.mindValue (outcomes m i) c b a) codes
              (weights m i) standalone mass baseline =
            0)
      (h_local :
        ∀ (m : Fin M) (i : Fin O) (x : ℝ),
          0 ≤ x →
            MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (options m) (port i)) =
              x + offset + χ * ∑ j : Fin K, weights m i j * V j)
      (h_target :
        ∀ (m : Fin M) (i : Fin O),
          MindFormal.normalizedTarget I.activity.σ I.activity.g (MindFormal.assembledInputs I.drift (u m) (q m) (options m))
              (port i) =
            target)
      (hT : 0 < target) (hχ : 0 < χ) (hH : ∀ (m : Fin M), 0 ≤ deadline m)
      (hneed : ∀ (m : Fin M) (i : Fin O), 0 < I.reads.actionBar - (offset + χ * ∑ j : Fin K, weights m i j * V j)),
      have score := fun (m : Fin M) (i : Fin O) => ∑ j : Fin K, weights m i j * V j;
      have need := fun (m : Fin M) (i : Fin O) => I.reads.actionBar - (offset + χ * score m i);
      have read := fun (m : Fin M) (t : ℝ) (i : Fin O) =>
        MindFormal.referenceActivity I.activity.ν target 0 t + offset + χ * score m i;
      (∀ (m : Fin M) (i : Fin O),
          MindFormal.Prospect.projectedForecast I projection (outcomes m i) = baseline + mass * score m i) ∧
        (∀ (m : Fin M) (i : Fin O) (t : ℝ),
            0 ≤ t →
              MindFormal.physicalReadReal I.reads.output
                  (MindFormal.referenceActivity I.activity.ν
                    (MindFormal.normalizedTarget I.activity.σ I.activity.g
                      (MindFormal.assembledInputs I.drift (u m) (q m) (options m)) (port i))
                    0 t)
                  (MindFormal.mindValue (options m) (port i)) =
                read m t i) ∧
          (∀ (m : Fin M) (i : Fin O),
              (∃ t ≤ deadline m,
                  MindFormal.FirstAt (fun (x : Fin O) => MindFormal.referenceActivity I.activity.ν target 0) (need m) t i) ↔
                need m i ≤ MindFormal.referenceActivity I.activity.ν target 0 (deadline m) ∧
                  ∀ (j : Fin O), score m j ≤ score m i ∧ (score m j = score m i → i ≤ j)) ∧
            (∀ (m : Fin M),
                (∀ t ∈ Set.Icc 0 (deadline m),
                    ∀ (i : Fin O), MindFormal.referenceActivity I.activity.ν target 0 t < need m i) ↔
                  ∀ (i : Fin O), MindFormal.referenceActivity I.activity.ν target 0 (deadline m) < need m i) ∧
              (∀ (m : Fin M)
                  (S :
                    MindFormal.NativeSearch (fun (t : ℝ) (i : Fin O) => read m t i - I.reads.actionBar) (read m) 0
                      (deadline m))
                  (i : Fin O),
                  (∃ (t : ℝ), S.event = Option.some (t, i)) ↔
                    need m i ≤ MindFormal.referenceActivity I.activity.ν target 0 (deadline m) ∧
                      ∀ (j : Fin O), score m j ≤ score m i ∧ (score m j = score m i → i ≤ j)) ∧
                (∀ (m : Fin M)
                    (S :
                      MindFormal.NativeSearch (fun (t : ℝ) (i : Fin O) => read m t i - I.reads.actionBar) (read m) 0
                        (deadline m)),
                    S.event = Option.none ↔
                      ∀ (i : Fin O), MindFormal.referenceActivity I.activity.ν target 0 (deadline m) < need m i) ∧
                  (∀ (m : Fin M) (r : ℝ),
                      Nonempty
                        (MindFormal.NativeSearch (fun (t : ℝ) (i : Fin O) => read m t i - I.reads.actionBar) (read m) r
                          (deadline m))) ∧
                    ∀ (m : Fin M) (r : ℝ)
                      (S :
                        MindFormal.NativeSearch (fun (t : ℝ) (i : Fin O) => read m t i - I.reads.actionBar) (read m) r
                          (deadline m))
                      (t : ℝ) (i : Fin O),
                      S.event = Option.some (t, i) ↔
                        r ≤ t ∧
                          t ≤ deadline m ∧
                            I.reads.actionBar ≤ read m t i ∧
                              (∀ (s : ℝ), r ≤ s → s < t → ∀ (j : Fin O), read m s j < I.reads.actionBar) ∧
                                (∀ (j : Fin O), I.reads.actionBar ≤ read m t j → read m t j ≤ read m t i) ∧
                                  ∀ (j : Fin O), I.reads.actionBar ≤ read m t j → read m t j = read m t i → i ≤ j :=
  @MindFormal.Prospect.complete_prospect_comparison

/-- 16.17; ORDER L46. Both signed finite outcome families have ordered cumulative differences,
nonnegative weights, exact total masses, and the full-forecast iff for the additional cumulative
routing residual. P: N, n, L, G, T, Λ, J, _inst, I, s, projection, codes, pLoss, pGain, wLoss,
wGain, V, standalone, mass, baseline. E: hpLoss, hpGain, hLoss, hGain, hwLoss, hwGain, hwLoss0,
hwGain0, h_standalone. Ordering is the externally declared best-inward gain and worst-inward loss
enumeration; acquisition of that route is not inferred. Named E binders: hpLoss, hpGain, hLoss,
hGain, hwLoss, hwGain, hwLoss0, hwGain0, h_standalone. No U step is supplied. -/
@[clause "16.17" 13]
theorem result_16_17_cumulative_routing_L46 :
    ∀ {N n L G : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3}
      [_inst : Fintype T] (I : MindFormal.EquationInstance N n T Λ J) (s : MindFormal.MindState (Fin N) n T Λ)
      (projection : T → Fin n → ℝ) (codes : Finset (Fin N)) (pLoss pGain : ℕ → ℝ) (wLoss wGain : ℝ → ℝ)
      (hpLoss : ∀ (j : ℕ), 0 ≤ pLoss j) (hpGain : ∀ (j : ℕ), 0 ≤ pGain j)
      (hLoss : MindFormal.Prospect.cumulativeMass pLoss L ≤ 1) (hGain : MindFormal.Prospect.cumulativeMass pGain G ≤ 1)
      (hwLoss : MonotoneOn wLoss (Set.Icc 0 1)) (hwGain : MonotoneOn wGain (Set.Icc 0 1)) (hwLoss0 : wLoss 0 = 0)
      (hwGain0 : wGain 0 = 0) (V : Fin L ⊕ Fin G → ℝ) (standalone : Fin L ⊕ Fin G → Fin N → ℝ) (mass baseline : ℝ)
      (h_standalone :
        ∀ (j : Fin L ⊕ Fin G),
          ∑ c ∈ codes, standalone j c * ∑ a : T, ∑ b : Fin n, projection a b * MindFormal.mindValue s c b a = V j),
      have weights := Sum.elim (MindFormal.Prospect.rankWeight wLoss pLoss) (MindFormal.Prospect.rankWeight wGain pGain);
      (∀ (j : Fin L ⊕ Fin G), 0 ≤ weights j) ∧
        ∑ j : Fin L, weights (Sum.inl j) = wLoss (MindFormal.Prospect.cumulativeMass pLoss L) ∧
          ∑ j : Fin G, weights (Sum.inr j) = wGain (MindFormal.Prospect.cumulativeMass pGain G) ∧
            (MindFormal.Prospect.projectedForecast I projection s = baseline + mass * ∑ j : Fin L ⊕ Fin G, weights j * V j ↔
              MindFormal.Prospect.routingResidual (fun (c : Fin N) => I.presence (MindFormal.mindTrace s c))
                  (fun (c : Fin N) => ∑ a : T, ∑ b : Fin n, projection a b * MindFormal.mindValue s c b a) codes weights
                  standalone mass baseline =
                0) :=
  @MindFormal.Prospect.cumulative_routing

/-- 16.17; ORDER L46. Across every tested stake and description, a certainty contribution can be
absorbed into a common-offset pure payoff/weight representation iff its remaining premium factors
with that same payoff and common probability code. P: K, P, key, V, bonus, w. No additional E
conditions. key is the external probability-code identity across tested stakes/descriptions; V, w
and bonus are separately measured payoff/weight/premium data. Both the new weight and its
correction are functions of that same key. Named E binders: none. No U step is supplied. -/
@[clause "16.17" 14]
theorem result_16_17_certainty_factorization_L46 :
    ∀ {K : Type u_1} {P : Type u_2} (key : K → P) (V bonus : K → ℝ) (w : P → ℝ),
      (∃ (offset : ℝ) (w' : P → ℝ), ∀ (k : K), w (key k) * V k + bonus k = offset + w' (key k) * V k) ↔
        ∃ (offset : ℝ) (correction : P → ℝ), ∀ (k : K), bonus k = offset + correction (key k) * V k :=
  @MindFormal.Prospect.certainty_split

/-- 16.17; ORDER L46. The actual calibrated saved/lost option-read inequalities are exactly the two
paragraph-7 tests; reachable held arrival orders agree, and a common positive loss multiplier
cancels. P: N, n, T, Λ, J, _inst, I, port, bank, u, q, G, L, wg, wl, N_1, offset, χ, target. E:
hχ, h_local, h_target, hneed. Finite reach is explicitly tested in the conclusion; noisy choice
requires clause 19's margins. P port selects the two ordered option contents in an arbitrary full
finite mind; other contents stay in all complete fields. Named E binders: hχ, h_local, h_target,
hneed. No U step is supplied. -/
@[clause "16.17" 15]
theorem result_16_17_framing_tests_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [_inst : Fintype Λ]
      (I : MindFormal.EquationInstance N n T Λ J) (port : Fin 2 ↪o Fin N) (bank : Bool → MindFormal.MindState (Fin N) n T Λ)
      (u q : Bool → Fin N → ℝ) (G L : ℝ → ℝ) (wg wl N_1 offset χ target : ℝ) (hχ : 0 < χ)
      (h_local :
        ∀ (side : Bool) (i : Fin 2) (x : ℝ),
          0 ≤ x →
            MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank side) (port i)) =
              x + offset + χ * MindFormal.Prospect.framingScore G L wg wl N_1 side i)
      (h_target :
        ∀ (side : Bool) (i : Fin 2),
          MindFormal.normalizedTarget I.activity.σ I.activity.g
              (MindFormal.assembledInputs I.drift (u side) (q side) (bank side)) (port i) =
            target)
      (hneed :
        ∀ (side : Bool) (i : Fin 2),
          0 < I.reads.actionBar - (offset + χ * MindFormal.Prospect.framingScore G L wg wl N_1 side i)),
      (∀ (x : ℝ),
          0 ≤ x →
            (MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.false) (port 1)) <
                  MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.false) (port 0)) ↔
                wg * G N_1 < G (N_1 / 3)) ∧
              (MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.true) (port 0)) <
                  MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.true) (port 1)) ↔
                wl * L N_1 < L (2 * N_1 / 3))) ∧
        (∀ (side : Bool) (i j : Fin 2),
            I.reads.actionBar - (offset + χ * MindFormal.Prospect.framingScore G L wg wl N_1 side i) < target →
              I.reads.actionBar - (offset + χ * MindFormal.Prospect.framingScore G L wg wl N_1 side j) < target →
                (MindFormal.passageTime I.activity.ν
                      (MindFormal.normalizedTarget I.activity.σ I.activity.g
                        (MindFormal.assembledInputs I.drift (u side) (q side) (bank side)) (port j))
                      0 (I.reads.actionBar - (offset + χ * MindFormal.Prospect.framingScore G L wg wl N_1 side j)) <
                    MindFormal.passageTime I.activity.ν
                      (MindFormal.normalizedTarget I.activity.σ I.activity.g
                        (MindFormal.assembledInputs I.drift (u side) (q side) (bank side)) (port i))
                      0 (I.reads.actionBar - (offset + χ * MindFormal.Prospect.framingScore G L wg wl N_1 side i)) ↔
                  MindFormal.Prospect.framingScore G L wg wl N_1 side i <
                    MindFormal.Prospect.framingScore G L wg wl N_1 side j)) ∧
          ∀ (c : ℝ), 0 < c → (wl * (c * L N_1) < c * L (2 * N_1 / 3) ↔ wl * L N_1 < L (2 * N_1 / 3)) :=
  @MindFormal.Prospect.framing_read_tests

/-- 16.17; ORDER L46. All four gain/loss option-read directions are equivalent to their separate
ratio inequalities, with the corresponding reachable held arrival tests. P: N, n, T, Λ, J, _inst,
I, port, bank, u, q, G, L, p, h, wg, wl, offset, χ, target. E: hχ, hG, hL, h_local, h_target,
hneed. No mere loss multiplier is substituted for the four distinct tests. P port selects the two
ordered option contents in an arbitrary full finite mind; other contents stay in all complete
fields. Named E binders: hχ, hG, hL, h_local, h_target, hneed. No U step is supplied. -/
@[clause "16.17" 16]
theorem result_16_17_fourfold_tests_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [_inst : Fintype Λ]
      (I : MindFormal.EquationInstance N n T Λ J) (port : Fin 2 ↪o Fin N) (bank : Bool → MindFormal.MindState (Fin N) n T Λ)
      (u q : Bool → Fin N → ℝ) (G L : ℝ → ℝ) (p h wg wl offset χ target : ℝ) (hχ : 0 < χ) (hG : 0 < G h) (hL : 0 < L h)
      (h_local :
        ∀ (side : Bool) (i : Fin 2) (x : ℝ),
          0 ≤ x →
            MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank side) (port i)) =
              x + offset + χ * MindFormal.Prospect.fourfoldScore G L p h wg wl side i)
      (h_target :
        ∀ (side : Bool) (i : Fin 2),
          MindFormal.normalizedTarget I.activity.σ I.activity.g
              (MindFormal.assembledInputs I.drift (u side) (q side) (bank side)) (port i) =
            target)
      (hneed :
        ∀ (side : Bool) (i : Fin 2),
          0 < I.reads.actionBar - (offset + χ * MindFormal.Prospect.fourfoldScore G L p h wg wl side i)),
      (∀ (x : ℝ),
          0 ≤ x →
            (MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.false) (port 0)) <
                  MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.false) (port 1)) ↔
                G (p * h) / G h < wg) ∧
              (MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.false) (port 1)) <
                    MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.false) (port 0)) ↔
                  wg < G (p * h) / G h) ∧
                (MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.true) (port 1)) <
                      MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.true) (port 0)) ↔
                    L (p * h) / L h < wl) ∧
                  (MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.true) (port 0)) <
                      MindFormal.physicalReadReal I.reads.output x (MindFormal.mindValue (bank Bool.true) (port 1)) ↔
                    wl < L (p * h) / L h)) ∧
        ∀ (side : Bool) (i j : Fin 2),
          I.reads.actionBar - (offset + χ * MindFormal.Prospect.fourfoldScore G L p h wg wl side i) < target →
            I.reads.actionBar - (offset + χ * MindFormal.Prospect.fourfoldScore G L p h wg wl side j) < target →
              (MindFormal.passageTime I.activity.ν
                    (MindFormal.normalizedTarget I.activity.σ I.activity.g
                      (MindFormal.assembledInputs I.drift (u side) (q side) (bank side)) (port j))
                    0 (I.reads.actionBar - (offset + χ * MindFormal.Prospect.fourfoldScore G L p h wg wl side j)) <
                  MindFormal.passageTime I.activity.ν
                    (MindFormal.normalizedTarget I.activity.σ I.activity.g
                      (MindFormal.assembledInputs I.drift (u side) (q side) (bank side)) (port i))
                    0 (I.reads.actionBar - (offset + χ * MindFormal.Prospect.fourfoldScore G L p h wg wl side i)) ↔
                MindFormal.Prospect.fourfoldScore G L p h wg wl side i <
                  MindFormal.Prospect.fourfoldScore G L p h wg wl side j) :=
  @MindFormal.Prospect.fourfold_read_tests

/-- 16.17; ORDER L46. The complete compatible zero-drift iff retains every writer and trace,
positive-row formula, undivided inactive row, active-row nonnegativity and the separately tested
unique-zero response condition. P: N, n, T, Λ, J, _inst, _inst_1, _inst_2, I, u, q, s. E: A, hx,
hr, hu, hq. The unique-zero condition is quantified only for its corresponding conditional
conclusion; no stationary law or attraction is asserted. Named E binders: A, hx, hr, hu, hq. No U
step is supplied. -/
@[clause "16.17" 17]
theorem result_16_17_pointwise_balance_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] [_inst_2 : Fintype J] (I : MindFormal.EquationInstance N n T Λ J)
      (A : MindFormal.InstanceAdmission I) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ)
      (hx : ∀ (i : Fin N), 0 ≤ MindFormal.mindActivity s i) (hr : ∀ (i : Fin N), 0 ≤ MindFormal.mindTrace s i)
      (hu : ∀ (i : Fin N), 0 ≤ u i) (hq : ∀ (i : Fin N), q i ∈ ({0, 1} : Set ℝ)),
      (MindFormal.assembledDrift I.drift u q s = 0 ↔
          (∀ (i : Fin N),
              MindFormal.mindActivity s i =
                MindFormal.normalizedTarget I.activity.σ I.activity.g (MindFormal.assembledInputs I.drift u q s) i) ∧
            (∀ (i : Fin N) (l : Λ), MindFormal.mindTrace s i l = MindFormal.mindActivity s i) ∧
              (∀ (i j : Fin N), MindFormal.structuralBracket I.drift u q s i j = 0) ∧
                ∀ (i : Fin N) (b : Fin n) (a : T),
                  I.presence (MindFormal.mindTrace s i) *
                      I.response
                        (fun (b' : Fin n) =>
                          I.drift.reward u b' -
                            ∑ j : Fin N, I.presence (MindFormal.mindTrace s j) / I.τ a * MindFormal.mindValue s j b' a)
                        b =
                    0) ∧
        (∀ (i : Fin N),
            0 < MindFormal.mindActivity s i →
              ((∀ (j : Fin N), MindFormal.structuralBracket I.drift u q s i j = 0) ↔
                ∀ (j : Fin N),
                  MindFormal.mindRelation s i j =
                    ((1 - I.β) * I.drive (u i) (q i) (MindFormal.mindValue s i) + I.β * MindFormal.mindActivity s i) /
                        (I.β * MindFormal.mindActivity s i + (1 - I.β) * MindFormal.presenceLoad I.drift s) *
                      I.presence (MindFormal.mindTrace s j))) ∧
          (∀ (i : Fin N),
              MindFormal.mindActivity s i = 0 →
                ((∀ (j : Fin N), MindFormal.structuralBracket I.drift u q s i j = 0) ↔
                  (∀ (j : Fin N), I.presence (MindFormal.mindTrace s j) = 0) ∨
                    ∑ j : Fin N, MindFormal.mindRelation s i j * MindFormal.mindActivity s j =
                      I.drive (u i) (q i) (MindFormal.mindValue s i))) ∧
            (MindFormal.assembledDrift I.drift u q s = 0 →
                ∀ (i : Fin N), 0 < MindFormal.mindActivity s i → ∀ (j : Fin N), 0 ≤ MindFormal.mindRelation s i j) ∧
              ∀ (_uniqueZero : ∀ (z : Fin n → ℝ), I.response z = 0 ↔ z = 0) (a : T) (i : Fin N),
                0 < I.presence (MindFormal.mindTrace s i) →
                  ((∀ (b : Fin n),
                      I.presence (MindFormal.mindTrace s i) *
                          I.response
                            (fun (b' : Fin n) =>
                              I.drift.reward u b' -
                                ∑ j : Fin N, I.presence (MindFormal.mindTrace s j) / I.τ a * MindFormal.mindValue s j b' a)
                            b =
                        0) ↔
                    ∀ (b : Fin n),
                      ∑ j : Fin N, I.presence (MindFormal.mindTrace s j) / I.τ a * MindFormal.mindValue s j b a =
                        I.drift.reward u b) :=
  @MindFormal.Prospect.pointwise_balances

/-- 16.17; ORDER L46. On the positive branch the actual own-support target derivative is
(P-z_i)/P^2>0 and each rival-support derivative is -z_i/P^2<0, using the full changed pool. P: N,
n, T, Λ, J, _inst, I, u, q, s, i. E: hactive. Other coefficient arguments are held only for these
pointwise derivatives. Named E binders: hactive. No U step is supplied. -/
@[clause "16.17" 18 22]
theorem result_16_17_support_directions_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [_inst : Fintype Λ]
      (I : MindFormal.EquationInstance N n T Λ J) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (i : Fin N)
      (hactive :
        I.activity.g <
          MindFormal.assembledInputs I.drift u q s i /
            MindFormal.pool I.activity.σ (MindFormal.assembledInputs I.drift u q s)),
      have z := MindFormal.assembledInputs I.drift u q s;
      have P := MindFormal.pool I.activity.σ z;
      HasDerivAt
          (fun (r : ℝ) =>
            MindFormal.normalizedTarget I.activity.σ I.activity.g (fun (k : Fin N) => z k + if k = i then r else 0) i)
          ((P - z i) / P ^ 2) 0 ∧
        0 < (P - z i) / P ^ 2 ∧
          (∀ (j : Fin N),
              j ≠ i →
                HasDerivAt
                  (fun (r : ℝ) =>
                    MindFormal.normalizedTarget I.activity.σ I.activity.g (fun (k : Fin N) => z k + if k = j then r else 0)
                      i)
                  (-z i / P ^ 2) 0) ∧
            -z i / P ^ 2 < 0 :=
  @MindFormal.Prospect.support_directions

/-- 16.17; ORDER L46. PT1.13--15 derives the uniform full score error and the native first-act chance
at least 1-B.errorProbability from the existing primitive coefficient enclosures. The original
state-dependent loading, moving writers, all focus modes and returned histories remain. P: Ω,
_inst, N, n, T, Λ, J, _inst_1, _inst_2, _inst_3, E, H, B, C, R, keep, ex0, dT, ev0, L, bridge,
score, offset, χ, w. E: B/C/R primitive coefficient-domain bounds; hH, hcell, hstart, hex, hdT,
hev, hL, hbridge, hbx, hbv, h_enter, h_errors, h_support, h_value, h_activity_read, h_value_read,
h_encoding, h_outside, hw, hkw, h_margin, h_deadline, h_pairs. Only the selected menu needs score
calibration. h_outside is an arbitrary-state coefficient-box bound for every other output;
nonoutputs need no score calibration. hcell/hstart hold the reference only; actual entering error
is paid. h_encoding is the independently computed reference local-read residual on [0,H], not an
actual path-score enclosure. The box event, uniform full score error and native winner
probability are derived. Named E binders: hH, hcell, hstart, hex, hdT, hev, hL, hbridge, hbx,
hbv, h_enter, h_errors, h_support, h_value, h_activity_read, h_value_read, h_encoding, h_outside,
hw, hkw, h_margin, h_deadline, h_pairs. No U step is supplied. -/
@[clause "16.17" 19]
theorem result_16_17_moving_transfer_L46 :
    ∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} (B : MindFormal.OwnBox E H)
      (C : MindFormal.LoadComparison B) (R : MindFormal.OutputComparison C) (keep : Fin N → Bool) (hH : H ≤ E.horizon)
      (hcell : C.cells = 1) (hstart : ∀ (i : Fin N), keep i = Bool.true → C.start i = 0) (ex0 dT ev0 L bridge : ℝ)
      (hex : 0 ≤ ex0) (hdT : 0 ≤ dT) (hev : 0 ≤ ev0) (hL : 0 ≤ L) (hbridge : 0 ≤ bridge) (hbx : 0 ≤ B.ϖx) (hbv : 0 ≤ B.ϖv)
      (h_enter : ∀ (i : Fin N), keep i = Bool.true → C.startError i ≤ ex0) (h_errors : ∀ (i : Fin N), 0 ≤ C.error 0 i)
      (h_support : ∀ (i : Fin N), keep i = Bool.true → (C.error 0 i + ∑ j : Fin N, C.error 0 j) / E.mind.activity.σ ≤ dT)
      (h_value : ∀ (i : Fin N), keep i = Bool.true → ∀ (b : Fin n) (a : T), R.initialError i b a ≤ ev0)
      (h_activity_read : ∀ (i : Fin N), keep i = Bool.true → R.activityModulus i ≤ 1)
      (h_value_read : ∀ (i : Fin N), keep i = Bool.true → ∑ b : Fin n, ∑ a : T, R.valueModulus i b a ≤ L)
      (score : Fin N → ℝ) (offset χ : ℝ)
      (h_encoding :
        ∀ (i : Fin N),
          keep i = Bool.true →
            ∀ t ∈ Set.Icc 0 ↑H,
              |MindFormal.physicalReadReal E.mind.reads.output (C.reference i t) (R.value i) -
                    (C.reference i t + offset + χ * score i)| ≤
                bridge)
      (h_outside :
        ∀ s0 ∈ B.starts,
          ∀ (s : MindFormal.PhysicalState N n T Λ),
            MindFormal.InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
              ∀ (j : Fin N),
                E.mind.reads.outputs j = Bool.true →
                  keep j = Bool.false → (MindFormal.PhysicalNativeReads.scores E.mind.reads Bool.false) s j < E.mind.reads.actionBar)
      (w : Fin N) (hw : E.mind.reads.outputs w = Bool.true) (hkw : keep w = Bool.true)
      (h_margin :
        ∀ (i : Fin N),
          keep i = Bool.true →
            ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * ↑H + B.ϖv) + bridge < E.mind.reads.actionBar - (offset + χ * score i))
      (h_deadline :
        E.mind.reads.actionBar - (offset + χ * score w) + (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * ↑H + B.ϖv) + bridge) ≤
          MindFormal.referenceActivity E.mind.activity.ν
            (MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) w) 0 ↑H)
      (h_pairs :
        ∀ (j : Fin N),
          j ≠ w →
            E.mind.reads.outputs j = Bool.true →
              keep j = Bool.true →
                0 < MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) j →
                  (E.mind.reads.actionBar - (offset + χ * score w) +
                        (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * ↑H + B.ϖv) + bridge)) *
                      MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) j <
                    (E.mind.reads.actionBar - (offset + χ * score j) -
                        (ex0 + dT + 4 * B.ϖx + L * (ev0 + B.Kv * ↑H + B.ϖv) + bridge)) *
                      MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) w),
      1 - B.errorProbability ≤
        E.ground.μ.real {ω : Ω | ∃ t ∈ Set.Icc 0 ↑H, E.supportRecord H Bool.false 0 ω = (t, Sum.inl w)} :=
  @MindFormal.Prospect.moving_prospect_transfer

/-- 16.17; ORDER L46. Increasing current surprise gain scales the full signed II bracket, with exact
difference and both positive and negative direction tests. P: N, n, T, Λ, J, _inst, I, M2, u, q,
s, i, j. E: h_gain. All other drift arguments are fixed only for this local comparison. Named E
binders: h_gain. No U step is supplied. -/
@[clause "16.17" 23]
theorem result_16_17_gain_direction_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [_inst : Fintype Λ]
      (I : MindFormal.EquationInstance N n T Λ J) (M2 : (T → Fin n → ℝ) → ℝ) (u q : Fin N → ℝ)
      (s : MindFormal.MindState (Fin N) n T Λ) (i j : Fin N)
      (h_gain :
        MindFormal.currentGain I.drift u s < M2 fun (a : T) (b : Fin n) => |MindFormal.assembledResidual I.drift u s a b|),
      have change :=
        MindFormal.assembledDrift (I.withRates M2 I.η).drift u q s (Sum.inl (i, j)) -
          MindFormal.assembledDrift I.drift u q s (Sum.inl (i, j));
      change =
          ((M2 fun (a : T) (b : Fin n) => |MindFormal.assembledResidual I.drift u s a b|) -
              MindFormal.currentGain I.drift u s) *
            MindFormal.structuralBracket I.drift u q s i j ∧
        (0 < change ↔ 0 < MindFormal.structuralBracket I.drift u q s i j) ∧
          (change < 0 ↔ MindFormal.structuralBracket I.drift u q s i j < 0) :=
  @MindFormal.Prospect.gain_direction

/-- 16.17; ORDER L46. Changing each III rate changes exactly its own current signed full vector-value
drift by the stated rate difference. P: N, n, T, Λ, J, _inst, I, η2, u, q, s, i, b, a. No
additional E conditions; this identity does not assert a future choice direction. Named E
binders: none. No U step is supplied. -/
@[clause "16.17" 24]
theorem result_16_17_value_rate_direction_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [_inst : Fintype Λ]
      (I : MindFormal.EquationInstance N n T Λ J) (η2 : Fin n → ℝ) (u q : Fin N → ℝ)
      (s : MindFormal.MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T),
      MindFormal.assembledDrift (I.withRates I.gain η2).drift u q s (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) -
          MindFormal.assembledDrift I.drift u q s (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) =
        (η2 b - I.η b) * I.presence (MindFormal.mindTrace s i) * I.response (MindFormal.assembledResidual I.drift u s a) b :=
  @MindFormal.Prospect.value_rate_direction

/-- 16.17; ORDER L46. At fixed nonnegative input and pulse, greater componentwise value magnitudes
weakly raise the admitted magnitude-sensitive drive. P: N, n, T, Λ, J, _inst, _inst_1, _inst_2,
I, u, q, v, w. E: A, hu, hq, h_magnitude; saturation and every value component are retained.
Named E binders: A, hu, hq, h_magnitude. No U step is supplied. -/
@[clause "16.17" 25]
theorem result_16_17_magnitude_drive_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] [_inst_2 : Fintype J] (I : MindFormal.EquationInstance N n T Λ J)
      (A : MindFormal.InstanceAdmission I) (u q : ℝ) (v w : Fin n → T → ℝ) (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ))
      (h_magnitude : ∀ (b : Fin n) (a : T), |v b a| ≤ |w b a|), I.drive u q v ≤ I.drive u q w :=
  @MindFormal.Prospect.magnitude_drive

/-- 16.17; ORDER L46. The actual native focus search determines recipient/time with all guards and
priority. At a pulse onset its complete drive, pool, selected/rival targets and II writer
substitutions have the stated directions. P: Ω, _inst, N, n, T, Λ, J, _inst_1, _inst_2, _inst_3,
E, ω, H, k. No additional E input. The current zero pulse is the domain of the substitution
conclusion, not an externally supplied focus winner. Named E binders: none. No U step is
supplied. -/
@[clause "16.17" 26]
theorem result_16_17_native_focus_L46 :
    ∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (H : NNReal) (k : ℕ),
      have G := E.supportHistory ω;
      have S := (G.native (↑H) Bool.true).search k;
      (∀ (t : ℝ) (i : Fin N),
          S.event = Option.some (t, i) ↔
            (G.native (↑H) Bool.true).release k ≤ t ∧
              t ≤ ↑H ∧
                0 ≤ (G.reads.guards Bool.true) (G.realPath t) i ∧
                  (∀ (s : ℝ),
                      (G.native (↑H) Bool.true).release k ≤ s →
                        s < t → ∀ (j : Fin N), (G.reads.guards Bool.true) (G.realPath s) j < 0) ∧
                    (∀ (j : Fin N),
                        0 ≤ (G.reads.guards Bool.true) (G.realPath t) j →
                          (G.reads.scores Bool.true) (G.realPath t) j ≤ (G.reads.scores Bool.true) (G.realPath t) i) ∧
                      ∀ (j : Fin N),
                        0 ≤ (G.reads.guards Bool.true) (G.realPath t) j →
                          (G.reads.scores Bool.true) (G.realPath t) j = (G.reads.scores Bool.true) (G.realPath t) i →
                            i ≤ j) ∧
        ∀ (t : ℝ) (j : Fin N),
          G.pulse t j = 0 →
            have u := G.input t;
            have q := G.pulse t;
            have s := G.state t;
            have q' := Function.update q j 1;
            have z := MindFormal.assembledInputs E.mind.drift u q s;
            have z' := MindFormal.assembledInputs E.mind.drift u q' s;
            have de := E.mind.drive (u j) 1 (MindFormal.mindValue s j) - E.mind.drive (u j) 0 (MindFormal.mindValue s j);
            0 < de ∧
              0 ≤ z' j - z j ∧
                MindFormal.pool E.mind.activity.σ z' = MindFormal.pool E.mind.activity.σ z + (z' j - z j) ∧
                  MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g z j ≤
                      MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g z' j ∧
                    (∀ (i : Fin N),
                        i ≠ j →
                          MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g z' i ≤
                            MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g z i) ∧
                      (∀ (h : Fin N),
                          MindFormal.assembledDrift E.mind.drift u q' s (Sum.inl (j, h)) -
                              MindFormal.assembledDrift E.mind.drift u q s (Sum.inl (j, h)) =
                            MindFormal.currentGain E.mind.drift u s * (1 - E.mind.β) *
                                E.mind.presence (MindFormal.mindTrace s h) *
                              de) ∧
                        ∀ (i h : Fin N),
                          i ≠ j →
                            MindFormal.assembledDrift E.mind.drift u q' s (Sum.inl (i, h)) =
                              MindFormal.assembledDrift E.mind.drift u q s (Sum.inl (i, h)) :=
  @MindFormal.Prospect.native_focus_directions

/-- 16.17; ORDER L46. Actual native history enters the strict-past causal world input almost surely;
substitution retains all input-dependent support and writer coefficients, the full reference and
the exact primary-return contribution to III. P: Ω, _inst, N, n, T, Λ, J, _inst_1, _inst_2,
_inst_3, E. No additional E input. No unspecified future feedback sign or new native feedback
construction is claimed. Named E binders: none. No U step is supplied. -/
@[clause "16.17" 27]
theorem result_16_17_causal_return_L46 :
    ∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J),
      ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ (t : NNReal),
          have G := E.supportHistory ω;
          have returned := MindFormal.strictPastInput E.world.world (↑t) (↑((G.toFinite t).coupledHistory Bool.false)) ω;
          G.input ↑t = returned ∧
            MindFormal.assembledInputs E.mind.drift (G.input ↑t) (G.pulse ↑t) (G.state ↑t) =
                MindFormal.assembledInputs E.mind.drift returned (G.pulse ↑t) (G.state ↑t) ∧
              MindFormal.assembledDrift E.mind.drift (G.input ↑t) (G.pulse ↑t) (G.state ↑t) =
                  MindFormal.assembledDrift E.mind.drift returned (G.pulse ↑t) (G.state ↑t) ∧
                (∀ (a : T) (b : Fin n),
                    MindFormal.assembledResidual E.mind.drift (G.input ↑t) (G.state ↑t) a b =
                      E.mind.drift.reward returned b -
                        MindFormal.Prospect.predictionReference E.mind.drift (G.state ↑t) a b) ∧
                  ∀ (i : Fin N) (b : Fin n) (a : T) (u' : Fin N → ℝ),
                    MindFormal.assembledDrift E.mind.drift u' (G.pulse ↑t) (G.state ↑t)
                          (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) -
                        MindFormal.assembledDrift E.mind.drift returned (G.pulse ↑t) (G.state ↑t)
                          (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) =
                      G.p (↑t) i * E.mind.η b *
                        (E.mind.response
                            (fun (b' : Fin n) =>
                              MindFormal.assembledResidual E.mind.drift returned (G.state ↑t) a b' +
                                (E.mind.drift.reward u' b' - E.mind.drift.reward returned b'))
                            b -
                          E.mind.response (MindFormal.assembledResidual E.mind.drift returned (G.state ↑t) a) b) :=
  @MindFormal.Prospect.action_return_substitution

/-- 16.17; ORDER L46. The admitted signed local value-read direction is either increasing or
decreasing, and the corresponding action qualification implication follows at the same activity.
P: N, n, T, Λ, J, _inst, _inst_1, _inst_2, I, b, a. E: A. The chosen coordinate direction is
retained, not replaced by the magnitude-to-drive direction. Named E binders: A. No U step is
supplied. -/
@[clause "16.17" 29]
theorem result_16_17_signed_read_L46 :
    ∀ {N n : ℕ} {T : Type u_1} {Λ : Type u_2} {J : Type u_3}
      [_inst : Fintype T] [_inst_1 : Fintype Λ] [_inst_2 : Fintype J] (I : MindFormal.EquationInstance N n T Λ J)
      (A : MindFormal.InstanceAdmission I) (b : Fin n) (a : T),
      (∀ (x : NNReal) (v : Fin n → T → ℝ) (r s : ℝ),
          r ≤ s →
            I.reads.output ⟨(↑x, Function.update v b (Function.update (v b) a r)), NNReal.coe_nonneg x⟩ ≤
                I.reads.output ⟨(↑x, Function.update v b (Function.update (v b) a s)), NNReal.coe_nonneg x⟩ ∧
              (I.reads.actionBar ≤
                  I.reads.output ⟨(↑x, Function.update v b (Function.update (v b) a r)), NNReal.coe_nonneg x⟩ →
                I.reads.actionBar ≤
                  I.reads.output ⟨(↑x, Function.update v b (Function.update (v b) a s)), NNReal.coe_nonneg x⟩)) ∨
        ∀ (x : NNReal) (v : Fin n → T → ℝ) (r s : ℝ),
          r ≤ s →
            I.reads.output ⟨(↑x, Function.update v b (Function.update (v b) a s)), NNReal.coe_nonneg x⟩ ≤
                I.reads.output ⟨(↑x, Function.update v b (Function.update (v b) a r)), NNReal.coe_nonneg x⟩ ∧
              (I.reads.actionBar ≤
                  I.reads.output ⟨(↑x, Function.update v b (Function.update (v b) a s)), NNReal.coe_nonneg x⟩ →
                I.reads.actionBar ≤
                  I.reads.output ⟨(↑x, Function.update v b (Function.update (v b) a r)), NNReal.coe_nonneg x⟩) :=
  @MindFormal.Prospect.signed_read_directions

end
end MindFormal
