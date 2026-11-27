import MindFormal.Equations.RationalMind
import MindFormal.Run.ReferenceEnclosure
import MindFormal.Run.PhysicalNonexplosion
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
02.20: the general builder's certificate for a mind given as rational data. One piece of the
certificate for each piece of the schedule: a polynomial approximate path, the tube's width, the
claimed defect bound, Lipschitz constant, start distance and tube radius. The checker runs the
piece checker on the drift's expressions, bounds Grönwall's factor by a rational upper bound for
the exponential, and checks the start, the physical path, the room and the carry between pieces,
all by rational arithmetic. A certificate that checks gives every hypothesis of the enclosure
theorem, so any verified reference of a drift the data represents, with the data's start, its
focus and its input within the tolerance, lies within each piece's radius of the approximate path.
-/

namespace MindFormal
open Set
open scoped NNReal

namespace RationalMind

variable {N n : ℕ} {T Λ J : Type} (D : RationalMind N n T Λ J)

/-- 02.20: the schedule's piece k (a zero piece past the end). -/
def pieceAt (k : ℕ) : SchedulePiece N := D.schedule.getD k ⟨0, fun _ ↦ [], fun _ ↦ 0⟩

/-- 02.20: the time at which the schedule's piece k begins. -/
def breaks (k : ℕ) : ℚ := ((D.schedule.take k).map SchedulePiece.dur).sum

theorem breaks_zero : D.breaks 0 = 0 := by simp [breaks]

theorem breaks_succ {k : ℕ} (hk : k < D.schedule.length) :
    D.breaks (k + 1) = D.breaks k + (D.pieceAt k).dur := by
  have h1 : D.schedule.take (k + 1) = D.schedule.take k ++ [D.schedule[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
  have h2 : D.pieceAt k = D.schedule[k] := by
    simp only [pieceAt, List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
  simp only [breaks, h1, h2, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

/-- 02.20: one piece of a certificate: the approximate path's polynomials in the time since the
piece began, the tube's width r, the claimed defect bound ε, Lipschitz constant K, tube radius ρ
and distance δ at the piece's start, and the grid's number of cells M. -/
structure CertPiece (N n : ℕ) (T Λ : Type) where
  path : CoordinateIndex (Fin N) n T Λ → List ℚ
  r : ℚ
  ε : ℚ
  K : ℚ
  ρ : ℚ
  δ : ℚ
  M : ℕ

/-- 02.20: a certificate: the input tolerance η and one piece for each piece of the schedule. -/
structure Certificate (N n : ℕ) (T Λ : Type) where
  η : ℚ
  pieces : List (CertPiece N n T Λ)

/-- 02.20: the certificate's piece k (a zero piece past the end). -/
def Certificate.at (C : Certificate N n T Λ) (k : ℕ) : CertPiece N n T Λ :=
  C.pieces.getD k ⟨fun _ ↦ [], 0, 0, 0, 0, 0, 0⟩

/-- 02.20: the coordinates the floor acts on: activities and traces. -/
def floored : CoordinateIndex (Fin N) n T Λ → Bool
  | .inr (.inl _) => true
  | .inr (.inr (.inr _)) => true
  | _ => false

/-- 02.20: the piece checker's data for piece k: the schedule's duration, input and focus, and the
certificate's path, width, tolerance, constants and grid. -/
def pieceData (C : Certificate N n T Λ) (k : ℕ) :
    PieceData (CoordinateIndex (Fin N) n T Λ) (Fin N ⊕ Fin N) where
  h := (D.pieceAt k).dur
  r := (C.at k).r
  η := C.η
  K := (C.at k).K
  ε := (C.at k).ε
  M := (C.at k).M
  path := (C.at k).path
  param := fun v ↦ match v with
    | .inl i => (D.pieceAt k).input i
    | .inr i => [(D.pieceAt k).focus i]

/-- 02.20: the checks on piece k: the piece checker on the drift's expressions; K > 0 with Kh ≤ 1
and the Grönwall bound with the exponential's rational upper bound at most ρ; ρ below the width;
the path's activities and traces nonnegative over the piece; and, before the last piece, ρ plus
the jump to the next piece's path at most the next δ. -/
def pieceCheck (C : Certificate N n T Λ) (k : ℕ) : Bool :=
  (D.pieceData C k).check D.stateVars paramVars D.driftE &&
  decide (0 < (C.at k).K) && decide ((C.at k).K * (D.pieceAt k).dur ≤ 1) &&
  decide (0 ≤ (C.at k).δ) &&
  decide ((C.at k).δ * expUpper ((C.at k).K * (D.pieceAt k).dur) +
    (C.at k).ε / (C.at k).K * (expUpper ((C.at k).K * (D.pieceAt k).dur) - 1) ≤ (C.at k).ρ) &&
  decide ((C.at k).ρ < (C.at k).r) &&
  D.stateVars.all (fun v ↦ !floored v || decide (pabs (pderiv ((C.at k).path v))
    (D.pieceAt k).dur * (D.pieceAt k).dur ≤ qeval ((C.at k).path v) 0)) &&
  (decide (D.schedule.length ≤ k + 1) || (decide ((C.at k).ρ ≤ (C.at (k + 1)).δ) &&
    D.stateVars.all (fun v ↦ decide ((C.at k).ρ + |qeval ((C.at k).path v) (D.pieceAt k).dur -
      qeval ((C.at (k + 1)).path v) 0| ≤ (C.at (k + 1)).δ))))

/-- 02.20: THE CERTIFICATE CHECKER, by rational arithmetic only: one certificate piece for each
schedule piece, a nonnegative tolerance, the data's start within δ₀ of the first piece's path,
and every piece's checks. -/
def check (C : Certificate N n T Λ) : Bool :=
  decide (C.pieces.length = D.schedule.length) && decide (0 < D.schedule.length) &&
  decide (0 ≤ C.η) &&
  D.stateVars.all (fun c ↦ decide (|D.start c - qeval ((C.at 0).path c) 0| ≤ (C.at 0).δ)) &&
  (List.range D.schedule.length).all (fun k ↦ D.pieceCheck C k)

/-- 02.20: the approximate path of piece k at real time t. -/
noncomputable def approx (C : Certificate N n T Λ) (k : ℕ) (t : ℝ) : MindState (Fin N) n T Λ :=
  fun v ↦ reval ((C.at k).path v) (t - D.breaks k)

/-- 02.20: its derivative. -/
noncomputable def approxVel (C : Certificate N n T Λ) (k : ℕ) (t : ℝ) :
    MindState (Fin N) n T Λ :=
  fun v ↦ reval (pderiv ((C.at k).path v)) (t - D.breaks k)

/-- 02.20: rational data represent a drift when, on every state with nonnegative traces, each
coordinate of the drift is its expression read at the input, focus and state. -/
def Represents [Fintype T] [Fintype Λ] (d : MindDriftData (Fin N) n T Λ) : Prop :=
  ∀ u q (s : MindState (Fin N) n T Λ), (∀ i l, 0 ≤ mindTrace s i l) → ∀ c,
    assembledDrift d u q s c = (D.driftE c).eval (Sum.elim s (Sum.elim u q))

variable [Fintype T] [Fintype Λ] [Fintype J]

omit [Fintype J] in
/-- 02.20: admissible data represent their own drift. -/
theorem represents_drift (hD : D.Admissible) : D.Represents (D.drift hD) :=
  fun u q s hs c ↦ D.drift_eval hD u q s hs c

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem approx_hasDerivAt (C : Certificate N n T Λ) (k : ℕ) (t : ℝ) :
    HasDerivAt (D.approx C k) (D.approxVel C k t) t := by
  refine hasDerivAt_pi.mpr fun v ↦ ?_
  exact (reval_hasDerivAt _ (t - D.breaks k)).comp_sub_const t (D.breaks k : ℝ)

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem approx_continuous (C : Certificate N n T Λ) (k : ℕ) : Continuous (D.approx C k) :=
  continuous_pi fun _ ↦ (reval_continuous _).comp (continuous_id.sub continuous_const)

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- 02.20: what a passing piece check gives. -/
theorem pieceCheck_spec {C : Certificate N n T Λ} {k : ℕ} (h : D.pieceCheck C k = true) :
    (D.pieceData C k).check D.stateVars paramVars D.driftE = true ∧ 0 < (C.at k).K ∧
    (C.at k).K * (D.pieceAt k).dur ≤ 1 ∧ 0 ≤ (C.at k).δ ∧
    (C.at k).δ * expUpper ((C.at k).K * (D.pieceAt k).dur) +
      (C.at k).ε / (C.at k).K * (expUpper ((C.at k).K * (D.pieceAt k).dur) - 1) ≤ (C.at k).ρ ∧
    (C.at k).ρ < (C.at k).r ∧
    (∀ v ∈ D.stateVars, floored v = true → pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur *
      (D.pieceAt k).dur ≤ qeval ((C.at k).path v) 0) ∧
    (k + 1 < D.schedule.length → (C.at k).ρ ≤ (C.at (k + 1)).δ ∧ ∀ v ∈ D.stateVars, (C.at k).ρ +
      |qeval ((C.at k).path v) (D.pieceAt k).dur - qeval ((C.at (k + 1)).path v) 0| ≤
        (C.at (k + 1)).δ) := by
  simp only [pieceCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun v hv hf ↦ ?_, fun hk ↦ ?_⟩
  · rcases h7 v hv with h | h
    · rw [h] at hf; exact absurd hf (by simp)
    · exact h
  · rcases h8 with h | h
    · omega
    · exact h

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem pieceData_h (C : Certificate N n T Λ) (k : ℕ) :
    (D.pieceData C k).h = (D.pieceAt k).dur := rfl

/-- 02.20: what a certificate needs of a reference. The data are admissible and represent the
drift d, whose coefficients are physical C1; the certificate checks; R is a verified reference of d
on [0,H] with H at least the schedule's length, starting at the data's start, with the schedule's
focus on each piece, and an input continuous on each piece and within the certificate's tolerance
η of the schedule's input. -/
structure Certified (C : Certificate N n T Λ) {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) : Prop where
  admissible : D.Admissible
  checked : D.check C = true
  regular : PhysicalCoefficientRegularity d
  represents : D.Represents d
  horizon : (D.breaks D.schedule.length : ℝ) ≤ H
  start : ∀ c, R.start.val c = D.start c
  input : ∀ k < D.schedule.length, ∀ t ∈ Ico (D.breaks k : ℝ) (D.breaks (k + 1)), ∀ i,
    |R.input t i - reval ((D.pieceAt k).input i) (t - D.breaks k)| ≤ C.η
  input_continuous : ∀ k < D.schedule.length,
    ContinuousOn R.input (Ico (D.breaks k : ℝ) (D.breaks (k + 1)))
  focus : ∀ k < D.schedule.length, ∀ t ∈ Ico (D.breaks k : ℝ) (D.breaks (k + 1)), ∀ i,
    R.mode t i = (D.pieceAt k).focus i

omit [Fintype J] in
/-- 02.20: THE THEOREM FROM A CHECKED CERTIFICATE TO THE TUBE. If the certificate checks and the
reference meets `Certified` (admissible data representing its drift, the data's start, the
schedule's focus, its input within η of the schedule's), then on each piece k, at every time t of
[τ_k, τ_{k+1}], the reference is within the certificate's radius ρ_k of the approximate path. -/
theorem certificate_enclosure {C : Certificate N n T Λ} {d : MindDriftData (Fin N) n T Λ}
    {H : ℝ≥0} {R : LearningReference d H} (hR : D.Certified C R) :
    ∀ k < D.schedule.length, ∀ t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1)),
      ‖R.path.IccExtend H.coe_nonneg t - D.approx C k t‖ ≤ (C.at k).ρ := by
  obtain ⟨hD, hC, hd, hrep, hH, hstart, hinput, hcont, hfocus⟩ := hR
  set m := D.schedule.length with hm
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hC
  obtain ⟨⟨⟨⟨-, hm0⟩, hη⟩, hstart0⟩, hpieces⟩ := hC
  have hspec (k : ℕ) (hk : k < m) := D.pieceCheck_spec (hpieces k hk)
  have hsound (k : ℕ) (hk : k < m) :=
    (D.pieceData C k).check_sound (D.mem_stateVars hD) mem_paramVars (hspec k hk).1
  -- the durations and the breakpoints
  have hdur (k : ℕ) (hk : k < m) : 0 < (D.pieceAt k).dur := by
    have h := (hspec k hk).1
    simp only [PieceData.check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1
  have hdurR (k : ℕ) (hk : k < m) : (0 : ℝ) < (D.pieceAt k).dur := by exact_mod_cast hdur k hk
  have hmono : ∀ k ≤ m, ∀ j ≤ k, D.breaks j ≤ D.breaks k := by
    intro k hk
    induction k with
    | zero => intro j hj; obtain rfl : j = 0 := by omega
              exact le_rfl
    | succ k ih =>
      intro j hj
      rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
      · rw [D.breaks_succ (by omega)]
        linarith [ih (by omega) j (by omega), hdur k (by omega)]
      · obtain rfl : j = k + 1 := by omega
        exact le_rfl
  have hbreak0 : ∀ k ≤ m, (0 : ℝ) ≤ D.breaks k := fun k hk ↦ by
    have := hmono k hk 0 (Nat.zero_le _)
    rw [breaks_zero] at this
    exact_mod_cast this
  have hsucc (k : ℕ) (hk : k < m) : (D.breaks (k + 1) : ℝ) = D.breaks k + (D.pieceAt k).dur := by
    rw [D.breaks_succ hk]; push_cast; ring
  have hloc (k : ℕ) (hk : k < m) {t : ℝ} (ht : t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1))) :
      t - D.breaks k ∈ Icc (0 : ℝ) (D.pieceData C k).h := by
    rw [pieceData_h]
    rw [hsucc k hk] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the approximate path is physical
  have hphys (k : ℕ) (hk : k < m) (t : ℝ) (ht : t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1))) :
      PhysicalMindState (D.approx C k t) := by
    have hx := hloc k hk ht
    rw [pieceData_h] at hx
    have hfl (v : CoordinateIndex (Fin N) n T Λ) (hv : floored v = true) :
        0 ≤ D.approx C k t v := by
      have h1 := (hspec k hk).2.2.2.2.2.2.1 v (D.mem_stateVars hD v) hv
      have h2 := reval_sub_le ((C.at k).path v) ⟨le_rfl, hx.1.trans hx.2⟩ hx
      rw [sub_zero, abs_of_nonneg hx.1, PieceData.reval_start] at h2
      have h3 : (pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur : ℝ) * (t - D.breaks k) ≤
          (pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur : ℝ) * (D.pieceAt k).dur :=
        mul_le_mul_of_nonneg_left hx.2 (by exact_mod_cast pabs_nonneg _ (hdur k hk).le)
      have h1' : ((pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur * (D.pieceAt k).dur : ℚ) : ℝ)
          ≤ (qeval ((C.at k).path v) 0 : ℝ) := by exact_mod_cast h1
      push_cast at h1'
      change 0 ≤ reval ((C.at k).path v) (t - D.breaks k)
      linarith [(abs_le.mp h2).1]
    exact ⟨fun i ↦ hfl (.inr (.inl i)) rfl, fun i l ↦ hfl (.inr (.inr (.inr (i, l)))) rfl⟩
  -- the field at the reference's input and focus is the expressions' field
  have hfield (k : ℕ) (t : ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) :
      assembledDrift d (R.input t) (R.mode t) s =
        fieldR D.driftE (Sum.elim (R.input t) (R.mode t)) s := by
    funext c
    exact hrep _ _ s hs.2 c
  have hparam (k : ℕ) (hk : k < m) (t : ℝ) (ht : t ∈ Ico (D.breaks k : ℝ) (D.breaks (k + 1))) :
      ∀ v, |Sum.elim (R.input t) (R.mode t) v - (D.pieceData C k).paramR (t - D.breaks k) v| ≤
        (D.pieceData C k).η := by
    intro v
    rcases v with i | i
    · exact hinput k hk t ht i
    · change |R.mode t i - reval [(D.pieceAt k).focus i] (t - D.breaks k)| ≤ C.η
      rw [hfocus k hk t ht i]
      simp only [reval, mul_zero, add_zero, sub_self, abs_zero]
      exact_mod_cast hη
  have hIco {k : ℕ} {t : ℝ} (ht : t ∈ Ico (D.breaks k : ℝ) (D.breaks (k + 1))) :
      t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1)) := ⟨ht.1, ht.2.le⟩
  -- Grönwall's bound on a piece is at most its radius
  have hgron (k : ℕ) (hk : k < m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (D.pieceAt k).dur) :
      gronwallBound (C.at k).δ (Real.toNNReal (C.at k).K) (C.at k).ε x ≤ (C.at k).ρ := by
    obtain ⟨-, hK, hKh, hδ, hρ, -⟩ := hspec k hk
    have hε : (0 : ℝ) ≤ (C.at k).ε := by
      have h := (hspec k hk).1
      simp only [PieceData.check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact_mod_cast h.1.1.1.2
    have hKR : (0 : ℝ) < (C.at k).K := by exact_mod_cast hK
    rw [Real.coe_toNNReal _ hKR.le]
    have hE := exp_le_expUpper (mul_nonneg hK.le (hdur k hk).le) hKh
    push_cast at hE
    have h := gronwallBound_le_upper (δ := (C.at k).δ) (by exact_mod_cast hδ) hε hKR hx hE
    have hρR : (((C.at k).δ * expUpper ((C.at k).K * (D.pieceAt k).dur) + (C.at k).ε /
        (C.at k).K * (expUpper ((C.at k).K * (D.pieceAt k).dur) - 1) : ℚ) : ℝ) ≤ (C.at k).ρ := by
      exact_mod_cast hρ
    push_cast at hρR
    linarith
  have henc := learningReference_enclosure hd R (m := m) (τ := fun k ↦ (D.breaks k : ℝ))
    (y := D.approx C) (y' := D.approxVel C) (δ := fun k ↦ ((C.at k).δ : ℝ))
    (ε := fun k ↦ ((C.at k).ε : ℝ)) (r := fun k ↦ ((C.at k).r : ℝ))
    (K := fun k ↦ Real.toNNReal (C.at k).K)
    (fun k hk ↦ ⟨hbreak0 k hk.le, by rw [hsucc k hk]; linarith [hdurR k hk],
      (by exact_mod_cast hmono m le_rfl (k + 1) hk : (D.breaks (k + 1) : ℝ) ≤ D.breaks m).trans hH⟩)
    hcont
    (fun k hk ↦ continuousOn_const.congr fun t ht ↦ by
      funext i; exact hfocus k hk t ht i)
    (fun k _ ↦ (D.approx_continuous C k).continuousOn)
    (fun k _ t _ ↦ (D.approx_hasDerivAt C k t).hasDerivWithinAt)
    (fun k hk t ht ↦ hphys k hk t (hIco ht))
    (fun k hk t ht ↦ by
      rw [hfield k t _ (hphys k hk t (hIco ht))]
      exact (hsound k hk).1 (t - D.breaks k) (hloc k hk (hIco ht)) _ (hparam k hk t ht))
    (fun k hk t ht ↦ by
      have hL := (hsound k hk).2 (t - D.breaks k) (hloc k hk (hIco ht)) _ (hparam k hk t ht)
      refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' ↦ ?_
      rw [hfield k t z hz.2, hfield k t z' hz'.2]
      exact hL.dist_le_mul z hz.1 z' hz'.1)
    (by
      have hδ0 : (0 : ℝ) ≤ (C.at 0).δ := by exact_mod_cast (hspec 0 hm0).2.2.2.1
      rw [breaks_zero, Rat.cast_zero, ContinuousMap.coe_IccExtend,
        IccExtend_of_mem H.coe_nonneg _ ⟨le_rfl, H.coe_nonneg⟩, learningReference_initial]
      refine (pi_norm_le_iff_of_nonneg hδ0).mpr fun c ↦ ?_
      have h := hstart0 c (D.mem_stateVars hD c)
      have hR : ((|D.start c - qeval ((C.at 0).path c) 0| : ℚ) : ℝ) ≤ (C.at 0).δ := by
        exact_mod_cast h
      push_cast at hR
      simpa [approx, hstart, PieceData.reval_start, breaks_zero] using hR)
    (fun k hk ↦ by
      have hg := hgron k (by omega) (x := (D.breaks (k + 1) : ℝ) - D.breaks k)
        ⟨by rw [hsucc k (by omega)]; linarith [hdurR k (by omega)],
          by rw [hsucc k (by omega)]; linarith⟩
      have hjump : ‖D.approx C k (D.breaks (k + 1)) - D.approx C (k + 1) (D.breaks (k + 1))‖ ≤
          (C.at (k + 1)).δ - (C.at k).ρ := by
        have hδ1 : (0 : ℝ) ≤ (C.at (k + 1)).δ - (C.at k).ρ := by
          have h := ((hspec k (by omega)).2.2.2.2.2.2.2 hk).1
          have : (0 : ℚ) ≤ (C.at (k + 1)).δ - (C.at k).ρ := by linarith
          exact_mod_cast this
        refine (pi_norm_le_iff_of_nonneg hδ1).mpr fun v ↦ ?_
        have h := ((hspec k (by omega)).2.2.2.2.2.2.2 hk).2 v (D.mem_stateVars hD v)
        have hR : ((C.at k).ρ + |qeval ((C.at k).path v) (D.pieceAt k).dur -
            qeval ((C.at (k + 1)).path v) 0| : ℝ) ≤ (C.at (k + 1)).δ := by exact_mod_cast h
        push_cast at hR
        have e1 : D.approx C k (D.breaks (k + 1)) v =
            qeval ((C.at k).path v) (D.pieceAt k).dur := by
          simp only [approx, hsucc k (by omega), add_sub_cancel_left, ← reval_cast]
        have e2 : D.approx C (k + 1) (D.breaks (k + 1)) v = qeval ((C.at (k + 1)).path v) 0 := by
          simp only [approx, sub_self, PieceData.reval_start]
        rw [Pi.sub_apply, e1, e2, Real.norm_eq_abs]
        linarith
      linarith)
    (fun k hk ↦ by
      have hg := hgron k hk (x := (D.breaks (k + 1) : ℝ) - D.breaks k)
        ⟨by rw [hsucc k hk]; linarith [hdurR k hk], by rw [hsucc k hk]; linarith⟩
      have hr : ((C.at k).ρ : ℝ) < (C.at k).r := by exact_mod_cast (hspec k hk).2.2.2.2.2.1
      exact hg.trans_lt hr)
  intro k hk t ht
  exact (henc k hk t ht).trans (hgron k hk (by
    have := hloc k hk ht
    rwa [pieceData_h] at this))

/-- 02.20: the lowest value piece k's path reaches over the piece, less the radius. -/
def lowerAt (C : Certificate N n T Λ) (k : ℕ) (v : CoordinateIndex (Fin N) n T Λ) : ℚ :=
  qeval ((C.at k).path v) 0 - pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur *
    (D.pieceAt k).dur - (C.at k).ρ

/-- 02.20: the highest value piece k's path reaches over the piece, plus the radius. -/
def upperAt (C : Certificate N n T Λ) (k : ℕ) (v : CoordinateIndex (Fin N) n T Λ) : ℚ :=
  qeval ((C.at k).path v) 0 + pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur *
    (D.pieceAt k).dur + (C.at k).ρ

/-- 02.20: a bound on the state's norm over piece k, from the lowest and highest values. -/
def normAt (C : Certificate N n T Λ) (k : ℕ) : ℚ :=
  listMax D.stateVars fun v ↦ max |D.lowerAt C k v| |D.upperAt C k v|

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- 02.20: every time of [0, τ_m] lies in some piece. -/
theorem exists_piece {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (D.breaks D.schedule.length)) (hm : 0 < D.schedule.length) :
    ∃ k < D.schedule.length, t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1)) := by
  have key : ∀ j, 1 ≤ j → j ≤ D.schedule.length → t ≤ D.breaks j →
      ∃ k < j, t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1)) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hj htj
      by_cases hle : j ≥ 1 ∧ t ≤ D.breaks j
      · obtain ⟨k, hk, hkt⟩ := ih hle.1 (by omega) hle.2
        exact ⟨k, by omega, hkt⟩
      · refine ⟨j, by omega, ?_, htj⟩
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [breaks_zero, Rat.cast_zero]; exact ht.1
        · push Not at hle
          exact (hle hj0).le
  exact key _ hm le_rfl ht.2

omit [Fintype J] in
/-- 02.20: THE RANGE MARGINS. Under `Certified`, on each piece every coordinate of the reference
lies between the piece's lowest and highest values, and the reference's norm is at most normAt;
at the piece's end each coordinate is within ρ_k of the path's end value. -/
theorem certificate_margins {C : Certificate N n T Λ} {d : MindDriftData (Fin N) n T Λ}
    {H : ℝ≥0} {R : LearningReference d H} (hR : D.Certified C R) :
    ∀ k < D.schedule.length, (∀ t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1)), ∀ v,
      (D.lowerAt C k v : ℝ) ≤ R.path.IccExtend H.coe_nonneg t v ∧
        R.path.IccExtend H.coe_nonneg t v ≤ D.upperAt C k v) ∧
      (∀ t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1)),
        ‖R.path.IccExtend H.coe_nonneg t‖ ≤ D.normAt C k) ∧
      ∀ v, |R.path.IccExtend H.coe_nonneg (D.breaks (k + 1)) v -
        qeval ((C.at k).path v) (D.pieceAt k).dur| ≤ (C.at k).ρ := by
  intro k hk
  have henc := D.certificate_enclosure hR k hk
  have hpc := D.pieceCheck_spec (by
    have h := hR.checked
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    exact h.2 k hk)
  have hdur : (0 : ℚ) < (D.pieceAt k).dur := by
    have h := hpc.1
    simp only [PieceData.check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1
  have hsucc : (D.breaks (k + 1) : ℝ) = D.breaks k + (D.pieceAt k).dur := by
    rw [D.breaks_succ hk]; push_cast; ring
  have hcoord (t : ℝ) (ht : t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1))) (v) :
      |R.path.IccExtend H.coe_nonneg t v - D.approx C k t v| ≤ (C.at k).ρ :=
    (norm_le_pi_norm (R.path.IccExtend H.coe_nonneg t - D.approx C k t) v).trans (henc t ht)
  have hrange (t : ℝ) (ht : t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1))) (v) :
      (D.lowerAt C k v : ℝ) ≤ R.path.IccExtend H.coe_nonneg t v ∧
        R.path.IccExtend H.coe_nonneg t v ≤ D.upperAt C k v := by
    have hx : t - D.breaks k ∈ Icc (0 : ℝ) (D.pieceAt k).dur := by
      rw [hsucc] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := reval_sub_le ((C.at k).path v) ⟨le_rfl, hx.1.trans hx.2⟩ hx
    rw [sub_zero, abs_of_nonneg hx.1, PieceData.reval_start] at h1
    have h2 : (pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur : ℝ) * (t - D.breaks k) ≤
        (pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur : ℝ) * (D.pieceAt k).dur :=
      mul_le_mul_of_nonneg_left hx.2 (by exact_mod_cast pabs_nonneg _ hdur.le)
    have h3 := hcoord t ht v
    simp only [lowerAt, upperAt]
    push_cast
    change |_ - reval ((C.at k).path v) (t - D.breaks k)| ≤ _ at h3
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h3).1,
      (abs_le.mp h3).2]
  refine ⟨hrange, fun t ht ↦ ?_, fun v ↦ ?_⟩
  · have h0 : (0 : ℝ) ≤ D.normAt C k := by exact_mod_cast listMax_nonneg _ _
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun v ↦ ?_
    have hv := le_listMax (f := fun v ↦ max |D.lowerAt C k v| |D.upperAt C k v|)
      (D.mem_stateVars hR.admissible v)
    have hvR : (max |D.lowerAt C k v| |D.upperAt C k v| : ℝ) ≤ D.normAt C k := by
      exact_mod_cast hv
    have hr := hrange t ht v
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      linarith [le_max_left (|(D.lowerAt C k v : ℝ)|) |(D.upperAt C k v : ℝ)|,
        le_max_right (|(D.lowerAt C k v : ℝ)|) |(D.upperAt C k v : ℝ)|,
        neg_abs_le (D.lowerAt C k v : ℝ), le_abs_self (D.upperAt C k v : ℝ)]
  · have h := hcoord (D.breaks (k + 1)) ⟨by rw [hsucc]; linarith [(by exact_mod_cast hdur :
      (0 : ℝ) < (D.pieceAt k).dur)], le_rfl⟩ v
    have e : D.approx C k (D.breaks (k + 1)) v = qeval ((C.at k).path v) (D.pieceAt k).dur := by
      simp only [approx, hsucc, add_sub_cancel_left, ← reval_cast]
    rwa [e] at h

/-! The data's own reference: the schedule read as an input and a focus, and the reference built
from the data alone. -/

/-- 02.20: the schedule read at time t from a start time a: piece p's value f p (t − a) before
a + p.dur, then the rest of the schedule; zero past its end. -/
noncomputable def schedRead (f : SchedulePiece N → ℝ → Fin N → ℝ) :
    List (SchedulePiece N) → ℝ → ℝ → Fin N → ℝ
  | [], _, _ => 0
  | p :: ps, a, t => if t < a + p.dur then f p (t - a) else schedRead f ps (a + p.dur) t

/-- 02.20: the schedule's input: each piece's polynomials. -/
noncomputable def inputRead (p : SchedulePiece N) (x : ℝ) : Fin N → ℝ :=
  fun i ↦ reval (p.input i) x

/-- 02.20: the schedule's focus: each piece's constant. -/
noncomputable def focusRead (p : SchedulePiece N) (_ : ℝ) : Fin N → ℝ := fun i ↦ (p.focus i : ℝ)

theorem schedRead_measurable (f : SchedulePiece N → ℝ → Fin N → ℝ)
    (hf : ∀ p, Continuous (f p)) (L : List (SchedulePiece N)) (a : ℝ) :
    Measurable (schedRead f L a) := by
  induction L generalizing a with
  | nil => exact measurable_const
  | cons p ps ih =>
    exact Measurable.ite measurableSet_Iio
      ((hf p).measurable.comp (measurable_id.sub_const a)) (ih _)

theorem schedRead_cases (f : SchedulePiece N → ℝ → Fin N → ℝ) (L : List (SchedulePiece N))
    {a t : ℝ} (hat : a ≤ t) :
    schedRead f L a t = 0 ∨
      ∃ p ∈ L, ∃ x : ℝ, 0 ≤ x ∧ x < (p.dur : ℝ) ∧ schedRead f L a t = f p x := by
  induction L generalizing a with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    by_cases ht : t < a + p.dur
    · exact Or.inr ⟨p, List.mem_cons_self, t - a, by linarith, by linarith,
        by simp only [schedRead, ht, ite_true]⟩
    · have hs : schedRead f (p :: ps) a t = schedRead f ps (a + p.dur) t := by
        simp only [schedRead, ht, ite_false]
      rw [hs]
      rcases ih (a := a + p.dur) (by linarith) with h | ⟨q, hq, x, hx0, hx1, hx⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, x, hx0, hx1, hx⟩

theorem schedRead_piece (f : SchedulePiece N → ℝ → Fin N → ℝ) (L : List (SchedulePiece N))
    (hL : ∀ p ∈ L, 0 < p.dur) {k : ℕ} (hk : k < L.length) {a t : ℝ}
    (ht : t ∈ Ico (a + ((L.take k).map fun p ↦ (p.dur : ℝ)).sum)
      (a + ((L.take (k + 1)).map fun p ↦ (p.dur : ℝ)).sum)) :
    schedRead f L a t = f L[k] (t - (a + ((L.take k).map fun p ↦ (p.dur : ℝ)).sum)) := by
  induction L generalizing a k with
  | nil => simp at hk
  | cons p ps ih =>
    rcases k with _ | j
    · simp only [List.take_zero, List.map_nil, List.sum_nil, add_zero, List.take_succ_cons,
        List.map_cons, List.sum_cons, List.getElem_cons_zero] at ht ⊢
      simp only [schedRead, ht.2, ite_true]
    · have hj : j < ps.length := by simpa using hk
      have hsum : 0 ≤ ((ps.take j).map fun p ↦ (p.dur : ℝ)).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          exact_mod_cast (hL q (List.mem_cons_of_mem _ (List.mem_of_mem_take hq))).le
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        at ht ⊢
      have hnot : ¬ t < a + p.dur := by linarith [ht.1]
      simp only [schedRead, hnot, ite_false]
      have h := ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)) hj (a := a + p.dur)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [h]
      congr 1
      ring

omit [Fintype J] in
/-- 02.20: admissible data have physical C1 coefficients. -/
theorem physicalRegular (hD : D.Admissible) : PhysicalCoefficientRegularity (D.drift hD) :=
  canonicalPresence_regular_of_primitives _ (D.regular hD) (D.presence_derivative_lipschitz hD)

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem breaks_cast (k : ℕ) :
    (D.breaks k : ℝ) = ((D.schedule.take k).map fun p ↦ (p.dur : ℝ)).sum := by
  simp [breaks, Rat.cast_list_sum, List.map_map, Function.comp_def]

/-- 02.20: the horizon of well-posed data: the schedule's total duration. -/
def horizon (hW : D.WellPosed) : ℝ≥0 :=
  ⟨D.breaks D.schedule.length, by
    rw [breaks_cast]
    exact List.sum_nonneg fun x hx ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact_mod_cast (hW.dur_pos q (List.mem_of_mem_take hq)).le⟩

/-- 02.20: a bound on one piece's input. -/
def pieceInputBound (p : SchedulePiece N) : ℚ :=
  listMax (List.finRange N) fun i ↦ pabs (p.input i) p.dur

/-- 02.20: a bound on the schedule's input. -/
def inputBound : ℚ := listMax D.schedule pieceInputBound

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem schedRead_input_bound (hW : D.WellPosed) {t : ℝ} (ht : 0 ≤ t) :
    ‖schedRead inputRead D.schedule 0 t‖ ≤ D.inputBound ∧
      0 ≤ schedRead inputRead D.schedule 0 t := by
  have hU : (0 : ℝ) ≤ D.inputBound := by exact_mod_cast listMax_nonneg _ _
  rcases schedRead_cases inputRead D.schedule ht with h | ⟨p, hp, x, hx0, hx1, hx⟩
  · rw [h]; simpa using hU
  · rw [hx]
    have hd : (0 : ℚ) ≤ p.dur := (hW.dur_pos p hp).le
    refine ⟨(pi_norm_le_iff_of_nonneg hU).mpr fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Real.norm_eq_abs]
      have h1 := abs_reval_le (p.input i) hd (x := x) (by rw [abs_of_nonneg hx0]; exact hx1.le)
      have h2a : pabs (p.input i) p.dur ≤ pieceInputBound p :=
        le_listMax (f := fun i ↦ pabs (p.input i) p.dur) (List.mem_finRange i)
      have h2b : pieceInputBound p ≤ D.inputBound := le_listMax hp
      have h2 : (pabs (p.input i) p.dur : ℝ) ≤ D.inputBound := by exact_mod_cast h2a.trans h2b
      exact h1.trans h2
    · have h1 := hW.input_nonneg p hp i
      have h2 := reval_sub_le (p.input i) (h := p.dur) ⟨le_rfl, by exact_mod_cast hd⟩ (y := x)
        ⟨hx0, hx1.le⟩
      rw [sub_zero, abs_of_nonneg hx0, PieceData.reval_start] at h2
      have h3 : (pabs (pderiv (p.input i)) p.dur : ℝ) * x ≤
          pabs (pderiv (p.input i)) p.dur * p.dur :=
        mul_le_mul_of_nonneg_left hx1.le (by exact_mod_cast pabs_nonneg _ hd)
      have h1' : ((pabs (pderiv (p.input i)) p.dur * p.dur : ℚ) : ℝ) ≤
          (qeval (p.input i) 0 : ℝ) := by
        exact_mod_cast h1
      push_cast at h1'
      change 0 ≤ reval (p.input i) x
      linarith [(abs_le.mp h2).1]

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem schedRead_focus_binary (hW : D.WellPosed) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    schedRead focusRead D.schedule 0 t i ∈ ({0, 1} : Set ℝ) := by
  rcases schedRead_cases focusRead D.schedule ht with h | ⟨p, hp, x, -, -, hx⟩
  · rw [h]; simp
  · rw [hx]
    rcases hW.focus_binary p hp i with h | h <;> simp [focusRead, h]

/-- 02.20: THE DATA'S OWN REFERENCE: the unique physical solution, on the schedule's horizon, of the
admitted drift of the data from their start, under the schedule's input and focus, with no noise.
Nothing but the data and their admission and well-posedness is used. -/
noncomputable def reference (hD : D.Admissible) (hW : D.WellPosed) :
    LearningReference (D.drift hD) (D.horizon hW) :=
  let hstart : PhysicalMindState (fun c ↦ (D.start c : ℝ)) :=
    ⟨fun i ↦ by
        change (0 : ℝ) ≤ (D.start (.inr (.inl i)) : ℝ); exact_mod_cast hW.start_activity i,
      fun i l ↦ by
        change (0 : ℝ) ≤ (D.start (.inr (.inr (.inr (i, l)))) : ℝ)
        exact_mod_cast hW.start_trace i l⟩
  let h := physicalDrift_nonexplosion (D.drift hD) (D.physicalRegular hD)
    (fun l ↦ (by exact_mod_cast (hD.rate_pos l).le : (0 : ℝ) ≤ D.rate l))
    (D.horizon hW).coe_nonneg (by exact_mod_cast listMax_nonneg _ _ : (0 : ℝ) ≤ D.inputBound)
    (schedRead inputRead D.schedule 0) (schedRead focusRead D.schedule 0)
    (schedRead_measurable _ (fun p ↦ continuous_pi fun i ↦ reval_continuous _) _ _)
    (schedRead_measurable _ (fun _ ↦ continuous_const) _ _)
    (fun t ht ↦ (D.schedRead_input_bound hW ht.1).1)
    (fun t ht ↦ (D.schedRead_input_bound hW ht.1).2)
    (fun t ht i ↦ D.schedRead_focus_binary hW ht.1 i)
    (fun c ↦ (D.start c : ℝ)) hstart 0 rfl (fun _ _ _ ↦ rfl)
  { start := ⟨fun c ↦ (D.start c : ℝ), hstart⟩
    input := schedRead inputRead D.schedule 0
    mode := schedRead focusRead D.schedule 0
    input_measurable :=
      schedRead_measurable _ (fun p ↦ continuous_pi fun i ↦ reval_continuous _) _ _
    mode_measurable := schedRead_measurable _ (fun _ ↦ continuous_const) _ _
    input_nonnegative := fun t ht ↦ (D.schedRead_input_bound hW ht.1).2
    mode_binary := fun t ht i ↦ D.schedRead_focus_binary hW ht.1 i
    path := h.choose
    physical := h.choose_spec.1.2.1
    integrable := h.choose_spec.1.2.2.choose
    equation := h.choose_spec.1.2.2.choose_spec }

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem schedRead_on_piece (f : SchedulePiece N → ℝ → Fin N → ℝ) (hW : D.WellPosed) {k : ℕ}
    (hk : k < D.schedule.length) {t : ℝ}
    (ht : t ∈ Ico (D.breaks k : ℝ) (D.breaks (k + 1))) :
    schedRead f D.schedule 0 t = f (D.pieceAt k) (t - D.breaks k) := by
  rw [breaks_cast, breaks_cast] at ht
  have h := schedRead_piece f D.schedule hW.dur_pos hk (a := 0) (t := t) (by simpa using ht)
  have hp : D.pieceAt k = D.schedule[k] := by
    simp only [pieceAt, List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
  rw [h, hp, breaks_cast, zero_add]

omit [Fintype J] in
/-- 02.20: THE DATA'S OWN REFERENCE LIES IN THE TUBE. For admissible, well-posed data and a
certificate that checks, the data's own reference is within ρ_k of the approximate path on each
piece k. -/
theorem reference_enclosure (hD : D.Admissible) (hW : D.WellPosed) {C : Certificate N n T Λ}
    (hC : D.check C = true) :
    ∀ k < D.schedule.length, ∀ t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1)),
      ‖(D.reference hD hW).path.IccExtend (D.horizon hW).coe_nonneg t - D.approx C k t‖ ≤
        (C.at k).ρ := by
  have hη : (0 : ℝ) ≤ C.η := by
    have h := hC
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast h.1.1.2
  refine D.certificate_enclosure ⟨hD, hC, D.physicalRegular hD, D.represents_drift hD, le_rfl,
    fun c ↦ rfl, fun k hk t ht i ↦ ?_, fun k hk ↦ ?_, fun k hk t ht i ↦ ?_⟩
  · change |schedRead inputRead D.schedule 0 t i - _| ≤ _
    rw [D.schedRead_on_piece inputRead hW hk ht]
    simpa [inputRead] using hη
  · have hc : Continuous fun t : ℝ ↦ inputRead (D.pieceAt k) (t - D.breaks k) :=
      continuous_pi fun i ↦ (reval_continuous _).comp (continuous_id.sub continuous_const)
    refine hc.continuousOn.congr fun t ht ↦ ?_
    change schedRead inputRead D.schedule 0 t = _
    rw [D.schedRead_on_piece inputRead hW hk ht]
  · change schedRead focusRead D.schedule 0 t i = _
    rw [D.schedRead_on_piece focusRead hW hk ht]
    rfl

end RationalMind

end MindFormal
