import MindFormal.Run.RationalEnclosure
import MindFormal.Tools.ContractionEnclosure
import MindFormal.Tools.ContractionCertificate
set_option linter.style.header false
set_option linter.style.whitespace false
set_option synthInstance.maxSize 4096

/-!
02.20: the general builder's contraction certificate for a mind given as rational data. Each piece
carries its polynomial path, a defect bound and the grid the piece checker uses on the path itself,
and, in a weighted sup norm max_i w_i|z_i| whose weights the certificate names, the tube's width, a
one-sided Lipschitz constant μ of the drift on the tube (possibly negative, certified by the
one-sided checker), the start distance and the radius. The radius is carried across the pieces by
Grönwall's bound at μ in place of a Lipschitz constant, its exponential bounded above by rational
arithmetic. A certificate that checks puts the reference within each piece's radius in the weighted
norm. The reference is the floor's reflected solution; its floor never acts, so the reflection is
included.
-/

namespace MindFormal
open Set
open scoped NNReal

namespace RationalMind

variable {N n : ℕ} {T Λ J : Type} (D : RationalMind N n T Λ J)

/-- 02.20: one piece of a contraction certificate: the approximate path's polynomials in the time
since the piece began; the tube's width r in the weighted norm; the defect bound ε in the sup norm
and the Lipschitz constant K along the path, which the piece checker's grid uses; the one-sided
Lipschitz constant μ on the tube; the distance δ at the piece's start and the radius ρ, both in the
weighted norm; and the grid's number of cells M. -/
structure ContractionPiece (N n : ℕ) (T Λ : Type) where
  path : CoordinateIndex (Fin N) n T Λ → List ℚ
  r : ℚ
  ε : ℚ
  K : ℚ
  μ : ℚ
  δ : ℚ
  ρ : ℚ
  M : ℕ

/-- 02.20: a contraction certificate: the input tolerance η, the weighted norm's weights, and one
piece for each piece of the schedule. -/
structure ContractionCertificate (N n : ℕ) (T Λ : Type) where
  η : ℚ
  weight : CoordinateIndex (Fin N) n T Λ → ℚ
  pieces : List (ContractionPiece N n T Λ)

/-- 02.20: the contraction certificate's piece k (a zero piece past the end). -/
def ContractionCertificate.at (C : ContractionCertificate N n T Λ) (k : ℕ) :
    ContractionPiece N n T Λ :=
  C.pieces.getD k ⟨fun _ ↦ [], 0, 0, 0, 0, 0, 0, 0⟩

/-- 02.20: the grid view: a certificate of the earlier kind with the same paths, defect bounds,
Lipschitz constants and grids and a tube of width zero, on which the piece checker bounds the defect
along the path. -/
def ContractionCertificate.grid (C : ContractionCertificate N n T Λ) : Certificate N n T Λ :=
  ⟨C.η, C.pieces.map fun p ↦ ⟨p.path, 0, p.ε, p.K, p.ρ, p.δ, p.M⟩⟩

theorem ContractionCertificate.grid_at (C : ContractionCertificate N n T Λ) (k : ℕ) :
    C.grid.at k = ⟨(C.at k).path, 0, (C.at k).ε, (C.at k).K, (C.at k).ρ, (C.at k).δ, (C.at k).M⟩ :=
  List.getD_map (l := C.pieces) (n := k)
    (d := (⟨fun _ ↦ [], 0, 0, 0, 0, 0, 0, 0⟩ : ContractionPiece N n T Λ))
    (fun p : ContractionPiece N n T Λ ↦ (⟨p.path, 0, p.ε, p.K, p.ρ, p.δ, p.M⟩ : CertPiece N n T Λ))

/-- 02.20: the largest weight. -/
def weightMax (C : ContractionCertificate N n T Λ) : ℚ := listMax D.stateVars C.weight

/-- 02.20: the bound at piece k's end, δE + (w_max·ε)·h·max(1, E) with E = expUpper(μh) ≥ e^{μh}:
Grönwall's bound at μ, the defect measured in the weighted norm. -/
def endBound (C : ContractionCertificate N n T Λ) (k : ℕ) : ℚ :=
  (C.at k).δ * expUpper ((C.at k).μ * (D.pieceAt k).dur) +
    D.weightMax C * (C.at k).ε * (D.pieceAt k).dur *
      max 1 (expUpper ((C.at k).μ * (D.pieceAt k).dur))

variable [DecidableEq T] [DecidableEq Λ]

/-- 02.20: the checks on piece k: the piece checker on the path (tube width zero) for the defect;
the one-sided checker for μ on the weighted tube of width r; |μh| ≤ 1; δ ≥ 0; δ and the end bound
at most ρ, and ρ below the width; the path's activities and traces nonnegative over the piece; and,
before the last piece, the end bound plus the weighted jump to the next piece's path at most the
next δ. -/
def contractionPieceCheck (C : ContractionCertificate N n T Λ) (k : ℕ) : Bool :=
  (D.pieceData C.grid k).check D.stateVars paramVars D.driftE &&
  (D.pieceData C.grid k).oslCheck D.stateVars D.driftE C.weight (C.at k).r (C.at k).μ &&
  decide (|(C.at k).μ * (D.pieceAt k).dur| ≤ 1) && decide (0 ≤ (C.at k).δ) &&
  decide ((C.at k).δ ≤ (C.at k).ρ) && decide (D.endBound C k ≤ (C.at k).ρ) &&
  decide ((C.at k).ρ < (C.at k).r) &&
  D.stateVars.all (fun v ↦ !floored v || decide (pabs (pderiv ((C.at k).path v))
    (D.pieceAt k).dur * (D.pieceAt k).dur ≤ qeval ((C.at k).path v) 0)) &&
  (decide (D.schedule.length ≤ k + 1) || (decide (D.endBound C k ≤ (C.at (k + 1)).δ) &&
    D.stateVars.all (fun v ↦ decide (D.endBound C k + C.weight v *
      |qeval ((C.at k).path v) (D.pieceAt k).dur - qeval ((C.at (k + 1)).path v) 0| ≤
        (C.at (k + 1)).δ))))

/-- 02.20: THE CONTRACTION CERTIFICATE CHECKER, by rational arithmetic only: one certificate piece
for each schedule piece, a nonnegative tolerance, the data's start within δ₀ of the first piece's
path in the weighted norm, and every piece's checks. -/
def contractionCheck (C : ContractionCertificate N n T Λ) : Bool :=
  decide (C.pieces.length = D.schedule.length) && decide (0 < D.schedule.length) &&
  decide (0 ≤ C.η) &&
  D.stateVars.all (fun c ↦
    decide (C.weight c * |D.start c - qeval ((C.at 0).path c) 0| ≤ (C.at 0).δ)) &&
  (List.range D.schedule.length).all (fun k ↦ D.contractionPieceCheck C k)

omit [DecidableEq T] [DecidableEq Λ] in
theorem ContractionCertificate.grid_path (C : ContractionCertificate N n T Λ) (k : ℕ) :
    (C.grid.at k).path = (C.at k).path := by
  rw [C.grid_at]

/-- 02.20: what a passing piece check gives. -/
theorem contractionPieceCheck_spec {C : ContractionCertificate N n T Λ} {k : ℕ}
    (h : D.contractionPieceCheck C k = true) :
    (D.pieceData C.grid k).check D.stateVars paramVars D.driftE = true ∧
    (D.pieceData C.grid k).oslCheck D.stateVars D.driftE C.weight (C.at k).r (C.at k).μ = true ∧
    |(C.at k).μ * (D.pieceAt k).dur| ≤ 1 ∧ 0 ≤ (C.at k).δ ∧ (C.at k).δ ≤ (C.at k).ρ ∧
    D.endBound C k ≤ (C.at k).ρ ∧ (C.at k).ρ < (C.at k).r ∧
    (∀ v ∈ D.stateVars, floored v = true → pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur *
      (D.pieceAt k).dur ≤ qeval ((C.at k).path v) 0) ∧
    (k + 1 < D.schedule.length → D.endBound C k ≤ (C.at (k + 1)).δ ∧ ∀ v ∈ D.stateVars,
      D.endBound C k + C.weight v * |qeval ((C.at k).path v) (D.pieceAt k).dur -
        qeval ((C.at (k + 1)).path v) 0| ≤ (C.at (k + 1)).δ) := by
  simp only [contractionPieceCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun v hv hf ↦ ?_, fun hk ↦ ?_⟩
  · rcases h8 v hv with h | h
    · rw [h] at hf; exact absurd hf (by simp)
    · exact h
  · rcases h9 with h | h
    · omega
    · exact h

/-- 02.20: what a contraction certificate needs of a reference: admissible data representing its
drift d, whose coefficients are physical C1; the certificate checks; the reference R of d on [0,H],
H at least the schedule's length, starts at the data's start, has the schedule's focus on each piece
and an input continuous on each piece and within the certificate's tolerance η of the schedule's. -/
structure ContractionCertified [Fintype T] [Fintype Λ] (C : ContractionCertificate N n T Λ)
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0} (R : LearningReference d H) : Prop where
  admissible : D.Admissible
  checked : D.contractionCheck C = true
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

variable [Fintype T] [Fintype Λ]

/-- 02.20: THE THEOREM FROM A CHECKED CONTRACTION CERTIFICATE TO THE TUBE. If the certificate checks
and the reference meets `ContractionCertified`, then on each piece k, at every time t of
[τ_k, τ_{k+1}], the reference is within the certificate's radius ρ_k of the approximate path in the
weighted norm: max_v w_v |R(t)_v − y_k(t)_v| ≤ ρ_k. The radius is carried by Grönwall's bound at the
certified one-sided constant μ, so it need not grow with the horizon. -/
theorem contraction_certificate_enclosure {C : ContractionCertificate N n T Λ}
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0} {R : LearningReference d H}
    (hR : D.ContractionCertified C R) :
    ∀ k < D.schedule.length, ∀ t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1)),
      ‖weightMap C.weight (R.path.IccExtend H.coe_nonneg t - D.approx C.grid k t)‖ ≤
        (C.at k).ρ := by
  obtain ⟨hD, hC, hd, hrep, hH, hstart, hinput, hcont, hfocus⟩ := hR
  set m := D.schedule.length with hm
  simp only [contractionCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hC
  obtain ⟨⟨⟨⟨-, hm0⟩, hη⟩, hstart0⟩, hpieces⟩ := hC
  have hspec (k : ℕ) (hk : k < m) := D.contractionPieceCheck_spec (hpieces k hk)
  have hsound (k : ℕ) (hk : k < m) :=
    (D.pieceData C.grid k).check_sound (D.mem_stateVars hD) mem_paramVars (hspec k hk).1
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
      t - D.breaks k ∈ Icc (0 : ℝ) (D.pieceData C.grid k).h := by
    rw [pieceData_h]
    rw [hsucc k hk] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIco {k : ℕ} {t : ℝ} (ht : t ∈ Ico (D.breaks k : ℝ) (D.breaks (k + 1))) :
      t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1)) := ⟨ht.1, ht.2.le⟩
  have hpath (k : ℕ) : (D.pieceData C.grid k).path = (C.at k).path := C.grid_path k
  -- the approximate path is physical
  have hphys (k : ℕ) (hk : k < m) (t : ℝ) (ht : t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1))) :
      PhysicalMindState (D.approx C.grid k t) := by
    have hx := hloc k hk ht
    rw [pieceData_h] at hx
    have hfl (v : CoordinateIndex (Fin N) n T Λ) (hv : floored v = true) :
        0 ≤ D.approx C.grid k t v := by
      have h1 := (hspec k hk).2.2.2.2.2.2.2.1 v (D.mem_stateVars hD v) hv
      have h2 := reval_sub_le ((C.at k).path v) ⟨le_rfl, hx.1.trans hx.2⟩ hx
      rw [sub_zero, abs_of_nonneg hx.1, PieceData.reval_start] at h2
      have h3 : (pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur : ℝ) * (t - D.breaks k) ≤
          (pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur : ℝ) * (D.pieceAt k).dur :=
        mul_le_mul_of_nonneg_left hx.2 (by exact_mod_cast pabs_nonneg _ (hdur k hk).le)
      have h1' : ((pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur * (D.pieceAt k).dur : ℚ) : ℝ)
          ≤ (qeval ((C.at k).path v) 0 : ℝ) := by exact_mod_cast h1
      push_cast at h1'
      change 0 ≤ reval ((C.grid.at k).path v) (t - D.breaks k)
      rw [C.grid_path k]
      linarith [(abs_le.mp h2).1]
    exact ⟨fun i ↦ hfl (.inr (.inl i)) rfl, fun i l ↦ hfl (.inr (.inr (.inr (i, l)))) rfl⟩
  -- the field at the reference's input and focus is the expressions' field
  have hfield (t : ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) :
      assembledDrift d (R.input t) (R.mode t) s =
        fieldR D.driftE (Sum.elim (R.input t) (R.mode t)) s := by
    funext c
    exact hrep _ _ s hs.2 c
  have hparam (k : ℕ) (hk : k < m) (t : ℝ) (ht : t ∈ Ico (D.breaks k : ℝ) (D.breaks (k + 1))) :
      ∀ v, |Sum.elim (R.input t) (R.mode t) v - (D.pieceData C.grid k).paramR (t - D.breaks k) v| ≤
        (D.pieceData C.grid k).η := by
    intro v
    rcases v with i | i
    · exact hinput k hk t ht i
    · change |R.mode t i - reval [(D.pieceAt k).focus i] (t - D.breaks k)| ≤ C.η
      rw [hfocus k hk t ht i]
      simp only [reval, mul_zero, add_zero, sub_self, abs_zero]
      exact_mod_cast hη
  -- the weights
  have hw (v : CoordinateIndex (Fin N) n T Λ) : (0 : ℝ) < C.weight v := by
    have h := (hspec 0 hm0).2.1
    simp only [PieceData.oslCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast (h v (D.mem_stateVars hD v)).1.1
  have hwmax (v : CoordinateIndex (Fin N) n T Λ) : (C.weight v : ℝ) ≤ D.weightMax C := by
    exact_mod_cast le_listMax (f := C.weight) (D.mem_stateVars hD v)
  have hwmax0 : (0 : ℝ) ≤ D.weightMax C := by exact_mod_cast listMax_nonneg _ _
  -- the bounds of each piece
  have hε (k : ℕ) (hk : k < m) : (0 : ℝ) ≤ (C.at k).ε := by
    have h := (hspec k hk).1
    simp only [PieceData.check, Bool.and_eq_true, decide_eq_true_eq] at h
    have h' : (0 : ℚ) ≤ (C.grid.at k).ε := h.1.1.1.2
    rw [C.grid_at] at h'
    exact_mod_cast h'
  have hend (k : ℕ) (hk : k < m) :
      gronwallBound (C.at k).δ (C.at k).μ (D.weightMax C * (C.at k).ε) (D.pieceAt k).dur ≤
        D.endBound C k := by
    obtain ⟨-, -, hμh, hδ, -⟩ := hspec k hk
    have hE := exp_le_expUpper_of_abs_le hμh
    push_cast at hE
    have h := gronwallBound_le_of_exp_le (δ := (C.at k).δ) (by exact_mod_cast hδ)
      (mul_nonneg hwmax0 (hε k hk)) (hdurR k hk).le hE
    unfold endBound
    push_cast
    exact h
  have hrad (k : ℕ) (hk : k < m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (D.pieceAt k).dur) :
      gronwallBound (C.at k).δ (C.at k).μ (D.weightMax C * (C.at k).ε) x ≤ (C.at k).ρ := by
    obtain ⟨-, -, -, -, hδρ, hendρ, -⟩ := hspec k hk
    refine (gronwallBound_le_max (mul_nonneg hwmax0 (hε k hk)) hx).trans (max_le ?_ ?_)
    · exact_mod_cast hδρ
    · exact (hend k hk).trans (by exact_mod_cast hendρ)
  have henc := contraction_enclosure_pieces
    (v := fun t ↦ assembledDrift d (R.input t) (R.mode t))
    (x := R.path.IccExtend H.coe_nonneg) (P := {z | PhysicalMindState z})
    (L := weightMap C.weight) (m := m) (τ := fun k ↦ (D.breaks k : ℝ))
    (y := D.approx C.grid) (y' := D.approxVel C.grid) (δ := fun k ↦ ((C.at k).δ : ℝ))
    (ε := fun k ↦ (D.weightMax C : ℝ) * (C.at k).ε) (r := fun k ↦ ((C.at k).r : ℝ))
    (μ := fun k ↦ ((C.at k).μ : ℝ))
    (fun k hk ↦ by rw [hsucc k hk]; linarith [hdurR k hk])
    (fun _ _ ↦ (R.path.IccExtend H.coe_nonneg).continuous.continuousOn)
    (fun k hk t ht ↦ learningReference_hasDerivWithinAt hd R (hbreak0 k hk.le)
      ((by exact_mod_cast hmono m le_rfl (k + 1) hk : (D.breaks (k + 1) : ℝ) ≤ D.breaks m).trans
        hH) ht (hcont k hk) (continuousOn_const.congr fun t ht ↦ by
          funext i; exact hfocus k hk t ht i))
    (fun _ _ t _ ↦ by
      change PhysicalMindState (R.path.IccExtend H.coe_nonneg t)
      rw [ContinuousMap.coe_IccExtend]
      exact R.physical _)
    (fun k _ ↦ (D.approx_continuous C.grid k).continuousOn)
    (fun k _ t _ ↦ (D.approx_hasDerivAt C.grid k t).hasDerivWithinAt)
    (fun k hk t ht ↦ by
      rw [hfield t _ (hphys k hk t (hIco ht))]
      have h := (hsound k hk).1 (t - D.breaks k) (hloc k hk (hIco ht)) _ (hparam k hk t ht)
      have hεk : ((D.pieceData C.grid k).ε : ℝ) = (C.at k).ε := by
        change (((C.grid.at k).ε : ℚ) : ℝ) = _
        rw [C.grid_at]
      rw [hεk] at h
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hwmax0 (hε k hk))).mpr fun v ↦ ?_
      rw [weightMap_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (hw v)]
      have hv := (norm_le_pi_norm _ v).trans h
      rw [Real.norm_eq_abs] at hv
      exact mul_le_mul (hwmax v) hv (abs_nonneg _) hwmax0)
    (fun k hk t ht z hz hzr ↦ by
      have hy := hphys k hk t (hIco ht)
      have h0 : ‖weightMap C.weight (D.approx C.grid k t -
          (D.pieceData C.grid k).pathR (t - D.breaks k))‖ ≤ (C.at k).r := by
        have hr0 : (0 : ℝ) ≤ (C.at k).r := by
          obtain ⟨-, -, -, hδ, hδρ, -, hρr, -⟩ := hspec k hk
          exact_mod_cast hδ.trans (hδρ.trans hρr.le)
        have : D.approx C.grid k t - (D.pieceData C.grid k).pathR (t - D.breaks k) = 0 := by
          funext v; simp [approx, PieceData.pathR, pieceData]
        rw [this, map_zero, norm_zero]
        exact hr0
      have hz' : ‖weightMap C.weight (z - (D.pieceData C.grid k).pathR (t - D.breaks k))‖ ≤
          (C.at k).r := by
        have : (D.pieceData C.grid k).pathR (t - D.breaks k) = D.approx C.grid k t := by
          funext v; simp [approx, PieceData.pathR, pieceData]
        rw [this]; exact hzr
      obtain ⟨h₀, hh₀, hosl⟩ := (D.pieceData C.grid k).oslCheck_sound (D.mem_stateVars hD)
        (hspec k hk).2.1 (hloc k hk (hIco ht)) (hparam k hk t ht) hz' h0
      refine ⟨h₀, hh₀, fun h hh ↦ ?_⟩
      have e := hosl h hh
      change ‖weightMap C.weight (z - D.approx C.grid k t +
        h • (assembledDrift d (R.input t) (R.mode t) z -
          assembledDrift d (R.input t) (R.mode t) (D.approx C.grid k t)))‖ ≤ _
      rw [hfield t z hz, hfield t _ hy]
      exact e)
    (by
      have hδ0 : (0 : ℝ) ≤ (C.at 0).δ := by exact_mod_cast (hspec 0 hm0).2.2.2.1
      rw [breaks_zero, Rat.cast_zero, ContinuousMap.coe_IccExtend,
        IccExtend_of_mem H.coe_nonneg _ ⟨le_rfl, H.coe_nonneg⟩, learningReference_initial]
      refine (pi_norm_le_iff_of_nonneg hδ0).mpr fun c ↦ ?_
      have h := hstart0 c (D.mem_stateVars hD c)
      have hR : ((C.weight c * |D.start c - qeval ((C.at 0).path c) 0| : ℚ) : ℝ) ≤ (C.at 0).δ := by
        exact_mod_cast h
      push_cast at hR
      rw [weightMap_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (hw c)]
      simpa [approx, hstart, PieceData.reval_start, breaks_zero, C.grid_path 0] using hR)
    (fun k hk ↦ by
      have hk' : k < m := by omega
      have hg := hend k hk'
      rw [show ((D.breaks (k + 1) : ℚ) : ℝ) - D.breaks k = (D.pieceAt k).dur by
        rw [hsucc k hk']; ring]
      have hjump : ‖weightMap C.weight (D.approx C.grid k (D.breaks (k + 1)) -
          D.approx C.grid (k + 1) (D.breaks (k + 1)))‖ ≤ (C.at (k + 1)).δ - D.endBound C k := by
        have hδ1 : (0 : ℝ) ≤ (C.at (k + 1)).δ - D.endBound C k := by
          have h := ((hspec k hk').2.2.2.2.2.2.2.2 hk).1
          have : (0 : ℚ) ≤ (C.at (k + 1)).δ - D.endBound C k := by linarith
          exact_mod_cast this
        refine (pi_norm_le_iff_of_nonneg hδ1).mpr fun v ↦ ?_
        have h := ((hspec k hk').2.2.2.2.2.2.2.2 hk).2 v (D.mem_stateVars hD v)
        have hR : ((D.endBound C k + C.weight v * |qeval ((C.at k).path v) (D.pieceAt k).dur -
            qeval ((C.at (k + 1)).path v) 0| : ℚ) : ℝ) ≤ (C.at (k + 1)).δ := by exact_mod_cast h
        push_cast at hR
        have e1 : D.approx C.grid k (D.breaks (k + 1)) v =
            qeval ((C.at k).path v) (D.pieceAt k).dur := by
          simp only [approx, hsucc k hk', add_sub_cancel_left, ← reval_cast, C.grid_path k]
        have e2 : D.approx C.grid (k + 1) (D.breaks (k + 1)) v =
            qeval ((C.at (k + 1)).path v) 0 := by
          simp only [approx, sub_self, PieceData.reval_start, C.grid_path (k + 1)]
        rw [weightMap_apply, Real.norm_eq_abs, Pi.sub_apply, e1, e2, abs_mul, abs_of_pos (hw v)]
        linarith
      linarith)
    (fun k hk ↦ by
      obtain ⟨-, -, -, -, hδρ, hendρ, hρr, -⟩ := hspec k hk
      have hr : ((C.at k).ρ : ℝ) < (C.at k).r := by exact_mod_cast hρr
      rw [show ((D.breaks (k + 1) : ℚ) : ℝ) - D.breaks k = (D.pieceAt k).dur by
        rw [hsucc k hk]; ring]
      refine lt_of_le_of_lt (max_le ?_ ?_) hr
      · exact_mod_cast hδρ
      · exact (hend k hk).trans (by exact_mod_cast hendρ))
  intro k hk t ht
  refine (henc k hk t ht).trans (hrad k hk ?_)
  have := hloc k hk ht
  rwa [pieceData_h] at this

/-- 02.20: the lowest value coordinate v reaches on piece k: the path's lowest less the radius over
v's weight. -/
def wlowerAt (C : ContractionCertificate N n T Λ) (k : ℕ) (v : CoordinateIndex (Fin N) n T Λ) : ℚ :=
  qeval ((C.at k).path v) 0 - pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur *
    (D.pieceAt k).dur - (C.at k).ρ / C.weight v

/-- 02.20: the highest value coordinate v reaches on piece k: the path's highest plus the radius
over v's weight. -/
def wupperAt (C : ContractionCertificate N n T Λ) (k : ℕ) (v : CoordinateIndex (Fin N) n T Λ) : ℚ :=
  qeval ((C.at k).path v) 0 + pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur *
    (D.pieceAt k).dur + (C.at k).ρ / C.weight v

/-- 02.20: a bound on the state's norm over piece k, from the lowest and highest values. -/
def wnormAt (C : ContractionCertificate N n T Λ) (k : ℕ) : ℚ :=
  listMax D.stateVars fun v ↦ max |D.wlowerAt C k v| |D.wupperAt C k v|

/-- 02.20: THE RANGE MARGINS of a contraction certificate. Under `ContractionCertified`, on each
piece every coordinate v of the reference lies between the piece's lowest and highest values, which
carry the radius over v's weight; the reference's norm is at most wnormAt; and at the piece's end
each coordinate is within ρ_k/w_v of the path's end value. -/
theorem contraction_certificate_margins {C : ContractionCertificate N n T Λ}
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0} {R : LearningReference d H}
    (hR : D.ContractionCertified C R) :
    ∀ k < D.schedule.length, (∀ t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1)), ∀ v,
      (D.wlowerAt C k v : ℝ) ≤ R.path.IccExtend H.coe_nonneg t v ∧
        R.path.IccExtend H.coe_nonneg t v ≤ D.wupperAt C k v) ∧
      (∀ t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1)),
        ‖R.path.IccExtend H.coe_nonneg t‖ ≤ D.wnormAt C k) ∧
      ∀ v, |R.path.IccExtend H.coe_nonneg (D.breaks (k + 1)) v -
        qeval ((C.at k).path v) (D.pieceAt k).dur| ≤ (C.at k).ρ / C.weight v := by
  intro k hk
  have henc := D.contraction_certificate_enclosure hR k hk
  have hpc := D.contractionPieceCheck_spec (by
    have h := hR.checked
    simp only [contractionCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    exact h.2 k hk)
  have hdur : (0 : ℚ) < (D.pieceAt k).dur := by
    have h := hpc.1
    simp only [PieceData.check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1
  have hw (v : CoordinateIndex (Fin N) n T Λ) : (0 : ℝ) < C.weight v := by
    have h := hpc.2.1
    simp only [PieceData.oslCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast (h v (D.mem_stateVars hR.admissible v)).1.1
  have hsucc : (D.breaks (k + 1) : ℝ) = D.breaks k + (D.pieceAt k).dur := by
    rw [D.breaks_succ hk]; push_cast; ring
  have hcoord (t : ℝ) (ht : t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1))) (v) :
      |R.path.IccExtend H.coe_nonneg t v - D.approx C.grid k t v| ≤
        ((C.at k).ρ : ℝ) / C.weight v := by
    have h := abs_sub_le_of_weightMap (henc t ht) (hw v)
    exact h
  have hrange (t : ℝ) (ht : t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1))) (v) :
      (D.wlowerAt C k v : ℝ) ≤ R.path.IccExtend H.coe_nonneg t v ∧
        R.path.IccExtend H.coe_nonneg t v ≤ D.wupperAt C k v := by
    have hx : t - D.breaks k ∈ Icc (0 : ℝ) (D.pieceAt k).dur := by
      rw [hsucc] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := reval_sub_le ((C.at k).path v) ⟨le_rfl, hx.1.trans hx.2⟩ hx
    rw [sub_zero, abs_of_nonneg hx.1, PieceData.reval_start] at h1
    have h2 : (pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur : ℝ) * (t - D.breaks k) ≤
        (pabs (pderiv ((C.at k).path v)) (D.pieceAt k).dur : ℝ) * (D.pieceAt k).dur :=
      mul_le_mul_of_nonneg_left hx.2 (by exact_mod_cast pabs_nonneg _ hdur.le)
    have h3 := hcoord t ht v
    simp only [wlowerAt, wupperAt]
    push_cast
    change |_ - reval ((C.grid.at k).path v) (t - D.breaks k)| ≤ _ at h3
    rw [C.grid_path k] at h3
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h3).1,
      (abs_le.mp h3).2]
  refine ⟨hrange, fun t ht ↦ ?_, fun v ↦ ?_⟩
  · have h0 : (0 : ℝ) ≤ D.wnormAt C k := by exact_mod_cast listMax_nonneg _ _
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun v ↦ ?_
    have hv := le_listMax (f := fun v ↦ max |D.wlowerAt C k v| |D.wupperAt C k v|)
      (D.mem_stateVars hR.admissible v)
    have hvR : (max |D.wlowerAt C k v| |D.wupperAt C k v| : ℝ) ≤ D.wnormAt C k := by
      exact_mod_cast hv
    have hr := hrange t ht v
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      linarith [le_max_left (|(D.wlowerAt C k v : ℝ)|) |(D.wupperAt C k v : ℝ)|,
        le_max_right (|(D.wlowerAt C k v : ℝ)|) |(D.wupperAt C k v : ℝ)|,
        neg_abs_le (D.wlowerAt C k v : ℝ), le_abs_self (D.wupperAt C k v : ℝ)]
  · have h := hcoord (D.breaks (k + 1)) ⟨by rw [hsucc]; linarith [(by exact_mod_cast hdur :
      (0 : ℝ) < (D.pieceAt k).dur)], le_rfl⟩ v
    have e : D.approx C.grid k (D.breaks (k + 1)) v =
        qeval ((C.at k).path v) (D.pieceAt k).dur := by
      simp only [approx, hsucc, add_sub_cancel_left, ← reval_cast, C.grid_path k]
    rw [e] at h
    exact_mod_cast h

omit [DecidableEq T] [DecidableEq Λ] in
/-- 02.20: admissible, well-posed data's own reference meets `ContractionCertified` for any
contraction certificate that checks: its start, its schedule's input exactly (any η ≥ 0) and its
focus. -/
theorem reference_contractionCertified [DecidableEq T] [DecidableEq Λ]
    (hD : D.Admissible) (hW : D.WellPosed)
    {C : ContractionCertificate N n T Λ} (hC : D.contractionCheck C = true) :
    D.ContractionCertified C (D.reference hD hW) := by
  have hη : (0 : ℝ) ≤ C.η := by
    have h := hC
    simp only [contractionCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast h.1.1.2
  refine ⟨hD, hC, D.physicalRegular hD, D.represents_drift hD, le_rfl,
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
