import MindFormal.Equations.AdmittedMind
import MindFormal.Equations.DriftGrowthObstruction
import MindFormal.Tools.PieceCertificate
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
02.12, 02.20: a mind given as finite rational data. The instance's functions are written in one
fixed language with rational coefficients: ψ = [z]₊; the drive D(u,q,v) = a·u + b·q; linear
residue, presence, delivery (from the primary channels only) and response; the write gain
M(z) = m₀ + Σ m·min(z, cap); linear attention and action reads; constant noise of a chosen size
e > 0 times a rational loading. With the start and a piecewise schedule of polynomial inputs and
binary focus, this is the general builder's data. Admission is decided by finitely many rational
inequalities (`RationalMind.Admissible`, decidable): C1 holds for every function of the language,
C2 is a finite check on the loading, C3 holds by the types. The drift is also given as a vector of
expressions in the state, input and focus, equal to the admitted drift on every state with
nonnegative traces.
-/

namespace MindFormal
open Set
open scoped BigOperators NNReal

/-- 02.20: one piece of the schedule: its duration, each content's input as a polynomial in the time
since the piece began, and each content's prescribed focus. -/
structure SchedulePiece (N : ℕ) where
  dur : ℚ
  input : Fin N → List ℚ
  focus : Fin N → ℚ

/-- 02.12, 02.20: a mind given as finite rational data: the lists naming the horizons and trace
rates, every constant and every function of the instance in the fixed language, the reads, the
noise loading, the start and the schedule. -/
structure RationalMind (N n : ℕ) (T Λ J : Type) where
  horizons : List T
  rates : List Λ
  ν : ℚ
  σ : ℚ
  g : ℚ
  β : ℚ
  η : Fin n → ℚ
  τ : T → ℚ
  rate : Λ → ℚ
  driveInput : ℚ
  driveFocus : ℚ
  residue : Λ → ℚ
  presence : Λ → ℚ
  delivery : Fin n → Fin N → ℚ
  response : Fin n → Fin n → ℚ
  gainFloor : ℚ
  gainWeight : T → Fin n → ℚ
  gainCap : ℚ
  sensed : Finset (Fin N)
  primary : Finset (Fin N)
  attentionActivity : ℚ
  attentionValue : Fin n → T → ℚ
  outputActivity : ℚ
  outputValue : Fin n → T → ℚ
  outputs : Fin N → Bool
  awarenessBar : ℚ
  attentionBar : ℚ
  actionBar : ℚ
  pause : Bool → ℚ
  loading : CoordinateIndex (Fin N) n T Λ → J → ℚ
  start : CoordinateIndex (Fin N) n T Λ → ℚ
  schedule : List (SchedulePiece N)

namespace RationalMind

variable {N n : ℕ} {T Λ J : Type} [Fintype T] [Fintype Λ] [Fintype J]
  (D : RationalMind N n T Λ J)

/-- 02.12: admission of rational data, as finitely many rational inequalities: the index lists
name each horizon and rate once; the constants have the signs and ranges of §1–§5 (ν, σ > 0,
0 < g < 1, 0 < β < 1, n ≥ 1, η > 0, distinct positive horizons and rates, refractory periods
positive, awareness bar nonnegative, primary ⊆ sensed); the functions have their declared
monotonicity (a ≥ 0 and b > 0 in the drive, presence and delivery weights nonnegative, gain floor
positive and gain weights nonnegative, reads nondecreasing in activity); and C2: each activity and
relation loading row and each content-horizon value block is nonzero, each trace row zero. -/
structure Admissible : Prop where
  horizons_nodup : D.horizons.Nodup
  horizons_complete : ∀ t, t ∈ D.horizons
  rates_nodup : D.rates.Nodup
  rates_complete : ∀ l, l ∈ D.rates
  ν_pos : 0 < D.ν
  σ_pos : 0 < D.σ
  g_pos : 0 < D.g
  g_lt_one : D.g < 1
  β_pos : 0 < D.β
  β_lt_one : D.β < 1
  value_dimension : 1 ≤ n
  η_pos : ∀ b, 0 < D.η b
  τ_pos : ∀ t, 0 < D.τ t
  τ_distinct : ∀ t t', D.τ t = D.τ t' → t = t'
  rate_pos : ∀ l, 0 < D.rate l
  rate_distinct : ∀ l l', D.rate l = D.rate l' → l = l'
  driveInput_nonneg : 0 ≤ D.driveInput
  driveFocus_pos : 0 < D.driveFocus
  presence_nonneg : ∀ l, 0 ≤ D.presence l
  delivery_nonneg : ∀ b i, 0 ≤ D.delivery b i
  gainFloor_pos : 0 < D.gainFloor
  gainWeight_nonneg : ∀ t b, 0 ≤ D.gainWeight t b
  gainCap_nonneg : 0 ≤ D.gainCap
  primary_sensed : D.primary ⊆ D.sensed
  attention_nonneg : 0 ≤ D.attentionActivity
  output_nonneg : 0 ≤ D.outputActivity
  awareness_nonneg : 0 ≤ D.awarenessBar
  pause_pos : ∀ c, 0 < D.pause c
  activity_noise : ∀ i, ∃ j, D.loading (.inr (.inl i)) j ≠ 0
  relation_noise : ∀ i k, ∃ j, D.loading (.inl (i, k)) j ≠ 0
  value_noise : ∀ i t, ∃ b j, D.loading (.inr (.inr (.inl (i, b, t)))) j ≠ 0
  trace_noise : ∀ i l j, D.loading (.inr (.inr (.inr (i, l)))) j = 0

set_option synthInstance.maxSize 4096 in
instance [DecidableEq T] [DecidableEq Λ] : Decidable D.Admissible :=
  decidable_of_iff (D.horizons.Nodup ∧ (∀ t, t ∈ D.horizons) ∧ D.rates.Nodup ∧
    (∀ l, l ∈ D.rates) ∧ 0 < D.ν ∧ 0 < D.σ ∧ 0 < D.g ∧ D.g < 1 ∧ 0 < D.β ∧ D.β < 1 ∧ 1 ≤ n ∧
    (∀ b, 0 < D.η b) ∧ (∀ t, 0 < D.τ t) ∧ (∀ t t', D.τ t = D.τ t' → t = t') ∧
    (∀ l, 0 < D.rate l) ∧ (∀ l l', D.rate l = D.rate l' → l = l') ∧ 0 ≤ D.driveInput ∧
    0 < D.driveFocus ∧ (∀ l, 0 ≤ D.presence l) ∧ (∀ b i, 0 ≤ D.delivery b i) ∧
    0 < D.gainFloor ∧ (∀ t b, 0 ≤ D.gainWeight t b) ∧ 0 ≤ D.gainCap ∧ D.primary ⊆ D.sensed ∧
    0 ≤ D.attentionActivity ∧ 0 ≤ D.outputActivity ∧ 0 ≤ D.awarenessBar ∧
    (∀ c, 0 < D.pause c) ∧ (∀ i, ∃ j, D.loading (.inr (.inl i)) j ≠ 0) ∧
    (∀ i k, ∃ j, D.loading (.inl (i, k)) j ≠ 0) ∧
    (∀ i t, ∃ b j, D.loading (.inr (.inr (.inl (i, b, t)))) j ≠ 0) ∧
    (∀ i l j, D.loading (.inr (.inr (.inr (i, l)))) j = 0))
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
        h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
        h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩,
     fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
        h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
        h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩⟩

/-- 02.20: the start and the schedule are fit for a reference: a physical start; a nonempty schedule
of pieces of positive duration; binary focus; each input's polynomial nonnegative over its piece
(its value at the piece's start exceeds its possible travel). -/
structure WellPosed : Prop where
  start_activity : ∀ i, 0 ≤ D.start (.inr (.inl i))
  start_trace : ∀ i l, 0 ≤ D.start (.inr (.inr (.inr (i, l))))
  schedule_nonempty : D.schedule ≠ []
  dur_pos : ∀ p ∈ D.schedule, 0 < p.dur
  focus_binary : ∀ p ∈ D.schedule, ∀ i, p.focus i = 0 ∨ p.focus i = 1
  input_nonneg : ∀ p ∈ D.schedule, ∀ i,
    pabs (pderiv (p.input i)) p.dur * p.dur ≤ qeval (p.input i) 0

instance : Decidable D.WellPosed :=
  decidable_of_iff ((∀ i, 0 ≤ D.start (.inr (.inl i))) ∧
    (∀ i l, 0 ≤ D.start (.inr (.inr (.inr (i, l))))) ∧ D.schedule ≠ [] ∧
    (∀ p ∈ D.schedule, 0 < p.dur) ∧ (∀ p ∈ D.schedule, ∀ i, p.focus i = 0 ∨ p.focus i = 1) ∧
    (∀ p ∈ D.schedule, ∀ i, pabs (pderiv (p.input i)) p.dur * p.dur ≤ qeval (p.input i) 0))
    ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
     fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

end RationalMind

/-! The functions of the language, read in the reals. -/

/-- 02.12: the linear form Σᵢ cᵢ·xᵢ as a continuous linear map. -/
noncomputable def linearForm {ι : Type*} [Fintype ι] (c : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, c i • ContinuousLinearMap.proj i

theorem linearForm_apply {ι : Type*} [Fintype ι] (c : ι → ℝ) (x : ι → ℝ) :
    linearForm c x = ∑ i, c i * x i := by
  simp [linearForm, sum_apply]

/-- 02.12: a locally Lipschitz map of a finite-dimensional space is Lipschitz on every bounded part
of any set. -/
theorem lipschitzOnBalls_of_locallyLipschitz {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] {f : E → F}
    (hf : LocallyLipschitz f) (S : Set E) : LipschitzOnBalls f S := by
  intro R _
  obtain ⟨K, hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) R)
  exact ⟨K, hK.mono inter_subset_right⟩

/-- 02.12: a Lipschitz primitive has linear growth on any domain. -/
theorem primitiveGrowth_of_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) (S : Set E) : PrimitiveGrowth f S :=
  ⟨‖f 0‖ + K, add_nonneg (norm_nonneg _) K.coe_nonneg, fun z _ ↦ primitive_linear_growth hf z⟩

/-- 02.12: the nonnegative orthant has unique derivatives at each of its points. -/
theorem orthant_uniqueDiffOn (Λ : Type*) [Finite Λ] : UniqueDiffOn ℝ {r : Λ → ℝ | 0 ≤ r} := by
  have := Fintype.ofFinite Λ
  simpa only [Set.pi, Set.mem_univ, forall_const, Set.mem_Ici, Pi.le_def, Pi.zero_apply] using
    (UniqueDiffOn.pi (I := Set.univ) (fun (_ : Λ) _ ↦ uniqueDiffOn_Ici (0 : ℝ)))

/-- 02.12: a linear read of activity and value, as a continuous linear map on (x, v). -/
noncomputable def linearRead {n : ℕ} {T : Type*} [Fintype T] (a : ℝ) (w : Fin n → T → ℝ) :
    ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ (Fin n → T → ℝ) +
    ∑ b, ∑ t, w b t • ((ContinuousLinearMap.proj t).comp (ContinuousLinearMap.proj b)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin n → T → ℝ))

theorem linearRead_apply {n : ℕ} {T : Type*} [Fintype T] (a : ℝ) (w : Fin n → T → ℝ)
    (z : ℝ × (Fin n → T → ℝ)) : linearRead a w z = a * z.1 + ∑ b, ∑ t, w b t * z.2 b t := by
  simp [linearRead, sum_apply]

/-- 02.12: the [z]₊ transform. -/
noncomputable def positivePartTransform : InputTransform := oneContentDriftData.transform


namespace RationalMind

variable {N n : ℕ} {T Λ J : Type} [Fintype T] [Fintype Λ] [Fintype J]
  (D : RationalMind N n T Λ J)

/-- 02.12: a read of the language as a continuous function of the read state. -/
noncomputable def readMap (a : ℚ) (w : Fin n → T → ℚ) : C(NativeReadState n T, ℝ) :=
  ⟨fun z ↦ linearRead (a : ℝ) (fun b t ↦ (w b t : ℝ)) z.val,
    (linearRead _ _).continuous.comp continuous_subtype_val⟩

/-- 02.12, 02.20: THE ADMITTED INSTANCE OF RATIONAL DATA, with constant noise of size e times the
loading. -/
noncomputable def toInstance (hD : D.Admissible) (e : ℝ) : EquationInstance N n T Λ J where
  activity := ⟨D.ν, D.σ, D.g, by exact_mod_cast hD.ν_pos, by exact_mod_cast hD.σ_pos,
    by exact_mod_cast hD.g_pos, by exact_mod_cast hD.g_lt_one⟩
  transform := positivePartTransform
  β := D.β
  η := fun b ↦ D.η b
  τ := fun t ↦ D.τ t
  rate := fun l ↦ D.rate l
  sensed := D.sensed
  primary := D.primary
  drive := fun u q _ ↦ D.driveInput * u + D.driveFocus * q
  residue := fun r ↦ ∑ l, (D.residue l : ℝ) * r l
  presence := fun r ↦ ∑ l, (D.presence l : ℝ) * r l
  delivery := fun ub b ↦ ∑ i, (D.delivery b i.val : ℝ) * ub i
  response := fun z b ↦ ∑ b', (D.response b b' : ℝ) * z b'
  gain := fun z ↦ D.gainFloor + ∑ t, ∑ b, (D.gainWeight t b : ℝ) * min (z t b) D.gainCap
  reads := ⟨readMap D.attentionActivity D.attentionValue, readMap D.outputActivity D.outputValue,
    D.outputs, D.awarenessBar, D.attentionBar, D.actionBar⟩
  pause := fun c ↦ D.pause c
  amplitude := fun _ c j ↦ e * D.loading c j

/-- 02.20: the admitted drift of rational data (it does not depend on the noise's size). -/
noncomputable def drift (hD : D.Admissible) : MindDriftData (Fin N) n T Λ :=
  (D.toInstance hD 0).drift


omit [Fintype J] in
theorem presence_eq (hD : D.Admissible) (e : ℝ) :
    (D.toInstance hD e).presence = ⇑(linearForm fun l ↦ (D.presence l : ℝ)) := by
  funext r; rw [linearForm_apply]; rfl

omit [Fintype J] in
theorem residue_eq (hD : D.Admissible) (e : ℝ) :
    (D.toInstance hD e).residue = ⇑(linearForm fun l ↦ (D.residue l : ℝ)) := by
  funext r; rw [linearForm_apply]; rfl

/-- 02.12: the delivery as a continuous linear map of the primary inputs. -/
noncomputable def deliveryMap : ({i // i ∈ D.primary} → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun b ↦ linearForm fun i ↦ (D.delivery b i.val : ℝ)

omit [Fintype J] in
theorem delivery_eq (hD : D.Admissible) (e : ℝ) :
    (D.toInstance hD e).delivery = ⇑D.deliveryMap := by
  funext ub b
  change ∑ i, (D.delivery b i.val : ℝ) * ub i = (linearForm fun i ↦ (D.delivery b i.val : ℝ)) ub
  rw [linearForm_apply]

/-- 02.12: the response as a continuous linear map. -/
noncomputable def responseMap : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun b ↦ linearForm fun b' ↦ (D.response b b' : ℝ)

omit [Fintype J] in
theorem response_eq (hD : D.Admissible) (e : ℝ) :
    (D.toInstance hD e).response = ⇑D.responseMap := by
  funext z b
  change ∑ b', (D.response b b' : ℝ) * z b' = (linearForm fun b' ↦ (D.response b b' : ℝ)) z
  rw [linearForm_apply]

/-- 02.12: the primary restriction u ↦ u_B as a continuous linear map. -/
noncomputable def restrictMap : (Fin N → ℝ) →L[ℝ] ({i // i ∈ D.primary} → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.val

omit [Fintype J] in
theorem reward_eq (hD : D.Admissible) :
    (D.drift hD).reward = ⇑(D.deliveryMap.comp D.restrictMap) := by
  funext u b
  change (D.toInstance hD 0).delivery (fun i ↦ u i.val) b = _
  rw [delivery_eq]; rfl

omit [Fintype Λ] [Fintype J] in
theorem gain_lipschitz :
    LocallyLipschitz (fun z : T → Fin n → ℝ ↦
      (D.gainFloor : ℝ) + ∑ t, ∑ b, (D.gainWeight t b : ℝ) * min (z t b) D.gainCap) := by
  refine (LocallyLipschitz.const _).add (localLipschitz_sum fun t ↦ localLipschitz_sum fun b ↦ ?_)
  exact localLipschitz_real_mul (LocallyLipschitz.const _)
    ((((LipschitzWith.eval b).comp (LipschitzWith.eval t)).locallyLipschitz).min_const _)

omit [Fintype Λ] [Fintype J] in
theorem gain_range (hD : D.Admissible) (z : T → Fin n → ℝ) (hz : 0 ≤ z) :
    (D.gainFloor : ℝ) ≤ D.gainFloor + ∑ t, ∑ b, (D.gainWeight t b : ℝ) * min (z t b) D.gainCap ∧
    (D.gainFloor : ℝ) + ∑ t, ∑ b, (D.gainWeight t b : ℝ) * min (z t b) D.gainCap ≤
      D.gainFloor + ∑ t, ∑ b, (D.gainWeight t b : ℝ) * D.gainCap := by
  have hw (t b) : (0 : ℝ) ≤ D.gainWeight t b := by exact_mod_cast hD.gainWeight_nonneg t b
  have hc : (0 : ℝ) ≤ D.gainCap := by exact_mod_cast hD.gainCap_nonneg
  constructor
  · have : 0 ≤ ∑ t, ∑ b, (D.gainWeight t b : ℝ) * min (z t b) D.gainCap :=
      Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun b _ ↦
        mul_nonneg (hw t b) (le_min (hz t b) hc)
    linarith
  · gcongr with t _ b _
    · exact hw t b
    · exact min_le_right _ _

omit [Fintype J] in
/-- 02.12: C1 for the drift's primitives: every function of the language is regular on the
physical domains, with the drive, delivery and response of linear growth and the gain bounded. -/
theorem regular (hD : D.Admissible) : PresenceIndependentRegularity (D.drift hD) := by
  have ha : (0 : ℝ) ≤ D.driveInput := by exact_mod_cast hD.driveInput_nonneg
  have hb : (0 : ℝ) < D.driveFocus := by exact_mod_cast hD.driveFocus_pos
  refine ⟨oneContent_primitives_lipschitz.1.locallyLipschitz, fun q _ ↦ ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lipschitzOnBalls_of_locallyLipschitz
      (show ContDiff ℝ 1 (fun z : ℝ × (Fin n → T → ℝ) ↦
        (D.driveInput : ℝ) * z.1 + D.driveFocus * q) by fun_prop).locallyLipschitz _
  · change LipschitzOnBalls (D.toInstance hD 0).residue _
    rw [residue_eq]
    exact lipschitzOnBalls_of_locallyLipschitz
      (linearForm fun l ↦ (D.residue l : ℝ)).lipschitzWith.locallyLipschitz _
  · change LipschitzOnBalls (D.toInstance hD 0).presence _
    rw [presence_eq]
    exact lipschitzOnBalls_of_locallyLipschitz
      (linearForm fun l ↦ (D.presence l : ℝ)).lipschitzWith.locallyLipschitz _
  · rw [reward_eq]
    exact lipschitzOnBalls_of_locallyLipschitz
      (D.deliveryMap.comp D.restrictMap).lipschitzWith.locallyLipschitz _
  · change LocallyLipschitz (D.toInstance hD 0).response
    rw [response_eq]
    exact D.responseMap.lipschitzWith.locallyLipschitz
  · exact lipschitzOnBalls_of_locallyLipschitz D.gain_lipschitz _
  · change (0 : ℝ) ≤ (D.β : ℝ); exact_mod_cast hD.β_pos.le
  · change (D.β : ℝ) ≤ 1; exact_mod_cast hD.β_lt_one.le
  · refine ⟨D.driveInput + D.driveFocus, by positivity, fun u hu q hq v ↦ ?_⟩
    have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
    change |(D.driveInput : ℝ) * u + D.driveFocus * q| ≤ _
    rw [abs_of_nonneg (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb.le hq'.1))]
    nlinarith [norm_nonneg v]
  · rw [reward_eq]
    exact ⟨‖D.deliveryMap.comp D.restrictMap‖, norm_nonneg _, fun u _ ↦
      ((D.deliveryMap.comp D.restrictMap).le_opNorm u).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))⟩
  · change ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖(D.toInstance hD 0).response z‖ ≤ K * (1 + ‖z‖)
    rw [response_eq]
    exact ⟨‖D.responseMap‖, norm_nonneg _, fun z ↦ (D.responseMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z]) (norm_nonneg _))⟩
  · refine ⟨D.gainFloor + ∑ t, ∑ b, (D.gainWeight t b : ℝ) * D.gainCap, ?_, fun z hz ↦ ?_⟩
    · have := D.gain_range hD 0 le_rfl
      have hf : (0 : ℝ) < D.gainFloor := by exact_mod_cast hD.gainFloor_pos
      linarith
    · have h := D.gain_range hD z hz
      have hf : (0 : ℝ) < D.gainFloor := by exact_mod_cast hD.gainFloor_pos
      change |(D.gainFloor : ℝ) + ∑ t, ∑ b, (D.gainWeight t b : ℝ) * min (z t b) D.gainCap| ≤ _
      rw [abs_of_pos (by linarith)]
      exact h.2

/-- 02.12: a read of the language is Lipschitz, of linear growth, nondecreasing in activity when
its activity weight is nonnegative, and monotone in each value element. -/
theorem readMap_properties (a : ℚ) (w : Fin n → T → ℚ) (ha : 0 ≤ a) :
    LipschitzWith (‖linearRead (a : ℝ) (fun b t ↦ (w b t : ℝ))‖₊ * 1) (readMap a w) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ z, |readMap a w z| ≤ K * (1 + ‖z.val‖)) ∧
    (∀ v, Monotone (fun x : ℝ≥0 ↦ readMap a w ⟨(x, v), x.coe_nonneg⟩)) ∧
    ReadValueMonotone (readMap a w) := by
  set L := linearRead (a : ℝ) (fun b t ↦ (w b t : ℝ))
  refine ⟨L.lipschitzWith.comp (LipschitzWith.subtype_val _), ⟨‖L‖, norm_nonneg _, fun z ↦ ?_⟩,
    fun v x y hxy ↦ ?_, fun b t ↦ ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (L.le_opNorm z.val).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z.val])
      (norm_nonneg _))
  · change L (x, v) ≤ L (y, v)
    rw [linearRead_apply, linearRead_apply]
    have : (x : ℝ) ≤ y := hxy
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    dsimp only
    nlinarith
  · rcases le_total 0 (w b t) with hw | hw
    · left
      intro x v r₁ r₂ hr
      have hw' : (0 : ℝ) ≤ w b t := by exact_mod_cast hw
      simp only [readMap, ContinuousMap.coe_mk, linearRead_apply]
      refine add_le_add le_rfl (Finset.sum_le_sum fun b' _ ↦ Finset.sum_le_sum fun t' _ ↦ ?_)
      by_cases hb : b' = b
      · subst hb
        by_cases ht : t' = t
        · subst ht
          simp only [Function.update_self]
          exact mul_le_mul_of_nonneg_left hr hw'
        · simp [Function.update_of_ne, ht]
      · simp [Function.update_of_ne, hb]
    · right
      intro x v r₁ r₂ hr
      have hw' : (w b t : ℝ) ≤ 0 := by exact_mod_cast hw
      simp only [readMap, ContinuousMap.coe_mk, linearRead_apply]
      refine add_le_add le_rfl (Finset.sum_le_sum fun b' _ ↦ Finset.sum_le_sum fun t' _ ↦ ?_)
      by_cases hb : b' = b
      · subst hb
        by_cases ht : t' = t
        · subst ht
          simp only [Function.update_self]
          exact mul_le_mul_of_nonpos_left hr hw'
        · simp [Function.update_of_ne, ht]
      · simp [Function.update_of_ne, hb]

omit [Fintype J] in
/-- 02.12: the presence's derivative on the trace orthant is constant there, so Lipschitz on its
bounded parts. -/
theorem presence_derivative_lipschitz (hD : D.Admissible) :
    LipschitzOnBalls (fderivWithin ℝ (D.drift hD).presence {r | 0 ≤ r}) {r | 0 ≤ r} := by
  change LipschitzOnBalls (fderivWithin ℝ (D.toInstance hD 0).presence {r | 0 ≤ r}) _
  rw [presence_eq]
  intro R _
  refine ⟨0, LipschitzOnWith.of_dist_le_mul fun r hr s hs ↦ ?_⟩
  rw [(linearForm _).fderivWithin (orthant_uniqueDiffOn Λ r hr.1),
    (linearForm _).fderivWithin (orthant_uniqueDiffOn Λ s hs.1)]
  simp

/-- 02.12, 02.20: THE ADMISSION OF RATIONAL DATA. Every field of InstanceAdmission (C1, C2, C3 and
the declared signs and orders) holds for the instance of admissible data with noise of size e > 0.
The only hypotheses are the finite rational inequalities of `Admissible` and e > 0. -/
theorem admission (hD : D.Admissible) {e : ℝ} (he : 0 < e) :
    InstanceAdmission (D.toInstance hD e) := by
  have ha : (0 : ℝ) ≤ D.driveInput := by exact_mod_cast hD.driveInput_nonneg
  have hb : (0 : ℝ) < D.driveFocus := by exact_mod_cast hD.driveFocus_pos
  have hγ (l) : (0 : ℝ) ≤ D.presence l := by exact_mod_cast hD.presence_nonneg l
  have hκ (b i) : (0 : ℝ) ≤ D.delivery b i := by exact_mod_cast hD.delivery_nonneg b i
  have hatt := readMap_properties D.attentionActivity D.attentionValue hD.attention_nonneg
  have hout := readMap_properties D.outputActivity D.outputValue hD.output_nonneg
  have hone (L : CoordinateIndex (Fin N) n T Λ) (hL : ∃ j, D.loading L j ≠ 0) :
      (fun j ↦ e * (D.loading L j : ℝ)) ≠ 0 := by
    obtain ⟨j, hj⟩ := hL
    intro h
    have := congrFun h j
    simp only [Pi.zero_apply, mul_eq_zero, Rat.cast_eq_zero] at this
    exact this.elim he.ne' hj
  refine {
    value_dimension := hD.value_dimension
    horizon_positive := fun t ↦ by change (0 : ℝ) < (D.τ t : ℝ); exact_mod_cast hD.τ_pos t
    horizon_distinct := fun t t' h ↦ hD.τ_distinct t t' (by
      change (D.τ t : ℝ) = (D.τ t' : ℝ) at h; exact_mod_cast h)
    rate_positive := fun l ↦ by change (0 : ℝ) < (D.rate l : ℝ); exact_mod_cast hD.rate_pos l
    rate_distinct := fun l l' h ↦ hD.rate_distinct l l' (by
      change (D.rate l : ℝ) = (D.rate l' : ℝ) at h; exact_mod_cast h)
    learning_positive := fun b ↦ by change (0 : ℝ) < (D.η b : ℝ); exact_mod_cast hD.η_pos b
    binding_positive := by change (0 : ℝ) < (D.β : ℝ); exact_mod_cast hD.β_pos
    binding_lt_one := by change (D.β : ℝ) < 1; exact_mod_cast hD.β_lt_one
    awareness_nonnegative := by
      change (0 : ℝ) ≤ (D.awarenessBar : ℝ); exact_mod_cast hD.awareness_nonneg
    pause_positive := fun c ↦ by change (0 : ℝ) < (D.pause c : ℝ); exact_mod_cast hD.pause_pos c
    primary_sensed := hD.primary_sensed
    regular := D.regular hD
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz
      (show ContDiff ℝ 1 (fun z : ℝ × ℝ × (Fin n → T → ℝ) ↦
        (D.driveInput : ℝ) * z.1 + D.driveFocus * z.2.1) by fun_prop).locallyLipschitz _
    presence_differentiable := by
      rw [presence_eq]; exact (linearForm _).differentiable.differentiableOn
    presence_derivative_lipschitz := ?_
    transform_bounded_lipschitz :=
      lipschitzOnBalls_of_locallyLipschitz oneContent_primitives_lipschitz.1.locallyLipschitz _
    response_bounded_lipschitz := by
      rw [response_eq]
      exact lipschitzOnBalls_of_locallyLipschitz D.responseMap.lipschitzWith.locallyLipschitz _
    attention_bounded_lipschitz := fun _ _ ↦ ⟨_, hatt.1.lipschitzOnWith⟩
    output_bounded_lipschitz := fun _ _ ↦ ⟨_, hout.1.lipschitzOnWith⟩
    transform_growth := primitiveGrowth_of_lipschitz oneContent_primitives_lipschitz.1 _
    residue_growth := by
      rw [residue_eq]
      exact primitiveGrowth_of_lipschitz (linearForm fun l ↦ (D.residue l : ℝ)).lipschitzWith _
    presence_growth := by
      rw [presence_eq]
      exact primitiveGrowth_of_lipschitz (linearForm fun l ↦ (D.presence l : ℝ)).lipschitzWith _
    delivery_lipschitz := by
      rw [delivery_eq]
      exact lipschitzOnBalls_of_locallyLipschitz D.deliveryMap.lipschitzWith.locallyLipschitz _
    delivery_growth := by
      rw [delivery_eq]; exact primitiveGrowth_of_lipschitz D.deliveryMap.lipschitzWith _
    attention_lipschitz := hatt.1.locallyLipschitz
    output_lipschitz := hout.1.locallyLipschitz
    attention_growth := hatt.2.1
    output_growth := hout.2.1
    drive_nonnegative := fun u hu q hq v ↦ by
      have : 0 ≤ q := by rcases hq with rfl | rfl <;> norm_num
      change 0 ≤ (D.driveInput : ℝ) * u + D.driveFocus * q
      positivity
    drive_input_monotone := fun q _ v x _ y _ hxy ↦ by
      change (D.driveInput : ℝ) * x + D.driveFocus * q ≤ D.driveInput * y + D.driveFocus * q
      nlinarith
    drive_attended := fun u _ v ↦ by
      change (D.driveInput : ℝ) * u + D.driveFocus * 0 < D.driveInput * u + D.driveFocus * 1
      linarith
    drive_magnitude_monotone := fun _ _ _ _ _ _ _ ↦ le_rfl
    drive_magnitude_bounded := fun u _ q _ v b t ↦ ⟨|(D.driveInput : ℝ) * u + D.driveFocus * q|,
      fun _ ↦ le_rfl⟩
    drive_zero := fun v ↦ by
      change (D.driveInput : ℝ) * 0 + D.driveFocus * 0 = 0
      ring
    presence_nonnegative := fun r hr ↦
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (hγ l) (hr l)
    presence_monotone := fun r _ s _ hrs ↦
      Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hrs l) (hγ l)
    presence_zero := by simp [toInstance]
    gain_positive := fun z hz ↦ by
      have := D.gain_range hD z hz
      have hf : (0 : ℝ) < D.gainFloor := by exact_mod_cast hD.gainFloor_pos
      exact hf.trans_le this.1
    gain_monotone := fun z _ z' _ hzz ↦ by
      change (D.gainFloor : ℝ) + ∑ t, ∑ b, (D.gainWeight t b : ℝ) * min (z t b) D.gainCap ≤
        D.gainFloor + ∑ t, ∑ b, (D.gainWeight t b : ℝ) * min (z' t b) D.gainCap
      gcongr with t _ b _
      · exact_mod_cast hD.gainWeight_nonneg t b
      · exact hzz t b
    delivery_nonnegative := fun u hu b ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hκ b i.val) (hu i)
    delivery_zero := by
      funext b
      change ∑ i, (D.delivery b i.val : ℝ) * (0 : {i // i ∈ D.primary} → ℝ) i = 0
      simp
    response_zero := by funext b; simp [toInstance]
    response_monotone := ?_
    attention_activity_monotone := hatt.2.2.1
    attention_value_monotone := hatt.2.2.2
    output_activity_monotone := hout.2.2.1
    output_value_monotone := hout.2.2.2
    amplitude_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
    amplitude_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
    activity_amplitude_bounded := ⟨∑ i, ‖fun j ↦ e * (D.loading (.inr (.inl i)) j : ℝ)‖,
      fun _ _ i ↦ Finset.single_le_sum
        (f := fun i ↦ ‖fun j ↦ e * (D.loading (.inr (.inl i)) j : ℝ)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)⟩
    activity_noise_present := fun _ _ i ↦ hone _ (hD.activity_noise i)
    relation_noise_present := fun _ _ i k ↦ hone _ (hD.relation_noise i k)
    value_noise_present := fun _ _ i t h ↦ by
      obtain ⟨b, j, hj⟩ := hD.value_noise i t
      have := congrFun (congrFun h b) j
      simp only [toInstance, Pi.zero_apply, mul_eq_zero, Rat.cast_eq_zero] at this
      exact this.elim he.ne' hj
    trace_noise_zero := fun _ i l j ↦ by simp [toInstance, hD.trace_noise i l j] }
  · exact D.presence_derivative_lipschitz hD
  · intro b j
    rcases le_total 0 (D.response b j) with hw | hw
    · left
      intro v r₁ r₂ hr
      change ∑ b', (D.response b b' : ℝ) * Function.update v j r₁ b' ≤
        ∑ b', (D.response b b' : ℝ) * Function.update v j r₂ b'
      refine Finset.sum_le_sum fun b' _ ↦ ?_
      by_cases h : b' = j
      · subst h; simp only [Function.update_self]
        exact mul_le_mul_of_nonneg_left hr (by exact_mod_cast hw)
      · simp [Function.update_of_ne h]
    · right
      intro v r₁ r₂ hr
      change ∑ b', (D.response b b' : ℝ) * Function.update v j r₂ b' ≤
        ∑ b', (D.response b b' : ℝ) * Function.update v j r₁ b'
      refine Finset.sum_le_sum fun b' _ ↦ ?_
      by_cases h : b' = j
      · subst h; simp only [Function.update_self]
        exact mul_le_mul_of_nonpos_left hr (by exact_mod_cast hw)
      · simp [Function.update_of_ne h]

omit [Fintype J] in
/-- 02.12: on the physical trace domain the presence derivative is the presence weight. -/
theorem presenceDerivative_eq (hD : D.Admissible) (r : Λ → ℝ) (hr : 0 ≤ r) (l : Λ) :
    (D.drift hD).presenceDerivative r l = D.presence l := by
  change canonicalPresenceGradient (D.toInstance hD 0).presence r l = _
  rw [presence_eq]
  unfold canonicalPresenceGradient
  rw [(linearForm _).fderivWithin (orthant_uniqueDiffOn Λ r hr), linearForm_apply]
  simp [Pi.single_apply]

end RationalMind

/-! The drift as expressions in the state, input and focus. -/

namespace RationalMind

open RExpr

variable {N n : ℕ} {T Λ J : Type}

/-- 02.20: the variables of the drift's expressions: the state's coordinates, then each content's
input and each content's focus. -/
abbrev Var (N n : ℕ) (T Λ : Type) := CoordinateIndex (Fin N) n T Λ ⊕ (Fin N ⊕ Fin N)

/-- 02.20: activity x_i. -/
def actE (i : Fin N) : RExpr (Var N n T Λ) := var (.inl (.inr (.inl i)))
/-- 02.20: relation W_ij. -/
def relE (i j : Fin N) : RExpr (Var N n T Λ) := var (.inl (.inl (i, j)))
/-- 02.20: value v_i(t)_b. -/
def valE (i : Fin N) (b : Fin n) (t : T) : RExpr (Var N n T Λ) :=
  var (.inl (.inr (.inr (.inl (i, b, t)))))
/-- 02.20: trace r_i(l). -/
def trE (i : Fin N) (l : Λ) : RExpr (Var N n T Λ) := var (.inl (.inr (.inr (.inr (i, l)))))
/-- 02.20: input u_i. -/
def inpE (i : Fin N) : RExpr (Var N n T Λ) := var (.inr (.inl i))
/-- 02.20: focus q_i. -/
def focE (i : Fin N) : RExpr (Var N n T Λ) := var (.inr (.inr i))

/-- 02.20: the prediction Σ_l W_il x_l. -/
def predictionE (i : Fin N) : RExpr (Var N n T Λ) :=
  sumL (List.finRange N) fun l ↦ mul (relE i l) (actE l)

variable (D : RationalMind N n T Λ J)

/-- 02.20: the drive a·u_i + b·q_i. -/
def driveE (i : Fin N) : RExpr (Var N n T Λ) :=
  add (smul D.driveInput (inpE i)) (smul D.driveFocus (focE i))
/-- 02.20: the residue Σ_l ϱ_l r_i(l). -/
def residueE (i : Fin N) : RExpr (Var N n T Λ) :=
  sumL D.rates fun l ↦ smul (D.residue l) (trE i l)
/-- 02.20: the presence c(r_j) = Σ_l γ_l r_j(l). -/
def presenceE (j : Fin N) : RExpr (Var N n T Λ) :=
  sumL D.rates fun l ↦ smul (D.presence l) (trE j l)
/-- 02.20: the presence's rate of change along D4, Σ_l γ_l λ_l (x_j − r_j(l)). -/
def presenceRateE (j : Fin N) : RExpr (Var N n T Λ) :=
  sumL D.rates fun l ↦ smul (D.presence l * D.rate l) (sub (actE j) (trE j l))
/-- 02.20: the transformed input ψ(I_i) = [D + R + Σ W x]₊. -/
def transformedE (i : Fin N) : RExpr (Var N n T Λ) :=
  pos (add (add (D.driveE i) (D.residueE i)) (predictionE i))
/-- 02.20: the pool σ + Σ_j ψ(I_j). -/
def poolE : RExpr (Var N n T Λ) := add (const D.σ) (sumL (List.finRange N) D.transformedE)
/-- 02.20: the normalized target [ψ(I_i)/P − g]₊. -/
def targetE (i : Fin N) : RExpr (Var N n T Λ) :=
  pos (sub (mul (D.transformedE i) (inv D.poolE)) (const D.g))
/-- 02.20: the delivery from the primary channels, element b. -/
def rewardE (b : Fin n) : RExpr (Var N n T Λ) :=
  sumL (List.finRange N) fun i ↦ smul (if i ∈ D.primary then D.delivery b i else 0) (inpE i)
/-- 02.20: the value surprise δ(t)_b. -/
def residualE (t : T) (b : Fin n) : RExpr (Var N n T Λ) :=
  add (D.rewardE b) (sumL (List.finRange N) fun j ↦
    mul (sub (D.presenceRateE j) (smul (D.τ t)⁻¹ (D.presenceE j))) (valE j b t))
/-- 02.20: the write gain M(|δ|). -/
def gainE : RExpr (Var N n T Λ) :=
  add (const D.gainFloor) (sumL D.horizons fun t ↦ sumL (List.finRange n) fun b ↦
    smul (D.gainWeight t b) (minC (abs (D.residualE t b)) D.gainCap))

/-- 02.20: THE DRIFT AS EXPRESSIONS, one per coordinate: II's two writers times the gain, I's
relaxation to the normalized target, III's presence-gated response, D4's traces. -/
def driftE : CoordinateIndex (Fin N) n T Λ → RExpr (Var N n T Λ)
  | .inl (i, j) => mul
      (add (smul (1 - D.β) (mul (D.presenceE j) (sub (D.driveE i) (predictionE i))))
      (smul D.β (mul (actE i) (sub (D.presenceE j) (relE i j))))) D.gainE
  | .inr (.inl i) => smul D.ν (sub (D.targetE i) (actE i))
  | .inr (.inr (.inl (i, b, t))) => mul (smul (D.η b) (D.presenceE i))
      (sumL (List.finRange n) fun b' ↦ smul (D.response b b') (D.residualE t b'))
  | .inr (.inr (.inr (i, l))) => smul (D.rate l) (sub (actE i) (trE i l))

/-- 02.20: every state coordinate, listed. -/
def stateVars : List (CoordinateIndex (Fin N) n T Λ) :=
  ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ .inl (i, j)) ++
  ((List.finRange N).map fun i ↦ .inr (.inl i)) ++
  ((List.finRange N).flatMap fun i ↦ (List.finRange n).flatMap fun b ↦
    D.horizons.map fun t ↦ .inr (.inr (.inl (i, b, t)))) ++
  ((List.finRange N).flatMap fun i ↦ D.rates.map fun l ↦ .inr (.inr (.inr (i, l))))

/-- 02.20: every input and focus variable, listed. -/
def paramVars : List (Fin N ⊕ Fin N) :=
  (List.finRange N).map Sum.inl ++ (List.finRange N).map Sum.inr

theorem mem_stateVars
    (hD : D.Admissible) (c : CoordinateIndex (Fin N) n T Λ) : c ∈ D.stateVars := by
  rcases c with ⟨i, j⟩ | i | ⟨i, b, t⟩ | ⟨i, l⟩ <;>
    simp [stateVars, hD.horizons_complete, hD.rates_complete]

theorem mem_paramVars (v : Fin N ⊕ Fin N) : v ∈ (paramVars : List (Fin N ⊕ Fin N)) := by
  rcases v with i | i <;> simp [paramVars]

variable [Fintype T] [Fintype Λ] [Fintype J]

section Eval

variable (hD : D.Admissible) (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)

theorem listSum_finRange {m : ℕ} (f : Fin m → ℝ) : ((List.finRange m).map f).sum = ∑ i, f i :=
  (Fin.sum_univ_def f).symm

omit [Fintype J] in
theorem eval_presenceE (j : Fin N) :
    (D.presenceE j).eval (Sum.elim s (Sum.elim u q)) = (D.drift hD).presence (mindTrace s j) := by
  simp only [presenceE, eval_sumL, eval, smul, trE, Sum.elim_inl]
  rw [list_sum_eq_sum hD.rates_nodup hD.rates_complete]
  rfl

omit [Fintype J] in
theorem eval_residueE (i : Fin N) :
    (D.residueE i).eval (Sum.elim s (Sum.elim u q)) = (D.drift hD).residue (mindTrace s i) := by
  simp only [residueE, eval_sumL, eval, smul, trE, Sum.elim_inl]
  rw [list_sum_eq_sum hD.rates_nodup hD.rates_complete]
  rfl


omit [Fintype T] [Fintype Λ] in
theorem eval_predictionE (i : Fin N) :
    (predictionE i : RExpr (Var N n T Λ)).eval (Sum.elim s (Sum.elim u q)) =
      ∑ l, mindRelation s i l * mindActivity s l := by
  simp only [predictionE, eval_sumL, eval, relE, actE, Sum.elim_inl]
  rw [listSum_finRange]
  rfl

omit [Fintype J] in
theorem eval_presenceRateE (hs : ∀ i l, 0 ≤ mindTrace s i l) (j : Fin N) :
    (D.presenceRateE j).eval (Sum.elim s (Sum.elim u q)) =
      assembledPresenceRate (D.drift hD) s j := by
  simp only [presenceRateE, eval_sumL, eval, smul, eval_sub, trE, actE, Sum.elim_inl]
  rw [list_sum_eq_sum hD.rates_nodup hD.rates_complete]
  unfold assembledPresenceRate
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [D.presenceDerivative_eq hD _ (hs j) l]
  push_cast
  change _ = _ * (D.rate l : ℝ) * _
  rfl

omit [Fintype J] in
theorem eval_transformedE (i : Fin N) :
    (D.transformedE i).eval (Sum.elim s (Sum.elim u q)) = assembledInputs (D.drift hD) u q s i := by
  simp only [transformedE, eval, D.eval_residueE hD, eval_predictionE]
  rfl

omit [Fintype J] in
theorem eval_targetE (i : Fin N) :
    (D.targetE i).eval (Sum.elim s (Sum.elim u q)) =
      normalizedTarget (D.drift hD).activity.σ (D.drift hD).activity.g
        (assembledInputs (D.drift hD) u q s) i := by
  simp only [targetE, poolE, eval, eval_sub, eval_sumL, D.eval_transformedE hD]
  rw [listSum_finRange]
  unfold normalizedTarget pool
  rw [div_eq_mul_inv]
  rfl

omit [Fintype J] in
theorem eval_rewardE (b : Fin n) :
    (D.rewardE b).eval (Sum.elim s (Sum.elim u q)) = (D.drift hD).reward u b := by
  simp only [rewardE, eval_sumL, eval, smul, inpE, Sum.elim_inr, Sum.elim_inl]
  rw [listSum_finRange]
  change _ = ∑ i : {i // i ∈ D.primary}, (D.delivery b i.val : ℝ) * u i.val
  rw [Finset.sum_coe_sort D.primary (fun i ↦ (D.delivery b i : ℝ) * u i)]
  have h (i : Fin N) : ((if i ∈ D.primary then D.delivery b i else 0 : ℚ) : ℝ) * u i =
      if i ∈ D.primary then (D.delivery b i : ℝ) * u i else 0 := by
    split_ifs <;> simp
  simp only [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

omit [Fintype J] in
theorem eval_residualE (hs : ∀ i l, 0 ≤ mindTrace s i l) (t : T) (b : Fin n) :
    (D.residualE t b).eval (Sum.elim s (Sum.elim u q)) =
      assembledResidual (D.drift hD) u s t b := by
  simp only [residualE, eval, eval_sumL, eval_sub, smul, valE, Sum.elim_inl, D.eval_rewardE hD,
      D.eval_presenceRateE hD u q s hs, D.eval_presenceE hD]
  rw [listSum_finRange]
  unfold assembledResidual
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  change _ = (_ - _ / (D.τ t : ℝ)) * _
  rw [div_eq_inv_mul]
  rfl

omit [Fintype J] in
theorem eval_gainE (hs : ∀ i l, 0 ≤ mindTrace s i l) :
    D.gainE.eval (Sum.elim s (Sum.elim u q)) =
      (D.drift hD).gain (fun t b ↦ |assembledResidual (D.drift hD) u s t b|) := by
  simp only [gainE, eval, eval_sumL, smul, eval_minC, D.eval_residualE hD u q s hs]
  rw [list_sum_eq_sum hD.horizons_nodup hD.horizons_complete]
  simp only [listSum_finRange]
  rfl

omit [Fintype J] in
/-- 02.20: THE REPRESENTATION. On every state whose traces are nonnegative, each coordinate of the
admitted drift of rational data equals its expression read at the input, focus and state. -/
theorem drift_eval (hs : ∀ i l, 0 ≤ mindTrace s i l) (c : CoordinateIndex (Fin N) n T Λ) :
    assembledDrift (D.drift hD) u q s c = (D.driftE c).eval (Sum.elim s (Sum.elim u q)) := by
  have hβ : (D.drift hD).β = D.β := rfl
  rcases c with ⟨i, j⟩ | i | ⟨i, b, t⟩ | ⟨i, l⟩
  · have hdr : (D.driveE i).eval (Sum.elim s (Sum.elim u q)) =
        (D.drift hD).drive (u i) (q i) (mindValue s i) := rfl
    simp only [driftE, eval, smul, eval_sub, D.eval_presenceE hD, hdr,
      eval_predictionE, D.eval_gainE hD u q s hs, actE, relE, Sum.elim_inl]
    simp only [assembledDrift, Sum.elim_inl, hβ]
    push_cast
    unfold mindActivity mindRelation
    ring
  · simp only [driftE, eval, smul, eval_sub, D.eval_targetE hD, actE, Sum.elim_inl]
    simp only [assembledDrift, Sum.elim_inl, Sum.elim_inr]
    rfl
  · simp only [driftE, eval, smul, eval_sumL, D.eval_presenceE hD, D.eval_residualE hD u q s hs]
    rw [listSum_finRange]
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
    have h1 : (D.drift hD).η b = D.η b := rfl
    have h2 : (D.drift hD).response (assembledResidual (D.drift hD) u s t) b =
        ∑ b', (D.response b b' : ℝ) * assembledResidual (D.drift hD) u s t b' := rfl
    rw [h1, h2]
    ring
  · simp only [driftE, eval, smul, eval_sub, actE, trE, Sum.elim_inl]
    rfl

end Eval

end RationalMind

end MindFormal
