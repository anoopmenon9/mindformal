import MindFormal.Run.GroupsWorld.OfferConditional
import MindFormal.Run.GroupsWorld.InheritedProcess
import MindFormal.Run.GroupsWorld.ConditionalJoint
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! Records of an already given original-ground continuation. This layer
uses only its actual continuous adapted paths and progressive receipts.
It imposes no bounds on unused counterfactual receipt histories and no
solver loading regularity. Native equation qualification is separate. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

structure ObservedContinuation (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (A : Type*) [Fintype A] (N n : A → ℕ) (V Λ : A → Type*)
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] (J : Type*) where
  member : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J
  pause_positive : ∀ a c, 0 < (member a).pause c
  release : (a : A) → Ω → Bool → ℝ≥0
  release_measurable : ∀ a, Measurable[ℱ 0] (release a)
  pulseRemaining : (a : A) → Ω → Fin (N a) → ℝ≥0
  pulse_measurable : ∀ a, Measurable[ℱ 0] (pulseRemaining a)
  path : (a : A) → ℝ≥0 → Ω → MindState (Fin (N a)) (n a) (V a) (Λ a)
  adapted : ∀ a, StronglyAdapted ℱ (path a)
  continuous : ∀ a ω, Continuous fun t ↦ path a t ω
  physical : ∀ᵐ ω ∂μ, ∀ a t, PhysicalMindState (path a t ω)
  push : (a : A) → ℝ≥0 → Ω → MindState (Fin (N a)) (n a) (V a) (Λ a)
  push_adapted : ∀ a, StronglyAdapted ℱ (push a)
  push_continuous : ∀ a ω, Continuous fun t ↦ push a t ω
  input : ℝ≥0 → Ω → GroupInput A N
  input_progressive : Progressive ℱ input
  input_locallyBounded : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ U : ℝ, ∀ t ≤ H, ‖input t ω‖ ≤ U
  input_nonnegative : ∀ t ω, 0 ≤ input t ω
  input_sensed : ∀ t ω a i, i ∉ (member a).sensed → input t ω a i = 0

namespace ObservedContinuation
variable (r : ObservedContinuation μ ℱ A N n V Λ J)

def records (H : ℝ≥0) (ω : Ω) (a : A) : ClockHistories (N a) :=
  carriedProcRecords (r.member a).reads (r.member a).pause (r.pause_positive a)
    (r.release a) (r.continuous a) H ω

theorem records_prefix {S T : ℝ≥0} (hST : S ≤ T) (ω : Ω) (a : A) :
    r.records S ω a = cutClocks S (r.records T ω a) :=
  carriedProcRecords_prefix _ _ _ (r.release a) (r.continuous a)
    (r.continuous a) hST ω (fun _ _ ↦ rfl)

theorem measurable_records (H : ℝ≥0) : Measurable[ℱ H] (r.records H) := by
  have hm : ∀ a c, Measurable[ℱ H] fun ω ↦ r.records H ω a c := fun a c ↦
    (measurable_carriedProcRecord (r.member a).reads (r.member a).pause
      (r.pause_positive a) (r.release a) (r.release_measurable a)
      (r.adapted a) (r.continuous a) H c).subtype_mk
  let : MeasurableSpace Ω := ℱ H
  exact Measurable.of_eval fun a ↦ Measurable.of_eval (hm a)

def pathCode (ω : Ω) : NativePathSpace A N n V Λ :=
  fun a ↦ GroupsWorld.pathCode (r.path a) (r.continuous a) ω

def pushCode (ω : Ω) : NativePathSpace A N n V Λ :=
  fun a ↦ GroupsWorld.pathCode (r.push a) (r.push_continuous a) ω

theorem measurable_pathCode : Measurable r.pathCode :=
  Measurable.of_eval fun a ↦ GroupsWorld.measurable_pathCode (r.adapted a) (r.continuous a)

theorem measurable_pushCode : Measurable r.pushCode :=
  Measurable.of_eval fun a ↦ GroupsWorld.measurable_pathCode
    (r.push_adapted a) (r.push_continuous a)

def windowCode (ω : Ω) : NativeWindowCode A N :=
  fun k a c ↦ (r.records k ω a c).val.val

theorem measurable_windowCode : Measurable r.windowCode := by
  apply Measurable.of_eval
  intro k
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro c
  apply Measurable.of_eval
  intro j
  have hf : Measurable fun h : GroupClockHistories A N ↦ (h a c).val.val j :=
    (measurable_pi_apply j).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply c).comp
        (measurable_pi_apply a))))
  exact hf.comp ((r.measurable_records k).mono (ℱ.le _) le_rfl)

structure InputCoding where
  bits : Ω → (ℕ → Bool)
  decode : ℝ≥0 × (ℕ → Bool) → GroupInput A N
  measurable_bits : Measurable bits
  measurable_decode : Measurable decode
  identifies : ∀ t ω, r.input t ω = decode (t, bits ω)

theorem exists_inputCoding : Nonempty r.InputCoding := by
  obtain ⟨bits, decode, hb, hd, he⟩ := rawInput_nat_code
    (measurable_progressive_joint r.input_progressive)
  exact ⟨⟨bits, decode, hb, hd, he⟩⟩

theorem windowPrefix_identifies (t : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (j : ℕ) :
    windowPrefix t (r.windowCode ω) a c j = (r.records t ω a c).val.val j := by
  have h := congrArg (fun h : ClockHistories (N a) ↦ (h c).val.val j)
    (r.records_prefix (Nat.le_ceil t) ω a)
  exact h.symm

variable {Mark : Type*} [MeasurableSpace Mark]

def offerCode (c : r.InputCoding) (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0)
    (marks : Ω → Mark) (ω : Ω) : OfferCode A N n V Λ Mark :=
  ((r.pathCode ω, r.pushCode ω), ((r.windowCode ω, c.bits ω), ((entry ω, exit ω), marks ω)))

theorem measurable_offerCode (c : r.InputCoding) {entry : Ω → ℝ≥0}
    {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (ha : Measurable entry) (hb : Measurable exit) (hm : Measurable marks) :
    Measurable (r.offerCode c entry exit marks) :=
  (r.measurable_pathCode.prodMk r.measurable_pushCode).prodMk
    ((r.measurable_windowCode.prodMk c.measurable_bits).prodMk ((ha.prodMk hb).prodMk hm))

def offerRecord (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool) (ω : Ω) : OfferRecord A N n V Λ Mark :=
  ((offerDuration (entry ω) (exit ω),
    (fun a ↦ offerPath (entry ω) (exit ω) (r.pathCode ω a),
      fun a ↦ offerIncrement (entry ω) (exit ω) (r.pushCode ω a))),
    (fun w ↦ r.input (offerTime (entry ω) (exit ω) w) ω,
      (fun k a c j ↦ encounterSlot (entry ω) (exit ω) entryBefore deadlineClosed
        ((r.records (offerTime (entry ω) (exit ω) k) ω a c).val.val j), marks ω)))

omit [MeasurableSpace Mark] in
theorem decodeOffer_identifies (c : r.InputCoding) (entry : Ω → ℝ≥0)
    (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark) (entryBefore deadlineClosed : Bool) :
    decodeOffer c.decode entryBefore deadlineClosed ∘ r.offerCode c entry exit marks =
      r.offerRecord entry exit marks entryBefore deadlineClosed := by
  funext ω
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact funext fun w ↦ (c.identifies _ ω).symm
    · apply Prod.ext
      · funext k a d j
        change encounterSlot _ _ _ _ (windowPrefix _ (r.windowCode ω) a d j) = _
        rw [r.windowPrefix_identifies]
        rfl
      · rfl

theorem measurable_offerRecord {entry : Ω → ℝ≥0} {exit : Ω → WithTop ℝ≥0}
    {marks : Ω → Mark} (ha : Measurable entry) (hb : Measurable exit)
    (hm : Measurable marks) (entryBefore deadlineClosed : Bool) :
    Measurable (r.offerRecord entry exit marks entryBefore deadlineClosed) := by
  let c := Classical.choice r.exists_inputCoding
  rw [← r.decodeOffer_identifies c entry exit marks entryBefore deadlineClosed]
  exact (measurable_decodeOffer c.measurable_decode _ _).comp
    (r.measurable_offerCode c ha hb hm)

variable [IsProbabilityMeasure μ] {X : Type*} [MeasurableSpace X]
  [StandardBorelSpace Mark] [Nonempty Mark]

def offerKernel (c : r.InputCoding) (enter : Ω → X) (entry : Ω → ℝ≥0)
    (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark) (entryBefore deadlineClosed : Bool) :
    Kernel X (OfferRecord A N n V Λ Mark) :=
  recordKernel μ enter (r.offerCode c entry exit marks)
    (decodeOffer c.decode entryBefore deadlineClosed)

theorem offerKernel_probability (c : r.InputCoding) (enter : Ω → X)
    (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool) :
    IsMarkovKernel (r.offerKernel c enter entry exit marks entryBefore deadlineClosed) :=
  recordKernel_probability μ _ _ (measurable_decodeOffer c.measurable_decode _ _)

theorem offerKernel_jointlaw (c : r.InputCoding) {enter : Ω → X} {entry : Ω → ℝ≥0}
    {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark} (he : Measurable enter)
    (ha : Measurable entry) (hb : Measurable exit) (hm : Measurable marks)
    (entryBefore deadlineClosed : Bool) :
    (μ.map enter) ⊗ₘ r.offerKernel c enter entry exit marks entryBefore deadlineClosed =
      μ.map (fun ω ↦ (enter ω, r.offerRecord entry exit marks entryBefore deadlineClosed ω)) := by
  have h := recordKernel_jointlaw (μ := μ) he (r.measurable_offerCode c ha hb hm)
    (measurable_decodeOffer c.measurable_decode entryBefore deadlineClosed)
  have hid := r.decodeOffer_identifies c entry exit marks entryBefore deadlineClosed
  have heq : (fun ω ↦ (enter ω, decodeOffer c.decode entryBefore deadlineClosed
      (r.offerCode c entry exit marks ω))) =
      fun ω ↦ (enter ω, r.offerRecord entry exit marks entryBefore deadlineClosed ω) :=
    funext fun ω ↦ congrArg (fun z ↦ (enter ω, z)) (congrFun hid ω)
  rw [heq] at h
  exact h

theorem offerKernel_conditional_read (c : r.InputCoding) {enter : Ω → X}
    {entry : Ω → ℝ≥0} {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (he : Measurable enter) (ha : Measurable entry) (hb : Measurable exit)
    (hm : Measurable marks) (entryBefore deadlineClosed : Bool)
    (f : OfferRecord A N n V Λ Mark → ℝ) (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (r.offerRecord entry exit marks
      entryBefore deadlineClosed ω)) μ) :
    μ[fun ω ↦ f (r.offerRecord entry exit marks entryBefore deadlineClosed ω) |
      MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ z, f z ∂r.offerKernel c enter entry exit marks
        entryBefore deadlineClosed (enter ω) := by
  have hid := r.decodeOffer_identifies c entry exit marks entryBefore deadlineClosed
  have heq : (fun ω ↦ f (r.offerRecord entry exit marks entryBefore deadlineClosed ω)) =
      fun ω ↦ f (decodeOffer c.decode entryBefore deadlineClosed
        (r.offerCode c entry exit marks ω)) := congrArg (fun g ↦ f ∘ g) hid.symm
  rw [heq]
  exact recordKernel_conditional_read μ enter (r.offerCode c entry exit marks) he
    (r.measurable_offerCode c ha hb hm)
    (measurable_decodeOffer c.measurable_decode _ _) f hf (heq ▸ hi)

end ObservedContinuation
end
end MindFormal.GroupsWorld
