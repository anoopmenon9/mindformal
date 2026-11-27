import MindFormal.Run.GroupsWorld.NativeRegulator
import MindFormal.Run.GroupsWorld.WindowCode
import MindFormal.Run.GroupsWorld.ConditionalImage
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The actual native encounter is a measurable image of a standard Borel
code. Its raw receipt coordinate keeps every point value. Auxiliary bits
are pushed out; the conditioning variable is supplied independently. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

abbrev OfferCode (A : Type*) (N n : A → ℕ) (V Λ : A → Type*) (Mark : Type*) :=
  (NativePathSpace A N n V Λ × NativePathSpace A N n V Λ) ×
    ((NativeWindowCode A N × (ℕ → Bool)) × ((ℝ≥0 × WithTop ℝ≥0) × Mark))

abbrev OfferRecord (A : Type*) (N n : A → ℕ) (V Λ : A → Type*) (Mark : Type*) :=
  (WithTop ℝ≥0 × (NativePathSpace A N n V Λ × NativePathSpace A N n V Λ)) ×
    ((ℝ≥0 → GroupInput A N) × (NativeWindowCode A N × Mark))

variable {A : Type*} [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {Mark : Type*} [MeasurableSpace Mark]

def decodeOffer (input : ℝ≥0 × (ℕ → Bool) → GroupInput A N)
    (entryBefore deadlineClosed : Bool) (p : OfferCode A N n V Λ Mark) :
    OfferRecord A N n V Λ Mark :=
  ((offerDuration p.2.2.1.1 p.2.2.1.2,
    (fun a ↦ offerPath p.2.2.1.1 p.2.2.1.2 (p.1.1 a),
      fun a ↦ offerIncrement p.2.2.1.1 p.2.2.1.2 (p.1.2 a))),
    (fun w ↦ input (offerTime p.2.2.1.1 p.2.2.1.2 w, p.2.1.2),
      (encounterWindows p.2.2.1.1 p.2.2.1.2 entryBefore deadlineClosed p.2.1.1, p.2.2.2)))

omit [Fintype A] in
theorem measurable_decodeOffer {input : ℝ≥0 × (ℕ → Bool) → GroupInput A N}
    (hi : Measurable input) (entryBefore deadlineClosed : Bool) :
    Measurable (decodeOffer (n := n) (V := V) (Λ := Λ) (Mark := Mark)
      input entryBefore deadlineClosed) := by
  have hp : Measurable fun p : OfferCode A N n V Λ Mark ↦ p.2.2.1 :=
    measurable_snd.snd.fst
  have hs : Measurable fun p : OfferCode A N n V Λ Mark ↦
      fun a ↦ offerPath p.2.2.1.1 p.2.2.1.2 (p.1.1 a) :=
    Measurable.of_eval fun a ↦ measurable_offerPath.comp
      (hp.prodMk ((measurable_pi_apply a).comp measurable_fst.fst))
  have hL : Measurable fun p : OfferCode A N n V Λ Mark ↦
      fun a ↦ offerIncrement p.2.2.1.1 p.2.2.1.2 (p.1.2 a) :=
    Measurable.of_eval fun a ↦ measurable_offerIncrement.comp
      (hp.prodMk ((measurable_pi_apply a).comp measurable_fst.snd))
  have hu : Measurable fun p : OfferCode A N n V Λ Mark ↦
      fun w ↦ input (offerTime p.2.2.1.1 p.2.2.1.2 w, p.2.1.2) :=
    Measurable.of_eval fun _ ↦ hi.comp
      ((measurable_offerTime.comp (hp.prodMk measurable_const)).prodMk
        measurable_snd.fst.snd)
  exact ((measurable_offerDuration.comp hp).prodMk (hs.prodMk hL)).prodMk
    (hu.prodMk (((measurable_encounterWindows entryBefore deadlineClosed).comp
      (hp.prodMk measurable_snd.fst.fst)).prodMk measurable_snd.snd.snd))

namespace PrimitiveGroup.NativeContinuation
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {G : PrimitiveGroup μ ℱ A N n V Λ J}
  {hB : BrownianFiltration μ ℱ B}

def offerCode (r : NativeContinuation G hB) (L : r.Regulator) (c : r.InputCoding)
    (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (ω : Ω) : OfferCode A N n V Λ Mark :=
  ((r.pathCode ω, L.pathCode ω), ((r.windowCode ω, c.bits ω), ((entry ω, exit ω), marks ω)))

theorem measurable_offerCode (r : NativeContinuation G hB) (L : r.Regulator)
    (c : r.InputCoding) {entry : Ω → ℝ≥0} {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (ha : Measurable entry) (hb : Measurable exit) (hm : Measurable marks) :
    Measurable (r.offerCode L c entry exit marks) :=
  (r.measurable_pathCode.prodMk L.measurable_pathCode).prodMk
    ((r.measurable_windowCode.prodMk c.measurable_bits).prodMk ((ha.prodMk hb).prodMk hm))

def offerRecord (r : NativeContinuation G hB) (L : r.Regulator)
    (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool) (ω : Ω) : OfferRecord A N n V Λ Mark :=
  ((offerDuration (entry ω) (exit ω),
    (fun a ↦ offerPath (entry ω) (exit ω) (r.pathCode ω a),
      fun a ↦ offerIncrement (entry ω) (exit ω) (L.pathCode ω a))),
    (fun w ↦ r.rawInput (offerTime (entry ω) (exit ω) w) ω,
      (fun k a c j ↦ encounterSlot (entry ω) (exit ω) entryBefore deadlineClosed
        ((r.records (offerTime (entry ω) (exit ω) k) ω a c).val.val j), marks ω)))

omit [MeasurableSpace Mark] in
theorem decodeOffer_identifies (r : NativeContinuation G hB) (L : r.Regulator)
    (c : r.InputCoding) (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (entryBefore deadlineClosed : Bool) :
    decodeOffer c.decode entryBefore deadlineClosed ∘ r.offerCode L c entry exit marks =
      r.offerRecord L entry exit marks entryBefore deadlineClosed := by
  funext ω
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact funext fun w ↦ (c.identifies _ ω).symm
    · apply Prod.ext
      · exact funext fun k ↦ funext fun a ↦ funext fun d ↦ funext fun j ↦
          r.encounterWindows_identifies _ _ _ _ ω k a d j
      · rfl

theorem measurable_offerRecord (r : NativeContinuation G hB) (L : r.Regulator)
    {entry : Ω → ℝ≥0} {exit : Ω → WithTop ℝ≥0} {marks : Ω → Mark}
    (ha : Measurable entry) (hb : Measurable exit) (hm : Measurable marks)
    (entryBefore deadlineClosed : Bool) :
    Measurable (r.offerRecord L entry exit marks entryBefore deadlineClosed) := by
  let c := Classical.choice r.exists_inputCoding
  rw [← r.decodeOffer_identifies L c entry exit marks entryBefore deadlineClosed]
  exact (measurable_decodeOffer c.measurable_decode entryBefore deadlineClosed).comp
    (r.measurable_offerCode L c ha hb hm)

end PrimitiveGroup.NativeContinuation
end
end MindFormal.GroupsWorld
