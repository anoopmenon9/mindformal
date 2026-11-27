import MindFormal.Example.Coholding.CH1.TargetTransfer
import MindFormal.Example.Coholding.CH1.CurrentPool
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The isolated-link part of CH1.12. The complete arrays are retained.
Only the link's current input is deleted in the final counterfactual. -/
namespace MindFormal.CoholdingCH1.Transfer
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : Bool → StateExperiment Ω N n T Λ J} {H : ℝ≥0}

def inputsAt (_B : FullComparison E H) (b : Bool) (ω : Ω) (t : ℝ)
    (s : MindState (Fin N) n T Λ) : Fin N → ℝ :=
  assembledInputs (E b).mind.drift ((E b).supportHistory ω |>.input t)
    ((E b).supportHistory ω |>.pulse t) s

def rawAt (_B : FullComparison E H) (b : Bool) (ω : Ω) (t : ℝ)
    (s : MindState (Fin N) n T Λ) : Fin N → ℝ :=
  rawInput (fun k ↦ (E b).mind.drift.drive (((E b).supportHistory ω).input t k)
    (((E b).supportHistory ω).pulse t k) (mindValue s k))
    (fun k ↦ (E b).mind.drift.residue (mindTrace s k)) (mindRelation s) (mindActivity s)

def referenceInputs (B : FullComparison E H) (b : Bool) (ω : Ω)
    (t : HorizonTime (H : ℝ)) : Fin N → ℝ :=
  assembledInputs (E b).mind.drift ((B.reference b ω).input t)
    ((B.reference b ω).mode t) ((B.reference b ω).path t)

def cutoffAt (B : FullComparison E H) (i j : Fin N) (ω : Ω) (t : ℝ)
    (single joint : MindState (Fin N) n T Λ) : ℝ :=
  cutoff (E true).mind.drift.activity.σ (inputsAt B false ω t single)
    (inputsAt B true ω t joint) i (mindActivity joint j) (mindRelation joint i j)

def referenceCutoff (B : FullComparison E H) (i j : Fin N) (ω : Ω)
    (t : HorizonTime (H : ℝ)) : ℝ :=
  cutoff (E true).mind.drift.activity.σ (referenceInputs B false ω t)
    (referenceInputs B true ω t) i (mindActivity ((B.reference true ω).path t) j)
    (mindRelation ((B.reference true ω).path t) i j)

/-- The source's positive-sender and positive-rest-pool box. The verified
cutoff modulus is tested on every physical pair in that box, and its separate
instantaneous input/focus error is paid at the reference pair. -/
structure LinkControl {B : FullComparison E H} {i : Fin N}
    (C : ReadControl B i) (j : Fin N) where
  same_sigma : (E false).mind.drift.activity.σ = (E true).mind.drift.activity.σ
  same_gate : (E false).mind.drift.activity.g = (E true).mind.drift.activity.g
  relu : ∀ b x, (E b).mind.drift.transform.ψ x = max x 0
  (L mode senderFloor restFloor : ℝ)
  L_nonneg : 0 ≤ L
  mode_nonneg : 0 ≤ mode
  senderFloor_pos : 0 < senderFloor
  restFloor_pos : 0 < restFloor
  box_clearance : ∀ ω, ω ∈ B.stream → ∀ t, t ∈ C.reads →
    ∀ s₀ s₁ : MindState (Fin N) n T Λ,
    PhysicalMindState s₀ → PhysicalMindState s₁ →
    ‖s₀-(B.reference false ω).path t‖ ≤ B.clearance →
    ‖s₁-(B.reference true ω).path t‖ ≤ B.clearance →
    senderFloor ≤ mindActivity s₁ j ∧
      restFloor ≤ restPool (E true).mind.drift.activity.σ (inputsAt B false ω t s₀) i
  state_lip : ∀ ω, ω ∈ B.stream → ∀ t, t ∈ C.reads →
    ∀ s₀ s₁ : MindState (Fin N) n T Λ,
    PhysicalMindState s₀ → PhysicalMindState s₁ →
    ‖s₀-(B.reference false ω).path t‖ ≤ B.clearance →
    ‖s₁-(B.reference true ω).path t‖ ≤ B.clearance →
    |cutoffAt B i j ω t s₀ s₁-
      cutoffAt B i j ω t ((B.reference false ω).path t) ((B.reference true ω).path t)| ≤
      L*max ‖s₀-(B.reference false ω).path t‖ ‖s₁-(B.reference true ω).path t‖
  mode_bound : ∀ ω, ω ∈ B.stream → ∀ t, t ∈ C.reads →
    |cutoffAt B i j ω t ((B.reference false ω).path t) ((B.reference true ω).path t)-
      referenceCutoff B i j ω t| ≤ mode

namespace LinkControl
variable {B : FullComparison E H} {i j : Fin N} {C : ReadControl B i}

def error (K : LinkControl C j) : ℝ := K.L*B.stateError+K.mode

def Margins (K : LinkControl C j) (ω : Ω) (t : HorizonTime (H : ℝ)) : Prop :=
  (∀ b, C.armError b ω t < (B.reference b ω).target i t) ∧
  K.error < referenceCutoff B i j ω t ∧
  B.stateError+K.error < mindRelation ((B.reference true ω).path t) i j-
    referenceCutoff B i j ω t

def Indispensable (_K : LinkControl C j) (ω : Ω) (t : HorizonTime (H : ℝ)) : Prop :=
  let s₀ := ((E false).supportHistory ω).state t
  let s₁ := ((E true).supportHistory ω).state t
  let single := inputsAt B false ω t s₀
  let joint := inputsAt B true ω t s₁
  0 < cutoffAt B i j ω t s₀ s₁ ∧
  cutoffAt B i j ω t s₀ s₁ < mindRelation s₁ i j ∧
  ((E false).supportHistory ω).target i t < ((E true).supportHistory ω).target i t ∧
  normalizedTarget (E true).mind.drift.activity.σ (E true).mind.drift.activity.g
    (deleteInput joint i (mindActivity s₁ j) (mindRelation s₁ i j)) i <
      normalizedTarget (E true).mind.drift.activity.σ (E true).mind.drift.activity.g single i

theorem cutoff_error (K : LinkControl C j) {ω : Ω} (hstream : ω ∈ B.stream)
    (hout : B.Outcome ω) (t : HorizonTime (H : ℝ)) (ht : t ∈ C.reads) :
    |cutoffAt B i j ω t (((E false).supportHistory ω).state t)
        (((E true).supportHistory ω).state t)-referenceCutoff B i j ω t| ≤ K.error := by
  have hp b : PhysicalMindState (((E b).supportHistory ω).state t) :=
    (((E b).supportHistory ω).realPath t).property
  have hl := K.state_lip ω hstream t ht _ _ (hp false) (hp true)
    ((hout false).2.1 t).2.le ((hout true).2.1 t).2.le
  have hb : max ‖((E false).supportHistory ω).state t-(B.reference false ω).path t‖
      ‖((E true).supportHistory ω).state t-(B.reference true ω).path t‖ ≤ B.stateError :=
    max_le ((hout false).2.1 t).1 ((hout true).2.1 t).1
  have he := mul_le_mul_of_nonneg_left hb K.L_nonneg
  exact (abs_sub_le _ (cutoffAt B i j ω t ((B.reference false ω).path t)
    ((B.reference true ω).path t)) _).trans
      (add_le_add (hl.trans he) (K.mode_bound ω hstream t ht))

/-- The source margins imply the actual positive cutoff, excess link and
deletion test, with the actual native complete input array on each side. -/
theorem indispensable (K : LinkControl C j) {ω : Ω} (hstream : ω ∈ B.stream)
    (hout : B.Outcome ω) (t : HorizonTime (H : ℝ)) (ht : t ∈ C.reads)
    (hm : K.Margins ω t) : K.Indispensable ω t := by
  let s₀ := ((E false).supportHistory ω).state t
  let s₁ := ((E true).supportHistory ω).state t
  have hp b : PhysicalMindState (((E b).supportHistory ω).state t) :=
    (((E b).supportHistory ω).realPath t).property
  have hbox := K.box_clearance ω hstream t ht s₀ s₁ (hp false) (hp true)
    ((hout false).2.1 t).2.le ((hout true).2.1 t).2.le
  have hx : 0 < mindActivity s₁ j := K.senderFloor_pos.trans_le hbox.1
  have hc := K.cutoff_error hstream hout t ht
  have hw : |mindRelation s₁ i j-mindRelation ((B.reference true ω).path t) i j| ≤
      B.stateError := by
    exact (norm_le_pi_norm (((E true).supportHistory ω).state t-
      (B.reference true ω).path t) (.inl (i,j))).trans ((hout true).2.1 t).1
  have hcut : 0 < cutoffAt B i j ω t s₀ s₁ := by
    have h := hm.2.1
    linarith [(abs_le.mp hc).1]
  have hlink : cutoffAt B i j ω t s₀ s₁ < mindRelation s₁ i j := by
    have h := hm.2.2
    linarith [(abs_le.mp hc).2,(abs_le.mp hw).1]
  have htarget b : 0 < ((E b).supportHistory ω).target i t := by
    have he := C.arm_error hstream hout b t ht
    have h := hm.1 b
    linarith [(abs_le.mp he).1]
  have ha : 0 < inputsAt B false ω t s₀ i /
      pool (E true).mind.drift.activity.σ (inputsAt B false ω t s₀)-(E true).mind.drift.activity.g := by
    have h := htarget false
    change 0 < normalizedTarget (E false).mind.drift.activity.σ
      (E false).mind.drift.activity.g (inputsAt B false ω t s₀) i at h
    rw [K.same_sigma,K.same_gate] at h
    exact (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  have hb : 0 < inputsAt B true ω t s₁ i /
      pool (E true).mind.drift.activity.σ (inputsAt B true ω t s₁)-(E true).mind.drift.activity.g :=
    (lt_max_iff.mp (htarget true)).resolve_right (lt_irrefl _)
  have hh := CoholdingCH1.indispensable (E true).mind.drift.activity.σ_pos
    (E true).mind.drift.activity.g_pos.le (inputsAt B false ω t s₀) (inputsAt B true ω t s₁)
    (fun k ↦ (E false).mind.drift.transform.nonneg _) (fun k ↦ (E true).mind.drift.transform.nonneg _)
    i hx ha hb hcut hlink
  refine ⟨hcut,hlink,?_,hh.2⟩
  change normalizedTarget (E false).mind.drift.activity.σ (E false).mind.drift.activity.g
    (inputsAt B false ω t s₀) i < _
  rw [K.same_sigma,K.same_gate]
  exact hh.1

theorem inputs_relu (K : LinkControl C j) (b : Bool) (ω : Ω) (t : ℝ)
    (s : MindState (Fin N) n T Λ) : inputsAt B b ω t s = reluLoad (rawAt B b ω t s) := by
  funext k
  exact K.relu b _

def RawIndispensable (_K : LinkControl C j) (ω : Ω) (t : HorizonTime (H : ℝ)) : Prop :=
  letI : DecidableEq (Fin N) := Classical.decEq _
  let s := ((E true).supportHistory ω).state t
  let raw := rawAt B true ω t s
  normalizedTarget (E true).mind.drift.activity.σ (E true).mind.drift.activity.g
    (reluLoad (Function.update raw i (raw i-mindActivity s j*mindRelation s i j))) i <
      ((E false).supportHistory ω).target i t

/-- ReLU commutes with this deletion on the positive receiver branch.
Thus the current-input counterfactual is also the literal subtraction from
the complete receiver raw input; other raw inputs are unchanged. -/
theorem raw_indispensable (K : LinkControl C j) {ω : Ω} (hstream : ω ∈ B.stream)
    (hout : B.Outcome ω) (t : HorizonTime (H : ℝ)) (ht : t ∈ C.reads)
    (hm : K.Margins ω t) : K.RawIndispensable ω t := by
  let s := ((E true).supportHistory ω).state t
  let raw := rawAt B true ω t s
  have he := C.arm_error hstream hout true t ht
  have hp : 0 < ((E true).supportHistory ω).target i t := by
    have h := hm.1 true
    linarith [(abs_le.mp he).1]
  have hin := K.inputs_relu true ω t s
  have hj : 0 < reluLoad raw i / pool (E true).mind.drift.activity.σ (reluLoad raw)-
      (E true).mind.drift.activity.g := by
    change 0 < normalizedTarget (E true).mind.drift.activity.σ
      (E true).mind.drift.activity.g (inputsAt B true ω t s) i at hp
    rw [hin] at hp
    exact (lt_max_iff.mp hp).resolve_right (lt_irrefl _)
  have hd := relu_deletion (E true).mind.drift.activity.σ_pos
    (E true).mind.drift.activity.g_pos.le raw i hj
    (sender := mindActivity s j) (link := mindRelation s i j)
  have hh := (K.indispensable hstream hout t ht hm).2.2.2
  change normalizedTarget (E true).mind.drift.activity.σ (E true).mind.drift.activity.g
    (deleteInput (inputsAt B true ω t s) i (mindActivity s j) (mindRelation s i j)) i < _ at hh
  rw [hin,hd] at hh
  change normalizedTarget (E true).mind.drift.activity.σ (E true).mind.drift.activity.g _ i <
    normalizedTarget (E false).mind.drift.activity.σ (E false).mind.drift.activity.g _ i
  rw [K.same_sigma,K.same_gate]
  exact hh

/-- All sign and indispensable-link conclusions share CH1.11's event and
price. Reference margins are conditions; no actual successful read is assumed. -/
theorem link_event (K : LinkControl C j) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.probabilityError ≤ (E false).ground.μ.real good ∧
      ∀ ω ∈ good, B.Outcome ω ∧ C.Signs ω ∧
        ∀ t, t ∈ C.reads → K.Margins ω t → K.Indispensable ω t ∧ K.RawIndispensable ω t := by
  obtain ⟨good,hm,hs,hp,hg⟩ := C.sign_event
  exact ⟨good,hm,hs,hp,fun ω hω ↦ ⟨(hg ω hω).1,(hg ω hω).2,
    fun t ht hm ↦ ⟨K.indispensable (hs hω) (hg ω hω).1 t ht hm,
      K.raw_indispensable (hs hω) (hg ω hω).1 t ht hm⟩⟩⟩

end LinkControl
end
end MindFormal.CoholdingCH1.Transfer
