import MindFormal.Run.A617Market.Auction

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Auction
noncomputable section
open Set MeasureTheory GroupsWorld A595Trade
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N : ℕ} {M : Fin N → ℕ} {K : Type*}

def cleared (h : Histories M) (k : ℕ) : Prop :=
  ∀ a j,k≤j → (h a).val j=emptyActionSlot (Fin (M a))

theorem finite_cap (h : Histories M) : ∃ k,cleared h k := by
  choose k hk using fun a ↦ (h a).property
  refine ⟨∑ a,k a,fun a j hj ↦ hk a j ?_⟩
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans hj

def fullCap (h : Histories M) : ℕ := Nat.find (finite_cap h)

theorem fullCap_covers (h : Histories M) : cleared h (fullCap h) := Nat.find_spec _

theorem fullCap_measurable {Ξ : Type*} [MeasurableSpace Ξ]
    {h : Ξ → Histories M} (hh : Measurable h) : Measurable (fun x ↦ fullCap (h x)) := by
  apply measurable_find (fun x ↦ finite_cap (h x))
  intro k
  simp only [cleared,ofPred_forall]
  apply MeasurableSet.iInter
  intro a
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_eq_fun
    ((measurable_pi_apply j).comp (measurable_subtype_coe.comp
      ((measurable_pi_apply a).comp hh))) measurable_const

/-- Every occupied slot is retained. The history's own minimal finite
support determines the enumeration; no exogenous truncation changes the
institution, and native simultaneous acts use the fixed trader/index queue. -/
def fullSnapshot (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Book (Fin N) K) (h : Histories M) :=
  snapshot (cap:=fullCap h) price meaning initial h

theorem full_read_measurable {Ξ E : Type*} [MeasurableSpace Ξ] [MeasurableSpace E]
    {h : Ξ → Histories M} (hh : Measurable h) (price : K → ℝ)
    (meaning : (a : Fin N) → Fin (M a) → Message K) (initial : Book (Fin N) K)
    (read : Book (Fin N) K × List (Option (Fill (Fin N) K)) → E) :
    Measurable (fun x ↦ read (fullSnapshot price meaning initial (h x))) := by
  intro U hU
  have he : (fun x ↦ read (fullSnapshot price meaning initial (h x))) ⁻¹' U=
      ⋃ k : ℕ,{x | fullCap (h x)=k} ∩
        (fun x ↦ read (snapshot (cap:=k) price meaning initial (h x))) ⁻¹' U := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨fullCap (h x),rfl,hx⟩
    · rintro ⟨k,hk,hx⟩
      simpa only [fullSnapshot,hk] using hx
  rw [he]
  apply MeasurableSet.iUnion
  intro k
  exact (measurableSet_eq_fun (fullCap_measurable hh) measurable_const).inter
    (snapshot_read_measurable hh price meaning initial read hU)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)

/-- Bounded sensory/redemption packets are interface data. All actual
submissions, resting assents, cancellations, off-turn acts and queue order
are processed; the bound restricts delivery amplitude, not event count. -/
def fullWorld (sensed : (a : Fin N) → Finset (Fin (M a)))
    (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Book (Fin N) K)
    (read : Book (Fin N) K × List (Option (Fill (Fin N) K)) → GroupInput (Fin N) M)
    (bound : ℝ) (hb : 0≤bound) (hr : ∀ s,‖read s‖≤bound)
    (hn : ∀ s,0≤read s) (ho : ∀ s a i,i∉sensed a → read s a i=0) :
    PrimitiveWorld μ ℱ sensed where
  emit := fun _ h _ ↦ read (fullSnapshot price meaning initial h)
  joint := by
    let past : ℝ≥0 × (ActionHistories (Fin N) M × Ω) → Histories M :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact full_read_measurable hp price meaning initial read
  progressive := by
    intro H
    let : MeasurableSpace Ω := ℱ H
    let past : Iic H × (ActionHistories (Fin N) M × Ω) → Histories M :=
      fun p a ↦ actionPast p.1 (p.2.1 a).val
    have hp : Measurable past := by
      apply Measurable.of_eval
      intro a
      exact actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp
          (measurable_subtype_coe.comp measurable_fst)).prodMk
          (measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd.fst)))
    exact full_read_measurable hp price meaning initial read
  common_bound := .of_forall fun _ _ _ ↦ ⟨bound,hb,fun _ _ ↦ hr _⟩
  nonnegative := fun _ _ _ ↦ hn _
  off_sensed := fun _ _ _ a i hi ↦ ho _ a i hi

variable {J : Type*} {n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]

def fullGroup (member : (a : Fin N) → EquationInstance (M a) (n a) (V a) (Λ a) J)
    (admission : ∀ a,HSInstanceAdmission (member a))
    (start : (a : Fin N) → Ω → MindState (Fin (M a)) (n a) (V a) (Λ a))
    (known : ∀ a,StronglyMeasurable[ℱ 0] (start a))
    (physical : ∀ a,∀ᵐ ω ∂μ,PhysicalMindState (start a ω))
    (release : (a : Fin N) → Ω → Bool → ℝ≥0)
    (hr : ∀ a,Measurable[ℱ 0] (release a))
    (pulse : (a : Fin N) → Ω → Fin (M a) → ℝ≥0)
    (hp : ∀ a,Measurable[ℱ 0] (pulse a))
    (price : K → ℝ) (meaning : (a : Fin N) → Fin (M a) → Message K)
    (initial : Book (Fin N) K)
    (read : Book (Fin N) K × List (Option (Fill (Fin N) K)) → GroupInput (Fin N) M)
    (bound : ℝ) (hb : 0≤bound) (hread : ∀ s,‖read s‖≤bound)
    (hn : ∀ s,0≤read s) (ho : ∀ s a i,i∉(member a).sensed → read s a i=0) :
    PrimitiveGroup μ ℱ (Fin N) M n V Λ J where
  member := member
  admission := admission
  start := start
  start_measurable := known
  start_physical := physical
  release := release
  release_measurable := hr
  pulseRemaining := pulse
  pulse_measurable := hp
  world := fullWorld μ ℱ (fun a ↦ (member a).sensed) price meaning initial read
    bound hb hread hn ho

end
end MindFormal.A617Market.Auction
