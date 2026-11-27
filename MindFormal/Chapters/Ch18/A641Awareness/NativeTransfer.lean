import MindTag
import MindFormal.Chapters.Ch15.NativeTransfer
import MindFormal.Tools.A641Awareness.TransferLogic

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Transactions
open scoped BigOperators NNReal ENNReal
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Primitive, stopped comparison data. Every field is a reference equation,
original-source bracket bound, drift/mode estimate or strict cap clearance.
No closeness, event, acquired answer or success probability is supplied. -/
structure NativeComparisonData (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) where
  hH : H ≤ E.horizon
  y : Ω → C(ℝ≥0, MindState (Fin N) n T Λ)
  hadapt : StronglyAdapted E.ground.filtration (fun t z ↦ y z t)
  g : Ω → ℝ → MindState (Fin N) n T Λ
  hg : ∀ z, IntervalIntegrable (g z) volume 0 H
  v : Ω → C(HorizonTime H, MindState (Fin N) n T Λ)
  defect : Ω → C(HorizonTime H, MindState (Fin N) n T Λ)
  f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon)
  clearance : ℝ≥0
  b : CoordinateIndex (Fin N) n T Λ → ℝ
  Q : CoordinateIndex (Fin N) n T Λ → ℝ
  L : ℝ
  entering : ℝ
  mode : ℝ
  comparison : ℝ
  epsilon : ℝ
  hL : 0 ≤ L
  he : 0 ≤ entering
  hm : 0 ≤ mode
  hc : 0 ≤ comparison
  hQ : ∀ c, 0 ≤ Q c
  hb : ∀ c, 0 ≤ b c
  hpos : ∀ c, Q c ≠ 0 → 0 < b c
  cap : Set Ω
  hcapm : MeasurableSet cap
  hcap : 1 - epsilon ≤ E.ground.μ.real cap
  budget : ∀ z ∈ cap, ∀ c, comparisonBracket E (coordinateRead c) (f c)
      (comparisonExit E y clearance) H z ≤ ENNReal.ofReal (Q c)
  href : ∀ z ∈ cap, reflectedForcing H.coe_nonneg mindFloor (g z) (hg z)
      (y z 0) (v z) = referenceRestriction H (y z)
  hrefdriver : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ c,
      v z t c = (haveI := E.ground.probability;
        itoVecCont E.ground.brownian E.horizon (f c) ⟨t, t.property.1⟩ z) + defect z t c
  hdefect : ∀ z ∈ cap, ∀ t, ‖defect z t‖ ≤ comparison
  hstart : ∀ z ∈ cap, ‖(E.supportHistory z).start.val - y z 0‖ ≤ entering
  hmodes : ∀ z ∈ cap, IntervalIntegrable (fun s ↦
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) volume 0 H
  hmode : ∀ z ∈ cap, ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ),
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) ≤ mode
  hlip : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ x : MindState (Fin N) n T Λ,
      PhysicalMindState x → ‖x - referenceRestriction H (y z) t‖ ≤ clearance →
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput t)
        (((E.supportHistory z).toFinite H).coupledMode t) x -
        assembledDrift (E.supportHistory z).data
          (((E.supportHistory z).toFinite H).coupledInput t)
          (((E.supportHistory z).toFinite H).coupledMode t)
          (referenceRestriction H (y z) t)‖ ≤ L * ‖x - referenceRestriction H (y z) t‖
  hclose : transactionError H L entering ‖b‖ mode comparison < clearance

def NativeComparisonData.error {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (D : NativeComparisonData E H) : ℝ :=
  transactionError H D.L D.entering ‖D.b‖ D.mode D.comparison

def NativeComparisonData.price {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (D : NativeComparisonData E H) : ℝ :=
  min 1 (D.epsilon+∑ c,bracketPrice (D.b c) (D.Q c))

/-- The entire native release recursion is certified against the reference,
with all competitors and all awareness/score tests present. -/
structure NativeComparisonWindows {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (D : NativeComparisonData E H) where
  hyphys : ∀ z t, PhysicalMindState (D.y z t)
  c : Bool
  K : ℕ
  guardMod : Fin N → ℝ
  scoreMod : Fin N → ℝ
  hgm : ∀ j, 0 ≤ guardMod j
  hsm : ∀ j, 0 ≤ scoreMod j
  guardLip : ∀ z ∈ D.cap, ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - D.y z t.toNNReal‖ ≤ D.clearance → ∀ j,
      |(E.supportHistory z).reads.guards c x j -
        (E.supportHistory z).reads.guards c ⟨D.y z t.toNNReal, hyphys z _⟩ j| ≤
          guardMod j * ‖x.val - D.y z t.toNNReal‖
  scoreLip : ∀ z ∈ D.cap, ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - D.y z t.toNNReal‖ ≤ D.clearance → ∀ j,
      |(E.supportHistory z).reads.scores c x j -
        (E.supportHistory z).reads.scores c ⟨D.y z t.toNNReal, hyphys z _⟩ j| ≤
          scoreMod j * ‖x.val - D.y z t.toNNReal‖
  lo : Ω → ℕ → ℝ
  hi : Ω → ℕ → ℝ
  winner : Ω → ℕ → Fin N
  htimes : ∀ z ∈ D.cap, ∀ k ≤ K, 0 ≤ lo z k ∧ lo z k ≤ hi z k ∧ hi z k ≤ H
  hreleases : ∀ z ∈ D.cap, ∀ k ≤ K,
      windowRelease (hi z) ((E.supportHistory z).pause c) k ≤ hi z k
  before : ∀ z ∈ D.cap, ∀ k ≤ K,
      ∀ t ∈ Ico (windowRelease (lo z) ((E.supportHistory z).pause c) k) (lo z k), ∀ j,
      (E.supportHistory z).reads.guards c ⟨D.y z t.toNNReal, hyphys z _⟩ j +
        guardMod j * transactionError H D.L D.entering ‖D.b‖ D.mode D.comparison < 0
  qualifies : ∀ z ∈ D.cap, ∀ k ≤ K,
      guardMod (winner z k) * transactionError H D.L D.entering ‖D.b‖ D.mode D.comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨D.y z (hi z k).toNNReal, hyphys z _⟩ (winner z k)
  dominates : ∀ z ∈ D.cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      ∀ j, j ≠ winner z k →
        guardMod (winner z k) * transactionError H D.L D.entering ‖D.b‖ D.mode D.comparison ≤
          (E.supportHistory z).reads.guards c
            ⟨D.y z t.toNNReal, hyphys z _⟩ (winner z k) ∧
        (E.supportHistory z).reads.scores c ⟨D.y z t.toNNReal, hyphys z _⟩ j +
          scoreMod j * transactionError H D.L D.entering ‖D.b‖ D.mode D.comparison <
        (E.supportHistory z).reads.scores c ⟨D.y z t.toNNReal, hyphys z _⟩ (winner z k) -
          scoreMod (winner z k) * transactionError H D.L D.entering ‖D.b‖ D.mode D.comparison

/-- All conclusions of the single derived native event, with its original
source bill. The state, writes, reads, clocks, labels and utilities share S. -/
def NativeComparisonCertificate {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (D : NativeComparisonData E H) (W : NativeComparisonWindows D) (S : Set Ω) : Prop :=
MeasurableSet S ∧ S ⊆ D.cap ∧
      1-D.price ≤ E.ground.μ.real S ∧
      (∀ ω ∈ S,∀ t : HorizonTime H,
        ‖(E.supportHistory ω).state t-referenceRestriction H (D.y ω) t‖ ≤ D.error ∧
        ‖(E.supportHistory ω).state t-referenceRestriction H (D.y ω) t‖ < D.clearance) ∧
      (∀ ω ∈ S,∀ s t : HorizonTime H,
        ‖((E.supportHistory ω).state t-(E.supportHistory ω).state s)-
          (referenceRestriction H (D.y ω) t-referenceRestriction H (D.y ω) s)‖ ≤ 2*D.error) ∧
      (∀ ω ∈ S,∀ t : HorizonTime H,∀ read : MindState (Fin N) n T Λ → ℝ,
        ∀ ℓ : ℝ≥0,LipschitzWith ℓ read →
        |read ((E.supportHistory ω).state t)-read (referenceRestriction H (D.y ω) t)| ≤
          ℓ*D.error) ∧
      (∀ ω ∈ S,∀ k ≤ W.K,∃ t ∈ Icc (W.lo ω k) (W.hi ω k),
        E.supportRecord H W.c k ω=(t,Sum.inl (W.winner ω k))) ∧
      (∀ R : Type,∀ _ : MeasurableSpace R,
        ∀ decode : (Fin (W.K+1) → Fin N ⊕ Unit) → R,Measurable decode →
        Measurable (fun ω ↦ decode (fun k ↦ Sum.inl (W.winner ω k))) →
        Page.totalVariation
          (E.ground.μ.map (fun ω ↦ decode (fun k ↦ (E.supportRecord H W.c k ω).2)))
          (E.ground.μ.map (fun ω ↦ decode (fun k ↦ Sum.inl (W.winner ω k)))) ≤ D.price) ∧
      (∀ u u₀ : Ω → ℝ,Integrable u E.ground.μ → Integrable u₀ E.ground.μ →
        ∀ δ range : ℝ,0 ≤ δ → 0 ≤ range →
        (∀ ω ∈ S,|u ω-u₀ ω| ≤ δ) →
        (∀ᵐ ω ∂E.ground.μ,|u ω-u₀ ω| ≤ range) →
        |(∫ ω,u ω ∂E.ground.μ)-(∫ ω,u₀ ω ∂E.ground.μ)| ≤ δ+range*D.price)

/-- Uniformly applicable at each conditional true type, deviation, receiver
and continuation stage. MC1.15--16 yield a whole-state tube, all endpoint
writes, arbitrary Lipschitz reads, actual native slots, finite-label TV and
bounded-utility error on the same derived event. Applying this statement to
each conditional experiment does not replace conditional error by an
unconditional average. All complete input/pulse histories remain in D. -/
theorem native_comparison_certificate {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (D : NativeComparisonData E H) (W : NativeComparisonWindows D) :
    ∃ S : Set Ω,NativeComparisonCertificate D W S := by
  let := E.ground.probability
  obtain ⟨S,hS,hSc,hp,htube⟩ := complete_native_tube E D.hH D.y D.hadapt D.g D.hg D.v
    D.defect D.f D.clearance D.b D.Q D.hL D.he D.hm D.hc D.hQ D.hb D.hpos D.cap D.hcapm
    D.hcap D.budget D.href D.hrefdriver D.hdefect D.hstart D.hmodes D.hmode D.hlip D.hclose
  have he : 0 ≤ D.error := by
    have he := D.he
    have hm := D.hm
    have hc := D.hc
    dsimp [NativeComparisonData.error,transactionError]
    positivity
  have events : ∀ ω ∈ S,∀ k ≤ W.K,∃ t ∈ Icc (W.lo ω k) (W.hi ω k),
      E.supportRecord H W.c k ω=(t,Sum.inl (W.winner ω k)) := by
    intro ω hω k hk
    let G := E.supportHistory ω
    let yr : ℝ → PhysicalState N n T Λ := fun t ↦ ⟨D.y ω t.toNNReal,W.hyphys ω _⟩
    have hpath (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
        ‖(G.realPath t).val-(yr t).val‖ ≤ D.error := by
      have h := (htube ω hω ⟨t,ht⟩).1
      change ‖G.state t-D.y ω ⟨t,ht.1⟩‖ ≤ _ at h
      change ‖(G.realPath t).val-D.y ω ⟨t,ht.1⟩‖ ≤ _ at h
      change ‖(G.realPath t).val-D.y ω t.toNNReal‖ ≤ _
      rw [Real.toNNReal_of_nonneg ht.1]
      exact h
    obtain ⟨t,ht,hev⟩ := reference_native_prefix G H yr W.c W.K W.guardMod W.scoreMod
      he W.hgm W.hsm D.hclose hpath (W.guardLip ω (hSc hω)) (W.scoreLip ω (hSc hω))
      (W.lo ω) (W.hi ω) (W.winner ω) (W.htimes ω (hSc hω)) (W.hreleases ω (hSc hω))
      (W.before ω (hSc hω)) (W.qualifies ω (hSc hω)) (W.dominates ω (hSc hω)) k hk
    exact ⟨t,ht,(E.support_record_event_iff H W.c k ω t _).mpr hev⟩
  refine ⟨S,hS,hSc,hp,htube,?_,?_,events,?_,?_⟩
  · intro ω hω s t
    exact increment_error (htube ω hω t).1 (htube ω hω s).1
  · intro ω hω t read ℓ hl
    have h := hl.norm_sub_le ((E.supportHistory ω).state t) (referenceRestriction H (D.y ω) t)
    exact h.trans (mul_le_mul_of_nonneg_left (htube ω hω t).1 ℓ.coe_nonneg)
  · intro R _ decode hd hr
    have ha : Measurable (fun ω ↦ fun k : Fin (W.K+1) ↦ (E.supportRecord H W.c k ω).2) :=
      Measurable.of_eval fun k ↦ measurable_snd.comp (E.support_record_measurable H W.c k)
    apply coupled_labels_tv E.ground.μ S hS _ _
      (hd.comp ha) hr hp
    intro ω hω
    change decode (fun k ↦ (E.supportRecord H W.c k ω).2)=_
    apply congrArg decode
    funext k
    obtain ⟨t,_,hev⟩ := events ω hω k (Nat.le_of_lt_succ k.isLt)
    exact congrArg Prod.snd hev
  · intro u u₀ hu hu₀ δ range hδ hrange hon hall
    exact event_mean_error S hS u u₀ hu hu₀ hδ hrange hp hon hall


/-- MC1's finite pair/group certificate. Cases may enumerate both minds,
received-message branches and continuation stages; all use their actual
causal worlds on the same original ground. The joint event adds their
full bills without independence. The preceding certificate also applies
separately under every conditional type/deviation law, so rare types are
never charged an unconditional average. -/
@[clause "21.11" 30]
theorem result_21_11_30_L645 {Cases : Type*} [Fintype Cases]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {sizes kinds : Cases → ℕ} {TV LV JJ : Cases → Type*}
    [∀ c,Fintype (TV c)] [∀ c,Fintype (LV c)] [∀ c,Fintype (JJ c)]
    (E : ∀ c,StateExperiment Ω (sizes c) (kinds c) (TV c) (LV c) (JJ c)) (H : Cases → ℝ≥0)
    (D : ∀ i,NativeComparisonData (E i) (H i))
    (W : ∀ i,NativeComparisonWindows (D i))
    (ground : ∀ i,(E i).ground.μ=μ) :
    ∃ (S : Cases → Set Ω) (joint : Set Ω),
      (∀ i,NativeComparisonCertificate (D i) (W i) (S i)) ∧
      MeasurableSet joint ∧
      1-min 1 (∑ i,(D i).price) ≤ μ.real joint ∧
      ∀ ω ∈ joint,∀ i,ω ∈ S i := by
  classical
  choose S hS using (fun i ↦ native_comparison_certificate (D i) (W i))
  have hbad (i : Cases) : μ.real (S i)ᶜ ≤ (D i).price := by
    have hp := (hS i).2.2.1
    rw [ground i] at hp
    have hc := probReal_add_probReal_compl (μ:=μ) (hS i).1
    linarith
  obtain ⟨joint,hj,_,hmem,hp⟩ := finite_certificate_event μ univ MeasurableSet.univ
    (ε:=0) (by simp) (fun i ↦ (S i)ᶜ) (fun i ↦ (D i).price) hbad
    (Q:=fun _ ↦ True) (Filter.Eventually.of_forall fun _ ↦ trivial)
  refine ⟨S,joint,hS,hj,?_,?_⟩
  · simpa only [zero_add] using hp
  · intro ω hω i
    exact not_not.mp ((hmem ω hω).2 i)

end
end MindFormal.A641Awareness
