import MindFormal.Chapters.Ch11.ReachablePassage.Prefix
import MindFormal.Chapters.Ch15.NativeTube
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.ContractPerformance
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal
open ItoFiltration Transactions
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- TX1.10–TX1.11 on a full finite native prefix. Complete reflected-reference
and accumulated difference-energy hypotheses first yield the original-path
tube; local read moduli then yield qualification and score enclosures. The
native recursion proves every release and mark, retaining all previous returns. -/
theorem qualified_native_prefix (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (hH : H ≤ E.horizon)
    (y : Ω → C(ℝ≥0, MindState (Fin N) n T Λ))
    (hadapt : StronglyAdapted E.ground.filtration (fun t z ↦ y z t))
    (g : Ω → ℝ → MindState (Fin N) n T Λ)
    (hg : ∀ z, IntervalIntegrable (g z) volume 0 H)
    (v defect : Ω → C(HorizonTime H, MindState (Fin N) n T Λ))
    (f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (clearance : ℝ≥0) (b Q : CoordinateIndex (Fin N) n T Λ → ℝ)
    {L entering mode comparison epsilon : ℝ}
    (hL : 0 ≤ L) (he : 0 ≤ entering) (hm : 0 ≤ mode) (hc : 0 ≤ comparison)
    (hQ : ∀ c, 0 ≤ Q c) (hb : ∀ c, 0 ≤ b c)
    (hpos : ∀ c, Q c ≠ 0 → 0 < b c)
    (cap : Set Ω) (hcapm : MeasurableSet cap)
    (hcap : 1 - epsilon ≤ E.ground.μ.real cap)
    (budget : ∀ z ∈ cap, ∀ c, comparisonBracket E (coordinateRead c) (f c)
      (comparisonExit E y clearance) H z ≤ ENNReal.ofReal (Q c))
    (href : ∀ z ∈ cap, reflectedForcing H.coe_nonneg mindFloor (g z) (hg z)
      (y z 0) (v z) = referenceRestriction H (y z))
    (hrefdriver : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ c,
      v z t c = (haveI := E.ground.probability;
        itoVecCont E.ground.brownian E.horizon (f c) ⟨t, t.property.1⟩ z) + defect z t c)
    (hdefect : ∀ z ∈ cap, ∀ t, ‖defect z t‖ ≤ comparison)
    (hstart : ∀ z ∈ cap, ‖(E.supportHistory z).start.val - y z 0‖ ≤ entering)
    (hmodes : ∀ z ∈ cap, IntervalIntegrable (fun s ↦
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) volume 0 H)
    (hmode : ∀ z ∈ cap, ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ),
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) ≤ mode)
    (hlip : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ x : MindState (Fin N) n T Λ,
      PhysicalMindState x → ‖x - referenceRestriction H (y z) t‖ ≤ clearance →
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput t)
        (((E.supportHistory z).toFinite H).coupledMode t) x -
        assembledDrift (E.supportHistory z).data
          (((E.supportHistory z).toFinite H).coupledInput t)
          (((E.supportHistory z).toFinite H).coupledMode t)
          (referenceRestriction H (y z) t)‖ ≤ L * ‖x - referenceRestriction H (y z) t‖)
    (hclose : transactionError H L entering ‖b‖ mode comparison < clearance)
    (hyphys : ∀ z t, PhysicalMindState (y z t)) (c : Bool) (K : ℕ)
    (guardMod scoreMod : Fin N → ℝ)
    (hgm : ∀ j, 0 ≤ guardMod j) (hsm : ∀ j, 0 ≤ scoreMod j)
    (guardLip : ∀ z ∈ cap, ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - y z t.toNNReal‖ ≤ clearance → ∀ j,
      |(E.supportHistory z).reads.guards c x j -
        (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, hyphys z _⟩ j| ≤
          guardMod j * ‖x.val - y z t.toNNReal‖)
    (scoreLip : ∀ z ∈ cap, ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - y z t.toNNReal‖ ≤ clearance → ∀ j,
      |(E.supportHistory z).reads.scores c x j -
        (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ j| ≤
          scoreMod j * ‖x.val - y z t.toNNReal‖)
    (lo hi : Ω → ℕ → ℝ) (winner : Ω → ℕ → Fin N)
    (htimes : ∀ z ∈ cap, ∀ k ≤ K, 0 ≤ lo z k ∧ lo z k ≤ hi z k ∧ hi z k ≤ H)
    (hreleases : ∀ z ∈ cap, ∀ k ≤ K,
      windowRelease (hi z) ((E.supportHistory z).pause c) k ≤ hi z k)
    (before : ∀ z ∈ cap, ∀ k ≤ K,
      ∀ t ∈ Ico (windowRelease (lo z) ((E.supportHistory z).pause c) k) (lo z k), ∀ j,
      (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, hyphys z _⟩ j +
        guardMod j * transactionError H L entering ‖b‖ mode comparison < 0)
    (qualifies : ∀ z ∈ cap, ∀ k ≤ K,
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z (hi z k).toNNReal, hyphys z _⟩ (winner z k))
    (dominates : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      ∀ j, j ≠ winner z k →
        0 ≤ (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, hyphys z _⟩ j+
          guardMod j * transactionError H L entering ‖b‖ mode comparison →
        guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
          (E.supportHistory z).reads.guards c
            ⟨y z t.toNNReal, hyphys z _⟩ (winner z k) ∧
        (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ j +
          scoreMod j * transactionError H L entering ‖b‖ mode comparison <
        (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ (winner z k) -
          scoreMod (winner z k) * transactionError H L entering ‖b‖ mode comparison) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl (winner z k)) := by
  obtain ⟨good,hgood,hgc,hmass,htube⟩ := complete_native_tube E hH y hadapt g hg v defect f
    clearance b Q hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect
    hstart hmodes hmode hlip hclose
  refine ⟨good,hgood,hgc,hmass,?_⟩
  intro z hz k hk
  let G := E.supportHistory z
  let yr : ℝ → PhysicalState N n T Λ := fun t ↦ ⟨y z t.toNNReal, hyphys z _⟩
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      ‖(G.realPath t).val - (yr t).val‖ ≤ transactionError H L entering ‖b‖ mode comparison := by
    have h := (htube z hz ⟨t,ht⟩).1
    change ‖G.state t - y z ⟨t,ht.1⟩‖ ≤ _ at h
    change ‖(G.realPath t).val - y z ⟨t,ht.1⟩‖ ≤ _ at h
    change ‖(G.realPath t).val - y z t.toNNReal‖ ≤ _
    rw [Real.toNNReal_of_nonneg ht.1]
    exact h
  apply Page.reachable_native_prefix E H z yr c
    (fun j ↦ guardMod j*transactionError H L entering ‖b‖ mode comparison)
    (fun j ↦ scoreMod j*transactionError H L entering ‖b‖ mode comparison)
    ?_ ?_ K (lo z) (hi z) (winner z)
    (htimes z (hgc hz)) (hreleases z (hgc hz)) (before z (hgc hz))
    (qualifies z (hgc hz)) (dominates z (hgc hz)) k hk
  · intro t ht j
    exact (guardLip z (hgc hz) t ht (G.realPath t)
      ((hpath t ht).trans hclose.le) j).trans
        (mul_le_mul_of_nonneg_left (hpath t ht) (hgm j))
  · intro t ht j
    exact (scoreLip z (hgc hz) t ht (G.realPath t)
      ((hpath t ht).trans hclose.le) j).trans
        (mul_le_mul_of_nonneg_left (hpath t ht) (hsm j))

end
end MindFormal.ContractPerformance
