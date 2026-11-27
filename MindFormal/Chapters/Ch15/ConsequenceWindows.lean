import MindFormal.Chapters.Ch15.NativeTransfer
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Learned consequence scores are compared on a verified reference. The
full - state comparison and native recursion derive the actual finite prefix;
no act or actual score enclosure is supplied. -/
theorem consequence_native_prefix (E : StateExperiment Ω N n T Λ J)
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
    (utility : Ω → ℕ → Fin N → ℝ) (offset : Ω → ℕ → ℝ → ℝ)
    (onWindow : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z t.toNNReal, hyphys z _⟩ (winner z k))
    (calibrated : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k), ∀ j,
      (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ j =
        offset z k t + utility z k j)
    (gap : ∀ z ∈ cap, ∀ k ≤ K, ∀ j, j ≠ winner z k →
      (scoreMod j + scoreMod (winner z k)) *
        transactionError H L entering ‖b‖ mode comparison <
          utility z k (winner z k) - utility z k j) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl (winner z k)) := by
  apply full_native_prefix E hH y hadapt g hg v defect f clearance b Q hL he hm hc hQ hb hpos
    cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K
    guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies
  intro z hz k hk t ht j hj
  refine ⟨onWindow z hz k hk t ht, ?_⟩
  rw [calibrated z hz k hk t ht j, calibrated z hz k hk t ht (winner z k)]
  have h := gap z hz k hk j hj
  nlinarith

end
end MindFormal.Transactions
