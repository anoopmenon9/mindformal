import MindFormal.Chapters.Ch16.LearnedTests
import MindFormal.Chapters.Ch15.ConsequenceWindows
set_option linter.style.header false

namespace MindFormal.MarketLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal
open ItoFiltration Transactions
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The complete finite learned - query reference is transported through every
continuing write and native return. Only reference calibration and full local
margins are supplied; every actual first mark and its probability are derived. -/
theorem curriculum_native_prefix (E : StateExperiment Ω N n T Λ J)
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
    (tau amplitude coefficient attenuation rp rm training gp gm : ℝ)
    (benefit cost : Ω → ℕ → Fin N → ℝ) (offset : Ω → ℕ → ℝ → ℝ)
    (onWindow : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z t.toNNReal, hyphys z _⟩ (winner z k))
    (calibrated : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k), ∀ j,
      (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ j =
        offset z k t + (fun z k j ↦ gp * contrastGain tau amplitude coefficient attenuation rp
          training * benefit z k j -
      gm * contrastGain tau amplitude coefficient attenuation rm training * cost z k j) z k j)
    (gap : ∀ z ∈ cap, ∀ k ≤ K, ∀ j, j ≠ winner z k →
      (scoreMod j + scoreMod (winner z k)) *
        transactionError H L entering ‖b‖ mode comparison <
          (fun z k j ↦ gp * contrastGain tau amplitude coefficient attenuation rp training *
            benefit z k j -
      gm * contrastGain tau amplitude coefficient attenuation rm training * cost z k j) z k
        (winner z k) - (fun z k j ↦ gp * contrastGain tau amplitude coefficient attenuation rp
        training * benefit z k j -
      gm * contrastGain tau amplitude coefficient attenuation rm training * cost z k j) z k j) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl (winner z k)) := by
  exact consequence_native_prefix E hH y hadapt g hg v defect f clearance b Q hL he hm hc hQ hb hpos
    cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K
    guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies
    (fun z k j ↦ gp * contrastGain tau amplitude coefficient attenuation rp training * benefit z
      k j -
      gm * contrastGain tau amplitude coefficient attenuation rm training * cost z k j) offset
        onWindow calibrated gap

/-- The complete finite learned - query reference is transported through every
continuing write and native return. Only reference calibration and full local
margins are supplied; every actual first mark and its probability are derived. -/
theorem search_native_prefix (E : StateExperiment Ω N n T Λ J)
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
    {Quotes : Type*} [Fintype Quotes]
    (prob quote : Ω → ℕ → Quotes → ℝ) (price fee : Ω → ℕ → ℝ)
    (searchCode : Fin N → Bool) (paidQuote : Ω → ℕ → Fin N → ℝ) (scale : ℝ)
    (hscale : 0 < scale) (offset : Ω → ℕ → ℝ → ℝ)
    (onWindow : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z t.toNNReal, hyphys z _⟩ (winner z k))
    (calibrated : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k), ∀ j,
      (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ j =
        offset z k t + (fun z k j ↦ if k = 0 then (if searchCode j then
      scale * (searchSaving (prob z k) (quote z k) (price z k) - fee z k) else 0)
      else -scale * paidQuote z k j) z k j)
    (gap : ∀ z ∈ cap, ∀ k ≤ K, ∀ j, j ≠ winner z k →
      (scoreMod j + scoreMod (winner z k)) *
        transactionError H L entering ‖b‖ mode comparison <
          (fun z k j ↦ if k = 0 then (if searchCode j then
      scale * (searchSaving (prob z k) (quote z k) (price z k) - fee z k) else 0)
      else -scale * paidQuote z k j) z k (winner z k) - (fun z k j ↦ if k = 0 then (if searchCode
        j then
      scale * (searchSaving (prob z k) (quote z k) (price z k) - fee z k) else 0)
      else -scale * paidQuote z k j) z k j) :
    (∀ z ∈ cap, ∀ s t : Fin N, searchCode s = true → searchCode t = false →
      (fee z 0 < searchSaving (prob z 0) (quote z 0) (price z 0) →
        searchCode (winner z 0) = true) ∧
      (searchSaving (prob z 0) (quote z 0) (price z 0) < fee z 0 →
        searchCode (winner z 0) = false)) ∧
    (∀ z ∈ cap, ∀ k ≤ K, 0 < k → ∀ j, j ≠ winner z k →
      paidQuote z k (winner z k) < paidQuote z k j) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl (winner z k)) := by
  have improves (z : Ω) (hz : z ∈ cap) (k : ℕ) (hk : k ≤ K)
      (j : Fin N) (hj : j ≠ winner z k) :
      (if k = 0 then (if searchCode j then
        scale * (searchSaving (prob z k) (quote z k) (price z k) - fee z k) else 0)
        else -scale * paidQuote z k j) <
      (if k = 0 then (if searchCode (winner z k) then
        scale * (searchSaving (prob z k) (quote z k) (price z k) - fee z k) else 0)
        else -scale * paidQuote z k (winner z k)) := by
    have herror : 0 ≤ transactionError H L entering ‖b‖ mode comparison := by
      unfold transactionError
      positivity
    exact sub_pos.mp (lt_of_le_of_lt
      (mul_nonneg (add_nonneg (hsm j) (hsm (winner z k))) herror)
      (gap z hz k hk j hj))
  refine ⟨?_, ?_, ?_⟩
  · intro z hz s t hs ht
    constructor
    · intro saving
      cases hw : searchCode (winner z 0) with
      | true => rfl
      | false =>
        have hne : s ≠ winner z 0 := by
          intro heq
          simp [heq, hw] at hs
        have hh := improves z hz 0 (Nat.zero_le K) s hne
        simp only [hs, hw, Bool.false_eq_true, ↓reduceIte] at hh
        have hp := mul_pos hscale (sub_pos.mpr saving)
        linarith
    · intro saving
      cases hw : searchCode (winner z 0) with
      | false => rfl
      | true =>
        have hne : t ≠ winner z 0 := by
          intro heq
          simp [heq, hw] at ht
        have hh := improves z hz 0 (Nat.zero_le K) t hne
        simp only [ht, hw, Bool.false_eq_true, ↓reduceIte] at hh
        have hp := mul_neg_of_pos_of_neg hscale (sub_neg.mpr saving)
        linarith
  · intro z hz k hk hkpos j hj
    have hh := improves z hz k hk j hj
    simp only [ite_eq_right (Nat.ne_of_gt hkpos)] at hh
    nlinarith
  · exact consequence_native_prefix E hH y hadapt g hg v defect f clearance b Q
      hL he hm hc hQ hb hpos
      cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K
      guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies
      (fun z k j ↦ if k = 0 then (if searchCode j then
        scale * (searchSaving (prob z k) (quote z k) (price z k) - fee z k) else 0)
        else -scale * paidQuote z k j) offset onWindow calibrated gap

/-- The complete finite learned - query reference is transported through every
continuing write and native return. Only reference calibration and full local
margins are supplied; every actual first mark and its probability are derived. -/
theorem trade_native_prefix (E : StateExperiment Ω N n T Λ J)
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
    (mean price : Ω → ℕ → ℝ) (tradeCode : Fin N → Fin 3) (scale : ℝ) (offset : Ω → ℕ → ℝ → ℝ)
    (onWindow : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z t.toNNReal, hyphys z _⟩ (winner z k))
    (calibrated : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k), ∀ j,
      (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ j =
        offset z k t + (fun z k j ↦ if tradeCode j = 0 then scale * (mean z k - price z k)
      else if tradeCode j = 1 then -scale * (mean z k - price z k) else 0) z k j)
    (gap : ∀ z ∈ cap, ∀ k ≤ K, ∀ j, j ≠ winner z k →
      (scoreMod j + scoreMod (winner z k)) *
        transactionError H L entering ‖b‖ mode comparison <
          (fun z k j ↦ if tradeCode j = 0 then scale * (mean z k - price z k)
      else if tradeCode j = 1 then -scale * (mean z k - price z k) else 0) z k (winner z k) -
        (fun z k j ↦ if tradeCode j = 0 then scale * (mean z k - price z k)
      else if tradeCode j = 1 then -scale * (mean z k - price z k) else 0) z k j) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl (winner z k)) := by
  exact consequence_native_prefix E hH y hadapt g hg v defect f clearance b Q hL he hm hc hQ hb hpos
    cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K
    guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies
    (fun z k j ↦ if tradeCode j = 0 then scale * (mean z k - price z k)
      else if tradeCode j = 1 then -scale * (mean z k - price z k) else 0) offset onWindow
        calibrated gap

end
end MindFormal.MarketLearning
