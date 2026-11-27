import MindFormal.Chapters.Ch15.CostlyRefusal
import MindFormal.Chapters.Ch15.ConsequenceWindows
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal ENNReal

/-- A delivered cost larger than the full forecast correction supplies IX3.5's
positive surprise. It bounds the actual received packet before III's response. -/
theorem delivered_cost_surprise {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (a : T) (b : Fin n) (t minimum : ℝ)
    (receipt : minimum + |∑ j, (assembledPresenceRate G.data (G.state t) j -
      G.data.presence (mindTrace (G.state t) j) / G.data.τ a) * G.v t j b a| ≤
        G.data.reward (G.input t) b) :
    minimum ≤ assembledResidual G.data (G.input t) (G.state t) a b := by
  dsimp [assembledResidual]
  dsimp [PhysicalGlobalData.v] at receipt
  linarith [neg_abs_le (∑ j, (assembledPresenceRate G.data (G.state t) j -
    G.data.presence (mindTrace (G.state t) j) / G.data.τ a) * mindValue (G.state t) j b a)]

/-- Both held phases use the complete squared pattern, including primary
contents. The presentation's zero delivery decays each bank at its own rate. -/
theorem held_training_presentation {N : ℕ} (F : Fin N → ℝ) (eta tau packet learn showTime : ℝ)
    (full : ∑ j, F j ^ 2 ≠ 0) (i : Fin N) :
    heldValueMap F eta tau 0 showTime (heldValueMap F eta tau packet learn 0) i =
      F i * tau * packet / (∑ j, F j ^ 2) *
        (1 - Real.exp (-(eta * (∑ j, F j ^ 2) / tau) * learn)) *
          Real.exp (-(eta * (∑ j, F j ^ 2) / tau) * showTime) := by
  classical
  have hc : (∑ j, F j * heldValueMap F eta tau packet learn 0 j) =
      tau * packet * (1 - Real.exp (-(eta * (∑ j, F j ^ 2) / tau) * learn)) := by
    dsimp [heldValueMap]
    simp only [mul_zero, Finset.sum_const_zero, sub_zero, zero_add]
    calc
      _ = (∑ j, F j ^ 2) / (∑ j, F j ^ 2) *
          (tau * packet * (1 - Real.exp (-(eta * (∑ j, F j ^ 2) / tau) * learn))) := by
        rw [Finset.sum_div, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [div_self full, one_mul]
  rw [heldValueMap, hc]
  unfold heldValueMap
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_add, zero_sub]
  ring

def learnedConsequence (ell chi tau calibration square eta learn showTime : ℝ) : ℝ :=
  ell * chi * tau * calibration / square *
    (1 - Real.exp (-(eta * square / tau) * learn)) *
      Real.exp (-(eta * square / tau) * showTime)

theorem learned_consequence_positive {ell chi tau calibration square eta learn : ℝ}
    (hl : 0 < ell) (hc : 0 < chi) (ht : 0 < tau) (hv : 0 < calibration)
    (hs : 0 < square) (he : 0 < eta) (hh : 0 < learn) (showTime : ℝ) :
    0 < learnedConsequence ell chi tau calibration square eta learn showTime := by
  apply mul_pos (mul_pos (div_pos (by positivity) hs) ?_) (Real.exp_pos _)
  rw [sub_pos, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (mul_pos he hs) ht)) hh

/-- IX3.2 from the two computed phases, with unequal rates and no reset of
shared contents between training and presentation. -/
theorem acquired_refusal_contrast {N : ℕ} (F : Fin N → ℝ) (accept refuse : Fin N)
    (pay cost tau vp vc ep ec learn showTime share disparity : ℝ)
    (full : ∑ j, F j ^ 2 ≠ 0) (absent : F refuse = 0) :
    (cost * (heldValueMap F ec tau 0 showTime
        (heldValueMap F ec tau (vc * disparity) learn 0) accept -
      heldValueMap F ec tau 0 showTime
        (heldValueMap F ec tau (vc * disparity) learn 0) refuse) -
    pay * (heldValueMap F ep tau 0 showTime
        (heldValueMap F ep tau (vp * share) learn 0) accept -
      heldValueMap F ep tau 0 showTime
        (heldValueMap F ep tau (vp * share) learn 0) refuse)) =
      learnedConsequence cost (F accept) tau vc (∑ j, F j ^ 2) ec learn showTime * disparity -
        learnedConsequence pay (F accept) tau vp (∑ j, F j ^ 2) ep learn showTime * share := by
  rw [held_training_presentation F ec tau (vc * disparity) learn showTime full accept,
    held_training_presentation F ec tau (vc * disparity) learn showTime full refuse,
    held_training_presentation F ep tau (vp * share) learn showTime full accept,
    held_training_presentation F ep tau (vp * share) learn showTime full refuse, absent]
  dsimp [learnedConsequence]
  ring

open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A learned aversive consequence beating payment and complete support
produces the first costly refusal, with all finite - prefix errors derived. -/
theorem refusal_native_prefix (E : StateExperiment Ω N n T Λ J)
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
    (benefit adverse support : Ω → ℕ → Fin N → ℝ) (pay cost : ℝ)
 (offset : Ω → ℕ → ℝ → ℝ)
    (onWindow : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z t.toNNReal, hyphys z _⟩ (winner z k))
    (calibrated : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k), ∀ j,
      (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ j =
        offset z k t + (fun z k j ↦ support z k j + pay * benefit z k j - cost * adverse z k j) z
          k j)
    (gap : ∀ z ∈ cap, ∀ k ≤ K, ∀ j, j ≠ winner z k →
      pay * (benefit z k j - benefit z k (winner z k)) +
        support z k j - support z k (winner z k) +
        (scoreMod j + scoreMod (winner z k)) *
          transactionError H L entering ‖b‖ mode comparison <
        cost * (adverse z k j - adverse z k (winner z k))) :    ∃ good : Set Ω, MeasurableSet
          good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl (winner z k)) := by
  apply consequence_native_prefix E hH y hadapt g hg v defect f clearance b Q hL he hm hc hQ hb
    hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys
    c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies
    (fun z k j ↦ support z k j + pay * benefit z k j - cost * adverse z k j) offset onWindow
      calibrated
  intro z hz k hk j hj
  have h := gap z hz k hk j hj
  linarith

/-- The corresponding calibrated cash - only control takes acceptance as its
first native act when the payment beats complete support and race errors. -/
theorem cash_native_prefix (E : StateExperiment Ω N n T Λ J) (accept : Fin N)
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
    (lo hi : Ω → ℕ → ℝ)
    (htimes : ∀ z ∈ cap, ∀ k ≤ K, 0 ≤ lo z k ∧ lo z k ≤ hi z k ∧ hi z k ≤ H)
    (hreleases : ∀ z ∈ cap, ∀ k ≤ K,
      windowRelease (hi z) ((E.supportHistory z).pause c) k ≤ hi z k)
    (before : ∀ z ∈ cap, ∀ k ≤ K,
      ∀ t ∈ Ico (windowRelease (lo z) ((E.supportHistory z).pause c) k) (lo z k), ∀ j,
      (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, hyphys z _⟩ j +
        guardMod j * transactionError H L entering ‖b‖ mode comparison < 0)
    (qualifies : ∀ z ∈ cap, ∀ k ≤ K,
      guardMod (accept) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z (hi z k).toNNReal, hyphys z _⟩ (accept))
    (support : Ω → ℕ → Fin N → ℝ) (share : Ω → ℕ → ℝ) (pay : ℝ)
 (offset : Ω → ℕ → ℝ → ℝ)
    (onWindow : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      guardMod (accept) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z t.toNNReal, hyphys z _⟩ (accept))
    (calibrated : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k), ∀ j,
      (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ j =
        offset z k t + (fun z k j ↦ support z k j + if j = accept then pay * share z k else 0) z
          k j)
    (gap : ∀ z ∈ cap, ∀ k ≤ K, ∀ j, j ≠ accept →
      support z k j - support z k accept + (scoreMod j + scoreMod accept) *
        transactionError H L entering ‖b‖ mode comparison < pay * share z k) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl (accept)) := by
  classical
  apply consequence_native_prefix E hH y hadapt g hg v defect f clearance b Q hL he hm hc hQ hb
    hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys
    c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi (fun _ _ ↦ accept) htimes hreleases
    before qualifies (fun z k j ↦ support z k j + if j = accept then pay * share z k else 0)
      offset onWindow calibrated
  intro z hz k hk j hj
  have hh := gap z hz k hk j hj
  simp only [ite_true, ite_eq_right hj]
  linarith

/-- The positive cost credit in IX3.5 is derived from received packets
and the complete endogenous forecast correction before integrating III. -/
theorem receipt_produces_refusal_bound (G : PhysicalGlobalData N 2 T Λ)
    (a : T) (accept refuse : Fin N) (pay cost : ℝ) {h H : ℝ}
    (hh : 0 ≤ h) (hH : h ≤ H) {Cm Cp Km Kp showLoss support noise : ℝ}
    (hp : 0 ≤ pay) (hc : 0 ≤ cost) (heta : ∀ b, 0 ≤ G.data.η b) (hCm : 0 ≤ Cm) (hKm : 0 ≤ Km)
      (hKp : 0 ≤ Kp)
    (presence : ∀ t ∈ Icc (0 : ℝ) h, Cm ≤ G.p t accept - G.p t refuse ∧
      G.p t accept - G.p t refuse ≤ Cp)
    (identity : G.data.response = id)
    (receipt : ∀ t ∈ Icc (0 : ℝ) h,
      Km + |∑ j, (assembledPresenceRate G.data (G.state t) j -
        G.data.presence (mindTrace (G.state t) j) / G.data.τ a) * G.v t j 1 a| ≤
          G.data.reward (G.input t) 1)
    (payment : ∀ t ∈ Icc (0 : ℝ) h,
      G.data.reward (G.input t) 0 + |∑ j, (assembledPresenceRate G.data (G.state t) j -
        G.data.presence (mindTrace (G.state t) j) / G.data.τ a) * G.v t j 0 a| ≤ Kp)
    (after : -showLoss ≤ ∫ t in h..H, refusalDrift G a accept refuse pay cost t)
    (hx : G.x H accept - G.x H refuse ≤ support)
    (hn : |refusalNoise G a accept refuse pay cost H| ≤ noise) :
    refusalValue G a accept refuse pay cost 0 + h *
      (cost * G.data.η 1 * Cm * Km - pay * G.data.η 0 * Cp * Kp) -
        showLoss - support - noise ≤
      G.x H refuse - G.x H accept + refusalValue G a accept refuse pay cost H := by
  apply refusal_receipt_bound G a accept refuse pay cost hh hH hp hc heta hCm hKm hKp presence
    ?_ after hx hn
  intro t ht
  rw [identity]
  constructor
  · exact delivered_cost_surprise G a 1 t Km (receipt t ht)
  · have hr := payment t ht
    dsimp [assembledResidual]
    dsimp [PhysicalGlobalData.v] at hr
    linarith [le_abs_self (∑ j, (assembledPresenceRate G.data (G.state t) j -
      G.data.presence (mindTrace (G.state t) j) / G.data.τ a) * mindValue (G.state t) j 0 a)]

/-- The native mark is the explicitly coded refusing response, giving up
a strictly positive payment available at acceptance. -/
theorem costly_refusal_native (E : StateExperiment Ω N n T Λ J) (accept refuse : Fin N)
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
    (lo hi : Ω → ℕ → ℝ) 
    (htimes : ∀ z ∈ cap, ∀ k ≤ K, 0 ≤ lo z k ∧ lo z k ≤ hi z k ∧ hi z k ≤ H)
    (hreleases : ∀ z ∈ cap, ∀ k ≤ K,
      windowRelease (hi z) ((E.supportHistory z).pause c) k ≤ hi z k)
    (before : ∀ z ∈ cap, ∀ k ≤ K,
      ∀ t ∈ Ico (windowRelease (lo z) ((E.supportHistory z).pause c) k) (lo z k), ∀ j,
      (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, hyphys z _⟩ j +
        guardMod j * transactionError H L entering ‖b‖ mode comparison < 0)
    (qualifies : ∀ z ∈ cap, ∀ k ≤ K,
      guardMod refuse * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z (hi z k).toNNReal, hyphys z _⟩ refuse)
    (benefit adverse support : Ω → ℕ → Fin N → ℝ) (pay cost : ℝ)
 (offset : Ω → ℕ → ℝ → ℝ)
    (onWindow : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k),
      guardMod refuse * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z t.toNNReal, hyphys z _⟩ refuse)
    (share : Ω → ℕ → ℝ) (foregone : ∀ z ∈ cap, ∀ k ≤ K, 0 < share z k)
    (payoff : ∀ z ∈ cap, ∀ k ≤ K,
      benefit z k accept = share z k ∧ benefit z k refuse = 0)
    (calibrated : ∀ z ∈ cap, ∀ k ≤ K, ∀ t ∈ Icc (lo z k) (hi z k), ∀ j,
      (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ j =
        offset z k t + (fun z k j ↦ support z k j + pay * benefit z k j - cost * adverse z k j) z
          k j)
    (gap : ∀ z ∈ cap, ∀ k ≤ K, ∀ j, j ≠ refuse →
      pay * (benefit z k j - benefit z k refuse) +
        support z k j - support z k refuse +
        (scoreMod j + scoreMod refuse) *
          transactionError H L entering ‖b‖ mode comparison <
        cost * (adverse z k j - adverse z k refuse)) :
    (∀ z ∈ cap, ∀ k ≤ K, benefit z k refuse < benefit z k accept) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (lo z k) (hi z k),
        E.supportRecord H c k z = (t,Sum.inl refuse) := by
  constructor
  · intro z hz k hk
    rw [(payoff z hz k hk).1, (payoff z hz k hk).2]
    exact foregone z hz k hk
  · exact refusal_native_prefix E hH y hadapt g hg v defect f clearance b Q hL he hm hc hQ hb hpos
      cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K
      guardMod scoreMod hgm hsm guardLip scoreLip lo hi (fun _ _ ↦ refuse) htimes hreleases
      before qualifies benefit adverse support pay cost offset onWindow calibrated gap

end
end MindFormal.Transactions
