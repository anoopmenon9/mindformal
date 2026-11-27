import MindFormal.Example.RecallEarlyCertificate
import MindFormal.Example.RecallLateCertificate
import MindFormal.Run.RationalRun
import MindFormal.Chapters.Ch07.ClauseProofs
set_option linter.style.header false
set_option linter.style.whitespace false
set_option synthInstance.maxSize 4096

/-!
RC2 paragraph 1's control, built from data and carried to the actual run. RC1's neutral
two-content family with c ≡ 0 (no relation is ever written) and zero residue: the target 0 and the
cue 1, one trace (λ = 1), ψ = [z]₊, D(u,q,v) = u + q, M = 1, β = 1/2, σ = ν = 1, g = 1/100,
Y = O = x with bars two and three, eight independent innovations; every relation starts at zero,
activities and traces at 1/100, values at zero. A joint presentation of input four for 1/2, a blank,
then a cue-only probe of input one for 1/8. The early member's blank is 1/8, the late member's 1/2;
the awareness level is 133/1000. The certificates (`Example/RecallEarlyCertificate`,
`Example/RecallLateCertificate`) put each member's own reference in a tube; the held corridor
carries it to the actual run at error 10⁻⁵, with no native focus.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory RationalMind
open scoped NNReal

/-- RC2: the control members' corridor error, 10⁻⁵. -/
def controlError : ℚ := 1/100000

/-- RC2: the facts a control member's data and certificate pass, decided by the kernel: m pieces,
the probe from piece kp at time p to the horizon p + 1/8. -/
structure ControlFacts (D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8))
    (C : Certificate 2 1 (Fin 1) (Fin 1)) (m kp : ℕ) (p : ℚ) : Prop where
  admissible : D.Admissible
  wellPosed : D.WellPosed
  checked : D.check C = true
  sensed : D.sensed = Finset.univ
  load : 0 < D.loadMax
  focus : ∀ q ∈ D.schedule, ∀ i, q.focus i = if (none : Option (Fin 2)) = some i then 1 else 0
  held : D.heldCheck C controlError none = true
  length : D.schedule.length = m
  kp_lt : kp < m
  probeStart : D.breaks kp = p
  probeNext : p < D.breaks (kp + 1)
  probeEnd : D.breaks m = p + 1/8
  horizon_pos : 0 < D.breaks m
  horizon_le : D.breaks m ≤ 9/4
  presence : ∀ l, D.presence l = 0
  residue : ∀ l, D.residue l = 0
  drive : D.driveInput = 1 ∧ D.driveFocus = 1
  startRel : ∀ i j, D.start (.inl (i, j)) = 0
  probeInput : ∀ k < m, p < D.breaks (k + 1) → (D.pieceAt k).input 1 = [1]

theorem recallEarly_facts :
    ControlFacts recallEarlyRational recallEarlyCertificate 11 8 (5/8) where
  admissible := recallEarlyRational_admissible
  wellPosed := recallEarlyRational_wellPosed
  checked := recallEarlyCertificate_check
  sensed := by decide +kernel
  load := by decide +kernel
  focus := by decide +kernel
  held := by decide +kernel
  length := by decide +kernel
  kp_lt := by norm_num
  probeStart := by decide +kernel
  probeNext := by decide +kernel
  probeEnd := by decide +kernel
  horizon_pos := by decide +kernel
  horizon_le := by decide +kernel
  presence := by decide +kernel
  residue := by decide +kernel
  drive := by decide +kernel
  startRel := by decide +kernel
  probeInput := by decide +kernel

theorem recallLate_facts :
    ControlFacts recallLateRational recallLateCertificate 13 10 1 where
  admissible := recallLateRational_admissible
  wellPosed := recallLateRational_wellPosed
  checked := recallLateCertificate_check
  sensed := by decide +kernel
  load := by decide +kernel
  focus := by decide +kernel
  held := by decide +kernel
  length := by decide +kernel
  kp_lt := by norm_num
  probeStart := by decide +kernel
  probeNext := by decide +kernel
  probeEnd := by decide +kernel
  horizon_pos := by decide +kernel
  horizon_le := by decide +kernel
  presence := by decide +kernel
  residue := by decide +kernel
  drive := by decide +kernel
  startRel := by decide +kernel
  probeInput := by decide +kernel

/-- RC2: the early member's decided margin: on the probe's first piece the target's tube, less
10⁻⁵, is above the awareness level. -/
theorem recallEarly_margin : recallEarlyRational.awarenessBar + controlError ≤
    recallEarlyRational.lowerAt recallEarlyCertificate 8 (.inr (.inl 0)) := by decide +kernel

/-- RC2: the late member's decided margin: on every piece ending after the probe's onset the
target's tube, plus 10⁻⁵, is below the awareness level. -/
theorem recallLate_margin : ∀ k < recallLateRational.schedule.length,
    1 < recallLateRational.breaks (k + 1) →
    recallLateRational.upperAt recallLateCertificate k (.inr (.inl 0)) + controlError <
      recallLateRational.awarenessBar := by decide +kernel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- RC2: a control member as an admitted experiment, from its data at the held noise. -/
def controlExperiment {D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)}
    {C : Certificate 2 1 (Fin 1) (Fin 1)} {m kp : ℕ} {p : ℚ} (hF : ControlFacts D C m kp p)
    (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 2 1 (Fin 1) (Fin 1) (Fin 8) :=
  D.heldExperiment hF.admissible hF.wellPosed hF.sensed C (E := controlError)
    (by norm_num [controlError]) hF.load G hG

/-- RC2: the control member's event: mass at least 99/100, the actual state within 10⁻⁵ of the
data's own reference on the whole horizon. -/
theorem controlMember_event {D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)}
    {C : Certificate 2 1 (Fin 1) (Fin 1)} {m kp : ℕ} {p : ℚ} (hF : ControlFacts D C m kp p)
    (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    let S := (controlExperiment hF G hG).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      ∀ t ∈ Icc 0 (D.horizon hF.wellPosed : ℝ),
        ‖(S.globalData z).state t - (D.reference hF.admissible hF.wellPosed).path.IccExtend
          (D.horizon hF.wellPosed).coe_nonneg t‖ ≤ (controlError : ℝ) := by
  intro S
  obtain ⟨good, hmeas, hmass, hgood⟩ := D.held_event hF.admissible hF.wellPosed hF.sensed
    hF.checked (E := controlError) (by norm_num [controlError]) (by norm_num [controlError])
    hF.load none hF.focus hF.held G hG
  refine ⟨good, hmeas, ?_, fun z hz t ht ↦ ((hgood z hz).2 t ht).1⟩
  have hH0 : 0 < (D.horizon hF.wellPosed : ℝ) := by
    have h : (0 : ℚ) < D.breaks D.schedule.length := by rw [hF.length]; exact hF.horizon_pos
    change (0 : ℝ) < ((D.breaks D.schedule.length : ℚ) : ℝ)
    exact_mod_cast h
  have hH1 : (D.horizon hF.wellPosed : ℝ) ≤ 9/4 := by
    have h : D.breaks D.schedule.length ≤ 9/4 := by rw [hF.length]; exact hF.horizon_le
    change ((D.breaks D.schedule.length : ℚ) : ℝ) ≤ 9/4
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    rwa [show ((9/4 : ℚ) : ℝ) = 9/4 by norm_num] at h'
  have := eight_source_failure hH0 hH1
  linarith

/-- RC2: with presence identically zero no relation is written along a verified reference: a
relation starting at zero is zero at every time of the horizon. -/
theorem LearningReference.relation_zero_presence {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0} (hd : PhysicalCoefficientRegularity d)
    (R : LearningReference d H) (hc : ∀ r, d.presence r = 0) (i j : Fin N)
    (h0 : mindRelation (R.path.IccExtend H.coe_nonneg 0) i j = 0) :
    ∀ t ∈ Icc 0 (H : ℝ), mindRelation (R.path.IccExtend H.coe_nonneg t) i j = 0 := by
  intro t ht
  rw [R.link_formula hd i j ht.1 ht.2, h0]
  have hF (s : ℝ) : R.linkForcing i j s = 0 := by
    simp [LearningReference.linkForcing, writerForcing, hc]
  simp [hF]

/-- RC2: in a control member's own reference every relation is zero at every time. -/
theorem control_relations_zero {D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)}
    {C : Certificate 2 1 (Fin 1) (Fin 1)} {m kp : ℕ} {p : ℚ} (hF : ControlFacts D C m kp p) :
    ∀ t ∈ Icc 0 (D.horizon hF.wellPosed : ℝ), ∀ i j,
      mindRelation ((D.reference hF.admissible hF.wellPosed).path.IccExtend
        (D.horizon hF.wellPosed).coe_nonneg t) i j = 0 := by
  intro t ht i j
  have hc (r : Fin 1 → ℝ) : (D.drift hF.admissible).presence r = 0 := by
    change ∑ l, ((D.presence l : ℚ) : ℝ) * r l = 0
    simp [hF.presence]
  refine (D.reference hF.admissible hF.wellPosed).relation_zero_presence
    (D.physicalRegular hF.admissible) hc i j ?_ t ht
  have h0 : (D.reference hF.admissible hF.wellPosed).path.IccExtend
      (D.horizon hF.wellPosed).coe_nonneg 0 = fun c ↦ (D.start c : ℝ) := by
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ⟨le_rfl, (D.horizon _).coe_nonneg⟩]
    exact learningReference_initial _
  rw [h0]
  change ((D.start (.inl (i, j)) : ℚ) : ℝ) = 0
  rw [hF.startRel]; simp

/-- RC2: in a control member's own reference, at every time of the probe before its end, the
target's competing load (the floor plus the cue's transformed input) is σ + ψ(1) = 2. -/
theorem control_probe_load {D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)}
    {C : Certificate 2 1 (Fin 1) (Fin 1)} {m kp : ℕ} {p : ℚ} (hF : ControlFacts D C m kp p)
    (hσ : D.σ = 1) :
    ∀ s ∈ Ico (p : ℝ) (p + 1/8), (D.reference hF.admissible hF.wellPosed).rest 0 s = 2 := by
  intro s hs
  set R := D.reference hF.admissible hF.wellPosed
  have hm : m = D.schedule.length := hF.length.symm
  have hH : ((D.breaks D.schedule.length : ℚ) : ℝ) = p + 1/8 := by
    have h : D.breaks D.schedule.length = p + 1/8 := by rw [hF.length]; exact hF.probeEnd
    rw [h]; push_cast; ring
  have hp0 : (0 : ℝ) ≤ p := by
    have : (0 : ℚ) ≤ D.breaks kp := by
      have := D.breaks_cast kp
      exact_mod_cast (show (0 : ℝ) ≤ D.breaks kp by
        rw [this]; exact List.sum_nonneg fun x hx ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          exact_mod_cast (hF.wellPosed.dur_pos q (List.mem_of_mem_take hq)).le)
    rw [hF.probeStart] at this; exact_mod_cast this
  obtain ⟨k, hk, hks⟩ := D.exists_piece_Ico (t := s) ⟨hp0.trans hs.1, by rw [hH]; exact hs.2⟩
  have hkp : (p : ℝ) < D.breaks (k + 1) := lt_of_le_of_lt hs.1 hks.2
  have hin := hF.probeInput k (by rw [hm]; exact hk) (by exact_mod_cast hkp)
  have hfocus : (D.pieceAt k).focus 1 = 0 := by
    have hmem : D.pieceAt k ∈ D.schedule := by
      simp only [pieceAt, List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact List.getElem_mem hk
    simpa using hF.focus _ hmem 1
  have hu : R.input s 1 = 1 := by
    change schedRead inputRead D.schedule 0 s 1 = 1
    rw [D.schedRead_on_piece inputRead hF.wellPosed hk hks]
    simp [inputRead, hin, reval]
  have hq : R.mode s 1 = 0 := by
    change schedRead focusRead D.schedule 0 s 1 = 0
    rw [D.schedRead_on_piece focusRead hF.wellPosed hk hks]
    simp [focusRead, hfocus]
  have hsH : s ∈ Icc 0 (D.horizon hF.wellPosed : ℝ) := by
    refine ⟨hp0.trans hs.1, ?_⟩
    change s ≤ ((D.breaks D.schedule.length : ℚ) : ℝ)
    rw [hH]; exact hs.2.le
  have hW := control_relations_zero hF s hsH
  unfold LearningReference.rest
  rw [show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton]
  change ((D.σ : ℚ) : ℝ) + max (rawInput _ _ _ _ 1) 0 = 2
  unfold rawInput
  have hW1 : ∑ j, mindRelation (R.path.IccExtend (D.horizon hF.wellPosed).coe_nonneg s) 1 j *
      mindActivity (R.path.IccExtend (D.horizon hF.wellPosed).coe_nonneg s) j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hW 1 j, zero_mul]
  have hres : ((D.drift hF.admissible).residue
      (mindTrace (R.path.IccExtend (D.horizon hF.wellPosed).coe_nonneg s) 1)) = 0 := by
    change ∑ l, ((D.residue l : ℚ) : ℝ) * _ = 0
    simp [hF.residue]
  have hdr : (D.drift hF.admissible).drive (R.input s 1) (R.mode s 1)
      (mindValue (R.path.IccExtend (D.horizon hF.wellPosed).coe_nonneg s) 1) = 1 := by
    change ((D.driveInput : ℚ) : ℝ) * R.input s 1 + ((D.driveFocus : ℚ) : ℝ) * R.mode s 1 = 1
    rw [hF.drive.1, hF.drive.2, hu, hq]; norm_num
  simp only [hdr, hres, hW1, hσ]
  norm_num

/-- RC2: the early member on the actual run: on an event of probability at least 99/100 the target's
actual activity reaches the awareness level 133/1000 at the probe's onset 5/8. -/
theorem recallEarly_witness (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (controlExperiment recallEarly_facts G hG).data.toPhysicalBrownianData
      S.reads.awarenessBar ≤ mindActivity ((S.globalData z).state (5/8)) 0 := by
  obtain ⟨good, hm, hmass, hev⟩ := controlMember_event recallEarly_facts G hG
  refine ⟨good, hm, hmass, fun z hz ↦ ?_⟩
  have hF := recallEarly_facts
  have hk : 8 < recallEarlyRational.schedule.length := by rw [hF.length]; norm_num
  have h8 : ((recallEarlyRational.breaks 8 : ℚ) : ℝ) = 5/8 := by
    rw [hF.probeStart]; norm_num
  have h9 : (5/8 : ℝ) ≤ ((recallEarlyRational.breaks (8 + 1) : ℚ) : ℝ) := by
    have := hF.probeNext
    have h' := (Rat.cast_lt (K := ℝ)).mpr this
    rw [show ((5/8 : ℚ) : ℝ) = 5/8 by norm_num] at h'
    exact h'.le
  have hH : (5/8 : ℝ) ∈ Icc 0 (recallEarlyRational.horizon hF.wellPosed : ℝ) := by
    refine ⟨by norm_num, ?_⟩
    change (5/8 : ℝ) ≤ ((recallEarlyRational.breaks recallEarlyRational.schedule.length : ℚ) : ℝ)
    have h := hF.probeEnd
    rw [hF.length, h]; norm_num
  have hc := ((recallEarlyRational.near_reference_coordinates hF.admissible hF.wellPosed
    hF.checked hk _ (hev z hz (5/8) hH)).1 ⟨h8.le, h9⟩ (.inr (.inl 0))).1
  have hmar : ((recallEarlyRational.awarenessBar + controlError : ℚ) : ℝ) ≤
      recallEarlyRational.lowerAt recallEarlyCertificate 8 (.inr (.inl 0)) := by
    exact_mod_cast recallEarly_margin
  push_cast at hmar
  change (recallEarlyRational.awarenessBar : ℝ) ≤ _
  change _ ≤ ((controlExperiment recallEarly_facts G hG).data.toPhysicalBrownianData.globalData
    z).state (5/8) (.inr (.inl 0))
  linarith

/-- RC2: the late member on the actual run: on an event of probability at least 99/100 the
target's actual activity stays below the awareness level 133/1000 throughout the probe [1, 9/8]. -/
theorem recallLate_witness (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (controlExperiment recallLate_facts G hG).data.toPhysicalBrownianData
      ∀ s ∈ Icc (1 : ℝ) (9/8),
        mindActivity ((S.globalData z).state s) 0 < S.reads.awarenessBar := by
  obtain ⟨good, hm, hmass, hev⟩ := controlMember_event recallLate_facts G hG
  refine ⟨good, hm, hmass, fun z hz s hs ↦ ?_⟩
  have hF := recallLate_facts
  have hlen : recallLateRational.schedule.length = 13 := hF.length
  have hend : ((recallLateRational.breaks recallLateRational.schedule.length : ℚ) : ℝ) = 9/8 := by
    rw [hlen, hF.probeEnd]; norm_num
  have hH : s ∈ Icc 0 (recallLateRational.horizon hF.wellPosed : ℝ) := by
    refine ⟨by linarith [hs.1], ?_⟩
    change s ≤ ((recallLateRational.breaks recallLateRational.schedule.length : ℚ) : ℝ)
    rw [hend]; exact hs.2
  -- a piece containing s that ends after the probe's onset
  obtain ⟨k, hk, hks, hk1⟩ : ∃ k < recallLateRational.schedule.length,
      s ∈ Icc ((recallLateRational.breaks k : ℚ) : ℝ) (recallLateRational.breaks (k + 1)) ∧
        1 < recallLateRational.breaks (k + 1) := by
    rcases hs.1.eq_or_lt with h1 | h1
    · refine ⟨10, by rw [hlen]; norm_num, ⟨?_, ?_⟩, hF.probeNext⟩
      · rw [← h1, hF.probeStart]; norm_num
      · rw [← h1]
        have h' := (Rat.cast_lt (K := ℝ)).mpr hF.probeNext
        rw [show ((1 : ℚ) : ℝ) = 1 by norm_num] at h'
        exact h'.le
    · obtain ⟨k, hk, hks⟩ := recallLateRational.exists_piece (t := s) (by rw [hend]; exact
        ⟨by linarith, hs.2⟩) (by rw [hlen]; norm_num)
      refine ⟨k, hk, hks, ?_⟩
      have : (1 : ℝ) < ((recallLateRational.breaks (k + 1) : ℚ) : ℝ) := lt_of_lt_of_le h1 hks.2
      exact_mod_cast this
  have hc := ((recallLateRational.near_reference_coordinates hF.admissible hF.wellPosed
    hF.checked hk _ (hev z hz s hH)).1 hks (.inr (.inl 0))).2
  have hmar : ((recallLateRational.upperAt recallLateCertificate k (.inr (.inl 0)) + controlError :
      ℚ) : ℝ) < recallLateRational.awarenessBar := by
    exact_mod_cast recallLate_margin k hk hk1
  push_cast at hmar
  change _ < (recallLateRational.awarenessBar : ℝ)
  change ((controlExperiment recallLate_facts G hG).data.toPhysicalBrownianData.globalData
    z).state s (.inr (.inl 0)) < _
  linarith

/-- RC2 (RC2.1): with the load fixed a falling support lowers the share, and with the support fixed
and positive a growing load lowers it. -/
theorem share_two_causes {X1 X2 G1 G2 : ℝ} (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) (hG1 : 0 < G1)
    (hG2 : 0 < G2) :
    (X2 < X1 → G2 = G1 → X2 / (X2 + G2) < X1 / (X1 + G1)) ∧
    (0 < X1 → X2 = X1 → G1 < G2 → X2 / (X2 + G2) < X1 / (X1 + G1)) := by
  have hD : 0 < (X1 + G1) * (X2 + G2) := mul_pos (by linarith) (by linarith)
  have hd := share_difference hX1 hX2 hG1 hG2
  constructor
  · intro h1 h2
    have : X2 / (X2 + G2) - X1 / (X1 + G1) < 0 := by
      rw [hd, div_lt_iff₀ hD, zero_mul, h2]; nlinarith
    linarith
  · intro h0 h1 h2
    have : X2 / (X2 + G2) - X1 / (X1 + G1) < 0 := by
      rw [hd, div_lt_iff₀ hD, zero_mul, h1]; nlinarith
    linarith

end
end MindFormal
