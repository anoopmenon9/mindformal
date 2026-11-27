import MindFormal.Example.BreakGrowCertificate
import MindFormal.Example.BreakDecayCertificate
import MindFormal.Run.RationalRun
set_option linter.style.header false
set_option linter.style.whitespace false
set_option synthInstance.maxSize 4096

/-!
11.12 paragraph 4: the two break members, built from data and carried to the actual run. Two
contents, the answer 0 and the cue 1, one trace (λ = 1), ψ = [z]₊, R = 0, c(r) = r,
D(u,q,v) = u + q/100, M = 1, β = 1/2, σ = 1, g = 1/10, ν = 1/100, α = 1/4, Y = O = x with
ι = ω = 1, no primary delivery, identity response, zero entering values, eight independent
innovations; the break holds u₁ = 1, u₀ = 0 with no focus; entering x₀ = 1/10, x₁ = 1/5, r₁ = 1/2,
the answer's trace 1/100, every relation zero but W₀₁ (1/10 in the growth member, 1/2 in the decay
member). The certificates (`Example/BreakGrowCertificate`, `Example/BreakDecayCertificate`) put
each member's own reference in a tube; the held corridor carries it to the actual run at a noise
chosen so that its error is 10⁻⁵, the actual native focus pulse zero throughout.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory RationalMind
open scoped NNReal

/-- 11.12: the break members' corridor error, 10⁻⁵. -/
def breakError : ℚ := 1/100000

/-- 11.12: the complete raw input of content i in the actual state of a run at time t, its drive
read at the actual input and pulse. -/
def actualInput {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
    [Fintype Λ] [Fintype J] (S : PhysicalBrownianData Ω N n T Λ J) (z : Ω) (t : ℝ) (i : Fin N) :
    ℝ :=
  let G := S.globalData z
  rawInput (fun j ↦ S.data.drive (G.input t j) (G.pulse t j) (mindValue (G.state t) j))
    (fun j ↦ S.data.residue (mindTrace (G.state t) j)) (mindRelation (G.state t))
    (mindActivity (G.state t)) i

/-- 11.12: the facts a break member's data and certificate must pass, decided by the kernel. -/
structure BreakFacts (D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8))
    (C : Certificate 2 1 (Fin 1) (Fin 1)) : Prop where
  admissible : D.Admissible
  wellPosed : D.WellPosed
  checked : D.check C = true
  sensed : D.sensed = Finset.univ
  load : 0 < D.loadMax
  focus : ∀ p ∈ D.schedule, ∀ i, p.focus i = if (none : Option (Fin 2)) = some i then 1 else 0
  held : D.heldCheck C breakError none = true
  unaware : ∀ k < D.schedule.length,
    D.upperAt C k (.inr (.inl 0)) + breakError < D.awarenessBar
  input : ∀ p ∈ D.schedule, p.input 0 = [0] ∧ p.input 1 = [1]
  length : D.schedule.length = 8
  breaks7 : D.breaks 7 = 3/4
  breaks8 : D.breaks 8 = 1
  drive : D.driveInput = 1 ∧ D.driveFocus = 1/100
  residue : ∀ l, D.residue l = 0

theorem breakGrow_facts : BreakFacts breakGrowRational breakGrowCertificate where
  admissible := breakGrowRational_admissible
  wellPosed := breakGrowRational_wellPosed
  checked := breakGrowCertificate_check
  sensed := by decide +kernel
  load := by decide +kernel
  focus := by decide +kernel
  held := by decide +kernel
  unaware := by decide +kernel
  input := by decide +kernel
  length := by decide +kernel
  breaks7 := by decide +kernel
  breaks8 := by decide +kernel
  drive := by decide +kernel
  residue := by decide +kernel

theorem breakDecay_facts : BreakFacts breakDecayRational breakDecayCertificate where
  admissible := breakDecayRational_admissible
  wellPosed := breakDecayRational_wellPosed
  checked := breakDecayCertificate_check
  sensed := by decide +kernel
  load := by decide +kernel
  focus := by decide +kernel
  held := by decide +kernel
  unaware := by decide +kernel
  input := by decide +kernel
  length := by decide +kernel
  breaks7 := by decide +kernel
  breaks8 := by decide +kernel
  drive := by decide +kernel
  residue := by decide +kernel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 11.12 paragraph 4: a break member as an admitted experiment, from its data at the held noise. -/
def breakExperiment {D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)}
    {C : Certificate 2 1 (Fin 1) (Fin 1)} (hF : BreakFacts D C) (G : EquationGround Ω (Fin 8))
    (hG : CompletedEquationGround G) : AdmittedExperiment Ω 2 1 (Fin 1) (Fin 1) (Fin 8) :=
  D.heldExperiment hF.admissible hF.wellPosed hF.sensed C (E := breakError)
    (by norm_num [breakError]) hF.load G hG

/-- 11.12 paragraph 4: THE BREAK MEMBER'S EVENT. On an event of mass at least 99/100: at every
time of [0,1] the answer's actual activity is below the awareness bar and no content has a native
focus pulse; on [0,1) the world input is u₀ = 0, u₁ = 1; at time 0 the state is the data's start;
and at 3/4 every coordinate of the actual state is within ρ₆ + 10⁻⁵ of the certificate's value at
the end of piece 6. -/
theorem breakMember_event {D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)}
    {C : Certificate 2 1 (Fin 1) (Fin 1)} (hF : BreakFacts D C) (G : EquationGround Ω (Fin 8))
    (hG : CompletedEquationGround G) :
    let S := (breakExperiment hF G hG).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧
      ∀ z ∈ good,
        (∀ t ∈ Icc (0 : ℝ) 1, mindActivity ((S.globalData z).state t) 0 < D.awarenessBar ∧
          (S.globalData z).pulse t = 0) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, (S.globalData z).input t = ![0, 1]) ∧
        (S.globalData z).state 0 = (fun c ↦ (D.start c : ℝ)) ∧
        ∀ v, |(S.globalData z).state (3/4) v - D.endValue C 6 v| ≤ (C.at 6).ρ + breakError := by
  intro S
  have hD := hF.admissible
  have hW := hF.wellPosed
  have hH : (D.horizon hW : ℝ) = 1 := by
    change ((D.breaks D.schedule.length : ℚ) : ℝ) = 1
    rw [hF.length, hF.breaks8]; norm_num
  obtain ⟨good, hmeas, hmass, hgood⟩ := D.held_event hD hW hF.sensed hF.checked
    (E := breakError) (by norm_num [breakError]) (by norm_num [breakError]) hF.load none hF.focus
    hF.held G hG
  refine ⟨good, hmeas, ?_, fun z hz ↦ ?_⟩
  · have := eight_source_failure (by rw [hH]; norm_num) (by rw [hH]; norm_num)
    linarith
  obtain ⟨h0, ht⟩ := hgood z hz
  have hIcc {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : t ∈ Icc 0 (D.horizon hW : ℝ) := by rw [hH]; exact h
  refine ⟨fun t htt ↦ ⟨?_, ?_⟩, fun t htt ↦ ?_, h0, fun v ↦ ?_⟩
  · have hm : 0 < D.schedule.length := by rw [hF.length]; norm_num
    obtain ⟨k, hk, hkt⟩ := D.exists_piece (t := t) (hIcc htt) hm
    have hc := ((D.near_reference_coordinates hD hW hF.checked hk ((S.globalData z).state t)
      (ht t (hIcc htt)).1).1 hkt (.inr (.inl 0))).2
    have hu : ((D.upperAt C k (.inr (.inl 0)) + breakError : ℚ) : ℝ) < D.awarenessBar := by
      exact_mod_cast hF.unaware k hk
    push_cast at hu
    change (S.globalData z).state t (.inr (.inl 0)) < _
    linarith
  · refine (ht t (hIcc htt)).2.1.trans ?_
    funext i
    simp [heldMode]
  · refine (ht t ⟨htt.1, htt.2.le.trans_eq hH.symm⟩).2.2.trans ?_
    have hm : t ∈ Ico (0 : ℝ) (D.breaks D.schedule.length) := by
      rw [hF.length, hF.breaks8]; push_cast; exact htt
    obtain ⟨k, hk, hkt⟩ := D.exists_piece_Ico hm
    change schedRead inputRead D.schedule 0 t = _
    rw [D.schedRead_on_piece inputRead hW hk hkt]
    have hp : D.pieceAt k ∈ D.schedule := by
      simp only [pieceAt, List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact List.getElem_mem hk
    obtain ⟨h0', h1'⟩ := hF.input _ hp
    funext i
    fin_cases i <;> simp [inputRead, h0', h1', reval]
  · have hk : 6 < D.schedule.length := by rw [hF.length]; norm_num
    have h34 : (3/4 : ℝ) = D.breaks (6 + 1) := by rw [hF.breaks7]; norm_num
    have hc := (D.near_reference_coordinates hD hW hF.checked hk ((S.globalData z).state (3/4))
      (ht (3/4) (hIcc ⟨by norm_num, by norm_num⟩)).1).2 h34 v
    exact hc

/-- 11.12 paragraph 4: the answer's complete raw input in a break member's actual state at a time
where the input is u₀ = 0, u₁ = 1 and no focus is the sum of its incoming links times their
senders' activities (no drive, no residue); the cue's is one more than its own. -/
theorem breakMember_input {D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)}
    {C : Certificate 2 1 (Fin 1) (Fin 1)} (hF : BreakFacts D C) (G : EquationGround Ω (Fin 8))
    (hG : CompletedEquationGround G) (z : Ω) (t : ℝ)
    (hu : ((breakExperiment hF G hG).data.toPhysicalBrownianData.globalData z).input t = ![0, 1])
    (hq : ((breakExperiment hF G hG).data.toPhysicalBrownianData.globalData z).pulse t = 0) :
    actualInput (breakExperiment hF G hG).data.toPhysicalBrownianData z t 0 =
        ∑ j, ((breakExperiment hF G hG).data.toPhysicalBrownianData.globalData z).state t
          (.inl (0, j)) *
          ((breakExperiment hF G hG).data.toPhysicalBrownianData.globalData z).state t
          (.inr (.inl j)) ∧
      actualInput (breakExperiment hF G hG).data.toPhysicalBrownianData z t 1 =
        1 + ∑ j, ((breakExperiment hF G hG).data.toPhysicalBrownianData.globalData z).state t
          (.inl (1, j)) *
          ((breakExperiment hF G hG).data.toPhysicalBrownianData.globalData z).state t
          (.inr (.inl j)) := by
  have hdr := hF.drive
  have hdrive (u q : ℝ) (v : Fin 1 → Fin 1 → ℝ) :
      (breakExperiment hF G hG).data.toPhysicalBrownianData.data.drive u q v = u + q / 100 := by
    change (D.driveInput : ℝ) * u + (D.driveFocus : ℝ) * q = _
    rw [hdr.1, hdr.2]; push_cast; ring
  have hres (r : Fin 1 → ℝ) :
      (breakExperiment hF G hG).data.toPhysicalBrownianData.data.residue r = 0 := by
    change ∑ l, ((D.residue l : ℚ) : ℝ) * r l = 0
    simp [hF.residue]
  unfold actualInput rawInput
  simp only [hdrive, hres, hu, hq]
  constructor <;> simp [mindRelation, mindActivity]

/-- 11.12: the lower end of Σⱼ W_ij·x_j at a state within ρ₆ + 10⁻⁵ of the end of piece 6. -/
def breakLinkLower (D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8))
    (C : Certificate 2 1 (Fin 1) (Fin 1)) (i : Fin 2) : ℚ :=
  let r := (C.at 6).ρ + breakError
  ∑ j : Fin 2, (D.endValue C 6 (.inl (i, j)) * D.endValue C 6 (.inr (.inl j)) -
    r * (|D.endValue C 6 (.inl (i, j))| + |D.endValue C 6 (.inr (.inl j))|) - r * r)

/-- 11.12: the upper end of the same sum. -/
def breakLinkUpper (D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8))
    (C : Certificate 2 1 (Fin 1) (Fin 1)) (i : Fin 2) : ℚ :=
  let r := (C.at 6).ρ + breakError
  ∑ j : Fin 2, (D.endValue C 6 (.inl (i, j)) * D.endValue C 6 (.inr (.inl j)) +
    r * (|D.endValue C 6 (.inl (i, j))| + |D.endValue C 6 (.inr (.inl j))|) + r * r)

/-- 11.12: Σⱼ W_ij·x_j of a state within ρ₆ + 10⁻⁵ of the end of piece 6 lies between the two
ends. -/
theorem breakLink_bounds (D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8))
    (C : Certificate 2 1 (Fin 1) (Fin 1)) (y : MindState (Fin 2) 1 (Fin 1) (Fin 1))
    (hy : ∀ v, |y v - D.endValue C 6 v| ≤ (C.at 6).ρ + breakError) (i : Fin 2) :
    (breakLinkLower D C i : ℝ) ≤ ∑ j, y (.inl (i, j)) * y (.inr (.inl j)) ∧
      ∑ j, y (.inl (i, j)) * y (.inr (.inl j)) ≤ breakLinkUpper D C i := by
  have hm (j : Fin 2) := mul_near (hy (.inl (i, j))) (hy (.inr (.inl j)))
  simp only [breakLinkLower, breakLinkUpper]
  push_cast
  constructor
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    have := (abs_le.mp (hm j)).1
    linarith
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    have := (abs_le.mp (hm j)).2
    linarith

/-- 11.12: the growth member's decided margins: the answer's link sum at 3/4 is above its entering
1/50, the cue's above zero. -/
theorem breakGrow_margins : 1/50 < breakLinkLower breakGrowRational breakGrowCertificate 0 ∧
    0 < breakLinkLower breakGrowRational breakGrowCertificate 1 := by decide +kernel

/-- 11.12: the decay member's decided margin: the answer's link sum at 3/4 is below its entering
1/10. -/
theorem breakDecay_margin : breakLinkUpper breakDecayRational breakDecayCertificate 0 < 1/10 := by
  decide +kernel

/-- 11.12 paragraph 4, THE GROWTH MEMBER on the actual run: on an event of probability at least
99/100, throughout [0,1] the answer is unaware and nothing is attended, the world holds u₀ = 0,
u₁ = 1 on [0,1), and at 3/4 the answer's complete raw input is above its entering 1/50 while the
rest of its pool, σ + ψ(I₁), is above its entering value too. -/
theorem breakGrow_witness (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (breakExperiment breakGrow_facts G hG).data.toPhysicalBrownianData
      (∀ t ∈ Icc (0 : ℝ) 1, mindActivity ((S.globalData z).state t) 0 < S.reads.awarenessBar ∧
        (S.globalData z).pulse t = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, (S.globalData z).input t = ![0, 1]) ∧
      actualInput S z 0 0 = 1/50 ∧ 1/50 < actualInput S z (3/4) 0 ∧
      S.data.activity.σ + S.data.transform.ψ (actualInput S z 0 1) <
        S.data.activity.σ + S.data.transform.ψ (actualInput S z (3/4) 1) := by
  obtain ⟨good, hmeas, hmass, hev⟩ := breakMember_event breakGrow_facts G hG
  refine ⟨good, hmeas, hmass, fun z hz ↦ ?_⟩
  obtain ⟨hact, hinp, h0, h34⟩ := hev z hz
  have hin0 := breakMember_input breakGrow_facts G hG z 0 (hinp 0 ⟨le_rfl, by norm_num⟩)
    (hact 0 ⟨le_rfl, zero_le_one⟩).2
  have hin34 := breakMember_input breakGrow_facts G hG z (3/4) (hinp _ ⟨by norm_num, by norm_num⟩)
    (hact _ ⟨by norm_num, by norm_num⟩).2
  have hb0 := breakLink_bounds _ _ _ h34 0
  have hb1 := breakLink_bounds _ _ _ h34 1
  have hm := breakGrow_margins
  have hm0 : ((1/50 : ℚ) : ℝ) < breakLinkLower breakGrowRational breakGrowCertificate 0 := by
    exact_mod_cast hm.1
  have hm1 : ((0 : ℚ) : ℝ) < breakLinkLower breakGrowRational breakGrowCertificate 1 := by
    exact_mod_cast hm.2
  push_cast at hm0 hm1
  have hs0 : ∀ i j, ((breakExperiment breakGrow_facts G hG).data.toPhysicalBrownianData.globalData
      z).state 0 (.inl (i, j)) = (breakGrowRational.start (.inl (i, j)) : ℝ) := fun i j ↦ by
    rw [h0]
  have hx0 : ∀ j, ((breakExperiment breakGrow_facts G hG).data.toPhysicalBrownianData.globalData
      z).state 0 (.inr (.inl j)) = (breakGrowRational.start (.inr (.inl j)) : ℝ) := fun j ↦ by
    rw [h0]
  refine ⟨hact, hinp, ?_, ?_, ?_⟩
  · rw [hin0.1]
    simp only [Fin.sum_univ_two, hs0, hx0]
    norm_num [breakGrowRational]
  · rw [hin34.1]; linarith [hb0.1]
  · rw [hin0.2, hin34.2]
    set st := ((breakExperiment breakGrow_facts G hG).data.toPhysicalBrownianData.globalData
      z).state with hst
    have hI0 : ∑ j, st 0 (.inl (1, j)) * st 0 (.inr (.inl j)) = 0 := by
      simp only [Fin.sum_univ_two, hs0, hx0]
      norm_num [breakGrowRational]
    rw [hI0]
    change _ + max (1 + 0) 0 < _ + max _ 0
    have : (1 : ℝ) + 0 < 1 + ∑ j, st (3/4) (.inl (1, j)) * st (3/4) (.inr (.inl j)) := by
      linarith [hb1.1]
    rw [max_eq_left (by norm_num), max_eq_left (by linarith)]
    linarith

/-- 11.12 paragraph 4, THE DECAY MEMBER on the actual run: on an event of probability at least
99/100, throughout [0,1] the answer is unaware and nothing is attended, the world holds u₀ = 0,
u₁ = 1 on [0,1), and at 3/4 the answer's complete raw input is below its entering 1/10. -/
theorem breakDecay_witness (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (breakExperiment breakDecay_facts G hG).data.toPhysicalBrownianData
      (∀ t ∈ Icc (0 : ℝ) 1, mindActivity ((S.globalData z).state t) 0 < S.reads.awarenessBar ∧
        (S.globalData z).pulse t = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, (S.globalData z).input t = ![0, 1]) ∧
      actualInput S z 0 0 = 1/10 ∧ actualInput S z (3/4) 0 < 1/10 := by
  obtain ⟨good, hmeas, hmass, hev⟩ := breakMember_event breakDecay_facts G hG
  refine ⟨good, hmeas, hmass, fun z hz ↦ ?_⟩
  obtain ⟨hact, hinp, h0, h34⟩ := hev z hz
  have hin0 := breakMember_input breakDecay_facts G hG z 0 (hinp 0 ⟨le_rfl, by norm_num⟩)
    (hact 0 ⟨le_rfl, zero_le_one⟩).2
  have hin34 := breakMember_input breakDecay_facts G hG z (3/4)
    (hinp _ ⟨by norm_num, by norm_num⟩) (hact _ ⟨by norm_num, by norm_num⟩).2
  have hb0 := breakLink_bounds _ _ _ h34 0
  have hm0 : (breakLinkUpper breakDecayRational breakDecayCertificate 0 : ℝ) <
      ((1/10 : ℚ) : ℝ) := by
    exact_mod_cast breakDecay_margin
  push_cast at hm0
  refine ⟨hact, hinp, ?_, ?_⟩
  · rw [hin0.1]
    simp only [Fin.sum_univ_two, h0]
    norm_num [breakDecayRational]
  · rw [hin34.1]; linarith [hb0.2]

end
end MindFormal
