import MindFormal.Example.SearchCloseCertificate
import MindFormal.Example.SearchWidenCertificate
import MindFormal.Run.RationalRun
import MindFormal.Chapters.Ch06.ClauseProofs
set_option linter.style.header false
set_option linter.style.whitespace false
set_option synthInstance.maxSize 4096

/-!
11.10 paragraph 6: two search members, built from data and carried to the actual run. Two
contents, the sought 0 and the cue 1, one trace (λ = 1/100), ψ = [z]₊, R = 0, c(r) = r,
D(u,q,v) = u + q/1000, M = 1, β = 1/2, σ = g = 1/100, ν = 1/10000, value rate 1/10, identity
response, no primary delivery, Y = O = x with ι = 29/100, eight independent innovations. Every
relation starts at zero; the activities start at their search values (the sought below its bar,
the cue at 3/10), the traces at 7/25. A short training (u = 1, 1) writes the links by both terms of
II; then the search holds u₀ = 0 and a small cue input. The cue is aware and qualifies from the
start, so IV selects it at every release: native attention throughout. The certificates
(`Example/SearchCloseCertificate`, `Example/SearchWidenCertificate`) enclose each member's own
reference; the held corridor carries it to the actual run at error 10⁻⁵, the actual native focus
derived to be the cue's alone.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory RationalMind
open scoped NNReal

/-- 11.10: the search members' corridor error, 10⁻⁵. -/
def searchError : ℚ := 1/100000

/-- 11.10: the facts a search member's data and certificate must pass, decided by the kernel:
the training input on pieces 0 and 1 (ending at t₀), the search input u₁ on pieces 2 to 9 (piece 9
ending at H), the cue held, the sought below its bar on every piece, the relations starting at
zero, and the target and link margins at t₀ (end of piece 1) and t₁ (end of piece 8). -/
structure SearchFacts (D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8))
    (C : Certificate 2 1 (Fin 1) (Fin 1)) (u₁ : ℚ) : Prop where
  admissible : D.Admissible
  wellPosed : D.WellPosed
  checked : D.check C = true
  sensed : D.sensed = Finset.univ
  load : 0 < D.loadMax
  focus : ∀ p ∈ D.schedule, ∀ i, p.focus i = if (some 1 : Option (Fin 2)) = some i then 1 else 0
  held : D.heldCheck C searchError (some 1) = true
  unaware : ∀ k < D.schedule.length,
    D.upperAt C k (.inr (.inl 0)) + searchError < D.awarenessBar
  length : D.schedule.length = 10
  training : ∀ k < 2, (D.pieceAt k).input 0 = [1] ∧ (D.pieceAt k).input 1 = [1]
  search : ∀ k < 10, 2 ≤ k → (D.pieceAt k).input 0 = [0] ∧ (D.pieceAt k).input 1 = [u₁]
  relations : ∀ i j, D.start (.inl (i, j)) = 0
  targetOk : ((D.targetE 0).bound (D.endBox C 1 ((C.at 1).ρ + searchError) ![0, u₁] ![0, 1])).ok ∧
    ((D.targetE 0).bound (D.endBox C 8 ((C.at 8).ρ + searchError) ![0, u₁] ![0, 1])).ok

/-- 11.10: the closing member's facts and margins: its target at t₀ above the bar, at t₁ below
it, its cue link at t₁ above its value at t₀. -/
theorem searchClose_facts : SearchFacts searchCloseRational searchCloseCertificate (49/1000) where
  admissible := searchCloseRational_admissible
  wellPosed := searchCloseRational_wellPosed
  checked := searchCloseCertificate_check
  sensed := by decide +kernel
  load := by decide +kernel
  focus := by decide +kernel
  held := by decide +kernel
  unaware := by decide +kernel
  length := by decide +kernel
  training := by decide +kernel
  search := by decide +kernel
  relations := by decide +kernel
  targetOk := by decide +kernel

theorem searchWiden_facts : SearchFacts searchWidenRational searchWidenCertificate (1/20) where
  admissible := searchWidenRational_admissible
  wellPosed := searchWidenRational_wellPosed
  checked := searchWidenCertificate_check
  sensed := by decide +kernel
  load := by decide +kernel
  focus := by decide +kernel
  held := by decide +kernel
  unaware := by decide +kernel
  length := by decide +kernel
  training := by decide +kernel
  search := by decide +kernel
  relations := by decide +kernel
  targetOk := by decide +kernel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 11.10 paragraph 6: a search member as an admitted experiment, from its data at the held
noise. -/
def searchExperiment {D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)}
    {C : Certificate 2 1 (Fin 1) (Fin 1)} {u₁ : ℚ} (hF : SearchFacts D C u₁)
    (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 2 1 (Fin 1) (Fin 1) (Fin 8) :=
  D.heldExperiment hF.admissible hF.wellPosed hF.sensed C (E := searchError)
    (by norm_num [searchError]) hF.load G hG

/-- 11.10: on piece k the actual input of a held data run is the piece's constant input. -/
theorem held_piece_input {D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)} (hW : D.WellPosed)
    {k : ℕ} (hk : k < D.schedule.length) {a b : ℚ} (hp : (D.pieceAt k).input 0 = [a] ∧
      (D.pieceAt k).input 1 = [b]) {t : ℝ} (ht : t ∈ Ico (D.breaks k : ℝ) (D.breaks (k + 1))) :
    D.scheduleInput t = fun i ↦ ((![a, b] i : ℚ) : ℝ) := by
  change schedRead inputRead D.schedule 0 t = _
  rw [D.schedRead_on_piece inputRead hW hk ht]
  funext i
  fin_cases i <;> simp [inputRead, hp.1, hp.2, reval]

/-- 11.10 paragraph 6: THE SEARCH MEMBER'S EVENT. On an event of mass at least 99/100: every
relation starts at zero; at every time of [0,H] the sought's activity is below the awareness bar
and the native focus pulse is the cue's alone; the input is (1,1) before t₀ and (0,u₁) from t₀ to
H; and at t₀ and t₁ every coordinate of the actual state is within ρ + 10⁻⁵ of the certificate's
end values of pieces 1 and 8. -/
theorem searchMember_event {D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)}
    {C : Certificate 2 1 (Fin 1) (Fin 1)} {u₁ : ℚ} (hF : SearchFacts D C u₁)
    (hH : (D.breaks 10 : ℝ) ≤ 9/4) (G : EquationGround Ω (Fin 8))
    (hG : CompletedEquationGround G) :
    let S := (searchExperiment hF G hG).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧
      ∀ z ∈ good,
        (∀ i j, mindRelation ((S.globalData z).state 0) i j = 0) ∧
        (∀ t ∈ Icc (0 : ℝ) (D.breaks 10),
          mindActivity ((S.globalData z).state t) 0 < D.awarenessBar ∧
          (S.globalData z).pulse t = heldMode (some 1)) ∧
        (∀ t ∈ Ico (0 : ℝ) (D.breaks 2), (S.globalData z).input t = ![1, 1]) ∧
        (∀ t ∈ Ico (D.breaks 2 : ℝ) (D.breaks 10),
          (S.globalData z).input t = fun i ↦ ((![0, u₁] i : ℚ) : ℝ)) ∧
        (∀ v, |(S.globalData z).state (D.breaks 2) v - D.endValue C 1 v| ≤
          (C.at 1).ρ + searchError) ∧
        ∀ v, |(S.globalData z).state (D.breaks 9) v - D.endValue C 8 v| ≤
          (C.at 8).ρ + searchError := by
  intro S
  have hD := hF.admissible
  have hW := hF.wellPosed
  have hHe : (D.horizon hW : ℝ) = D.breaks 10 := by
    change ((D.breaks D.schedule.length : ℚ) : ℝ) = _; rw [hF.length]
  have hm : 0 < D.schedule.length := by rw [hF.length]; norm_num
  have hmono : ∀ k ≤ 10, ∀ j ≤ k, D.breaks j ≤ D.breaks k := by
    intro k hk
    induction k with
    | zero => intro j hj; obtain rfl : j = 0 := by omega
              exact le_rfl
    | succ k ih =>
      intro j hj
      rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
      · rw [D.breaks_succ (by rw [hF.length]; omega)]
        have hp := hW.dur_pos (D.pieceAt k) (by
          simp only [pieceAt, List.getD, List.getElem?_eq_getElem (by rw [hF.length]; omega :
            k < D.schedule.length), Option.getD_some]
          exact List.getElem_mem _)
        linarith [ih (by omega) j (by omega)]
      · obtain rfl : j = k + 1 := by omega
        exact le_rfl
  have hb0 : ∀ k ≤ 10, (0 : ℝ) ≤ D.breaks k := fun k hk ↦ by
    have := hmono k hk 0 (Nat.zero_le _); rw [breaks_zero] at this; exact_mod_cast this
  have hHpos : (0 : ℝ) < D.horizon hW := by
    rw [hHe]
    have := hmono 10 le_rfl 1 (by norm_num)
    have h1 : (0 : ℚ) < D.breaks 1 := by
      rw [D.breaks_succ hm, breaks_zero, zero_add]
      exact hW.dur_pos _ (by
        simp only [pieceAt, List.getD, List.getElem?_eq_getElem hm, Option.getD_some]
        exact List.getElem_mem _)
    exact_mod_cast h1.trans_le this
  obtain ⟨good, hmeas, hmass, hgood⟩ := D.held_event hD hW hF.sensed hF.checked
    (E := searchError) (by norm_num [searchError]) (by norm_num [searchError]) hF.load (some 1)
    hF.focus hF.held G hG
  refine ⟨good, hmeas, ?_, fun z hz ↦ ?_⟩
  · have := eight_source_failure hHpos (hHe ▸ hH)
    linarith
  obtain ⟨h0, ht⟩ := hgood z hz
  have hIcc {t : ℝ} (h : t ∈ Icc (0 : ℝ) (D.breaks 10)) : t ∈ Icc 0 (D.horizon hW : ℝ) := by
    rw [hHe]; exact h
  have hpiece {t : ℝ} (h : t ∈ Ico (0 : ℝ) (D.breaks 10)) :
      ∃ k < 10, t ∈ Ico (D.breaks k : ℝ) (D.breaks (k + 1)) := by
    have h' : t ∈ Ico (0 : ℝ) (D.breaks D.schedule.length) := by rw [hF.length]; exact h
    obtain ⟨k, hk, hkt⟩ := D.exists_piece_Ico h'
    exact ⟨k, by rw [← hF.length]; exact hk, hkt⟩
  refine ⟨fun i j ↦ ?_, fun t htt ↦ ⟨?_, (ht t (hIcc htt)).2.1⟩, fun t htt ↦ ?_,
    fun t htt ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · change (S.globalData z).state 0 (.inl (i, j)) = 0
    exact (congrFun h0 (.inl (i, j))).trans (by simp [hF.relations i j])
  · obtain ⟨k, hk, hkt⟩ := D.exists_piece (t := t) (hIcc htt) hm
    have hc := ((D.near_reference_coordinates hD hW hF.checked hk ((S.globalData z).state t)
      (ht t (hIcc htt)).1).1 hkt (.inr (.inl 0))).2
    have hu : ((D.upperAt C k (.inr (.inl 0)) + searchError : ℚ) : ℝ) < D.awarenessBar := by
      exact_mod_cast hF.unaware k hk
    push_cast at hu
    change (S.globalData z).state t (.inr (.inl 0)) < _
    linarith
  · have h10 := hmono 10 le_rfl 2 (by norm_num)
    obtain ⟨k, hk, hkt⟩ := hpiece ⟨htt.1, htt.2.trans_le (by exact_mod_cast h10)⟩
    have hk2 : k < 2 := by
      by_contra hge
      have := hmono k (by omega) 2 (by omega)
      have : (D.breaks 2 : ℝ) ≤ D.breaks k := by exact_mod_cast this
      linarith [hkt.1, htt.2]
    refine (ht t (hIcc ⟨htt.1, (htt.2.trans_le (by exact_mod_cast h10)).le⟩)).2.2.trans ?_
    rw [held_piece_input hW (by rw [hF.length]; omega) (hF.training k hk2) hkt]
    funext i; fin_cases i <;> simp
  · obtain ⟨k, hk, hkt⟩ := hpiece ⟨(hb0 2 (by norm_num)).trans htt.1, htt.2⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have := hmono 2 (by norm_num) (k + 1) (by omega)
      have : (D.breaks (k + 1) : ℝ) ≤ D.breaks 2 := by exact_mod_cast this
      linarith [hkt.2, htt.1]
    refine (ht t (hIcc ⟨(hb0 2 (by norm_num)).trans htt.1, htt.2.le⟩)).2.2.trans ?_
    exact held_piece_input hW (by rw [hF.length]; omega) (hF.search k hk hk2) hkt
  · have hk : 1 < D.schedule.length := by rw [hF.length]; norm_num
    have h2 := hmono 10 le_rfl 2 (by norm_num)
    exact (D.near_reference_coordinates hD hW hF.checked hk ((S.globalData z).state (D.breaks 2))
      (ht _ (hIcc ⟨hb0 2 (by norm_num), by exact_mod_cast h2⟩)).1).2 rfl v
  · have hk : 8 < D.schedule.length := by rw [hF.length]; norm_num
    have h9 := hmono 10 le_rfl 9 (by norm_num)
    exact (D.near_reference_coordinates hD hW hF.checked hk ((S.globalData z).state (D.breaks 9))
      (ht _ (hIcc ⟨hb0 9 (by norm_num), by exact_mod_cast h9⟩)).1).2 rfl v

/-- 11.10: the native held mode on the cue is the focus vector (0, 1). -/
theorem heldMode_cue : heldMode (some (1 : Fin 2)) = fun i ↦ ((![0, 1] i : ℚ) : ℝ) := by
  funext i; fin_cases i <;> simp [heldMode]

/-- 11.10 paragraph 6: the sought's complete target at t₀ and t₁ lies in the end boxes' ranges,
and its cue link within ρ + 10⁻⁵ of the end values, on the search member's event. -/
theorem searchMember_bounds {D : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8)}
    {C : Certificate 2 1 (Fin 1) (Fin 1)} {u₁ : ℚ} (hF : SearchFacts D C u₁)
    (hH : (D.breaks 10 : ℝ) ≤ 9/4) (G : EquationGround Ω (Fin 8))
    (hG : CompletedEquationGround G) :
    let S := (searchExperiment hF G hG).data.toPhysicalBrownianData
    let b₀ := (D.targetE 0).bound (D.endBox C 1 ((C.at 1).ρ + searchError) ![0, u₁] ![0, 1])
    let b₁ := (D.targetE 0).bound (D.endBox C 8 ((C.at 8).ρ + searchError) ![0, u₁] ![0, 1])
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧
      ∀ z ∈ good,
        (∀ i j, mindRelation ((S.globalData z).state 0) i j = 0) ∧
        (∀ t ∈ Icc (0 : ℝ) (D.breaks 10),
          mindActivity ((S.globalData z).state t) 0 < D.awarenessBar ∧
          (S.globalData z).pulse t = ![0, 1]) ∧
        (∀ t ∈ Ico (0 : ℝ) (D.breaks 2), (S.globalData z).input t = ![1, 1]) ∧
        (∀ t ∈ Ico (D.breaks 2 : ℝ) (D.breaks 10),
          (S.globalData z).input t = fun i ↦ ((![0, u₁] i : ℚ) : ℝ)) ∧
        ((b₀.lo : ℝ) ≤ actualTarget S 0 z (D.breaks 2) ∧ actualTarget S 0 z (D.breaks 2) ≤ b₀.hi) ∧
        ((b₁.lo : ℝ) ≤ actualTarget S 0 z (D.breaks 9) ∧ actualTarget S 0 z (D.breaks 9) ≤ b₁.hi) ∧
        |mindRelation ((S.globalData z).state (D.breaks 2)) 0 1 - D.endValue C 1 (.inl (0, 1))| ≤
          (C.at 1).ρ + searchError ∧
        |mindRelation ((S.globalData z).state (D.breaks 9)) 0 1 - D.endValue C 8 (.inl (0, 1))| ≤
          (C.at 8).ρ + searchError := by
  intro S b₀ b₁
  have hD := hF.admissible
  obtain ⟨good, hmeas, hmass, hev⟩ := searchMember_event hF hH G hG
  refine ⟨good, hmeas, hmass, fun z hz ↦ ?_⟩
  obtain ⟨hrel, hact, htr, hse, h1, h8⟩ := hev z hz
  have hm := hF.length
  have h2 : (D.breaks 2 : ℝ) < D.breaks 10 := by
    have hp (k : ℕ) (hk : k < 10) : (0 : ℚ) < (D.pieceAt k).dur := hF.wellPosed.dur_pos _ (by
      simp only [pieceAt, List.getD, List.getElem?_eq_getElem (by rw [hm]; exact hk :
        k < D.schedule.length), Option.getD_some]
      exact List.getElem_mem _)
    have e (k : ℕ) (hk : k < 10) : D.breaks (k + 1) = D.breaks k + (D.pieceAt k).dur :=
      D.breaks_succ (by rw [hm]; exact hk)
    have : D.breaks 2 < D.breaks 10 := by
      rw [e 9 (by norm_num), e 8 (by norm_num), e 7 (by norm_num), e 6 (by norm_num),
        e 5 (by norm_num), e 4 (by norm_num), e 3 (by norm_num), e 2 (by norm_num)]
      linarith [hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num), hp 5 (by norm_num),
        hp 6 (by norm_num), hp 7 (by norm_num), hp 8 (by norm_num), hp 9 (by norm_num)]
    exact_mod_cast this
  have h9 : (D.breaks 2 : ℝ) ≤ D.breaks 9 ∧ (D.breaks 9 : ℝ) < D.breaks 10 := by
    have hp (k : ℕ) (hk : k < 10) : (0 : ℚ) < (D.pieceAt k).dur := hF.wellPosed.dur_pos _ (by
      simp only [pieceAt, List.getD, List.getElem?_eq_getElem (by rw [hm]; exact hk :
        k < D.schedule.length), Option.getD_some]
      exact List.getElem_mem _)
    have e (k : ℕ) (hk : k < 10) : D.breaks (k + 1) = D.breaks k + (D.pieceAt k).dur :=
      D.breaks_succ (by rw [hm]; exact hk)
    have a : D.breaks 2 ≤ D.breaks 9 := by
      rw [e 8 (by norm_num), e 7 (by norm_num), e 6 (by norm_num), e 5 (by norm_num),
        e 4 (by norm_num), e 3 (by norm_num), e 2 (by norm_num)]
      linarith [hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num), hp 5 (by norm_num),
        hp 6 (by norm_num), hp 7 (by norm_num), hp 8 (by norm_num)]
    have b : D.breaks 9 < D.breaks 10 := by rw [e 9 (by norm_num)]; linarith [hp 9 (by norm_num)]
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  have hb0 : (0 : ℝ) ≤ D.breaks 2 := by
    have : (0 : ℚ) ≤ D.breaks 2 := by
      rw [D.breaks_succ (by rw [hm]; norm_num), D.breaks_succ (by rw [hm]; norm_num), breaks_zero]
      have := hF.wellPosed.dur_pos (D.pieceAt 0) (by
        simp only [pieceAt, List.getD, List.getElem?_eq_getElem (by rw [hm]; norm_num :
          0 < D.schedule.length), Option.getD_some]
        exact List.getElem_mem _)
      have := hF.wellPosed.dur_pos (D.pieceAt 1) (by
        simp only [pieceAt, List.getD, List.getElem?_eq_getElem (by rw [hm]; norm_num :
          1 < D.schedule.length), Option.getD_some]
        exact List.getElem_mem _)
      linarith
    exact_mod_cast this
  have hin (t : ℝ) (ht : t ∈ Ico (D.breaks 2 : ℝ) (D.breaks 10)) :
      (S.globalData z).input t = fun i ↦ ((![0, u₁] i : ℚ) : ℝ) := hse t ht
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (D.breaks 10)) :
      (S.globalData z).pulse t = fun i ↦ ((![0, 1] i : ℚ) : ℝ) := (hact t ht).2.trans heldMode_cue
  have htarget (k : ℕ) (t : ℝ) (htk : t ∈ Ico (D.breaks 2 : ℝ) (D.breaks 10))
      (hok : ((D.targetE 0).bound (D.endBox C k ((C.at k).ρ + searchError) ![0, u₁]
        ![0, 1])).ok = true)
      (hy : ∀ v, |(S.globalData z).state t v - D.endValue C k v| ≤ (C.at k).ρ + searchError) :
      let b := (D.targetE 0).bound (D.endBox C k ((C.at k).ρ + searchError) ![0, u₁] ![0, 1])
      (b.lo : ℝ) ≤ actualTarget S 0 z t ∧ actualTarget S 0 z t ≤ b.hi := by
    have hb := D.target_endBox hD C k ((C.at k).ρ + searchError) ![0, u₁] ![0, 1] 0 hok
      ((S.globalData z).state t) (fun v ↦ by push_cast; exact hy v)
    unfold actualTarget PhysicalGlobalData.J
    rw [hin t htk, hq t ⟨hb0.trans htk.1, htk.2.le⟩]
    exact hb
  refine ⟨hrel, fun t ht ↦ ⟨(hact t ht).1, ?_⟩, htr, hse, htarget 1 _ ⟨le_rfl, h2⟩ hF.targetOk.1 h1,
    htarget 8 _ ⟨h9.1, h9.2⟩ hF.targetOk.2 h8, h1 _, h8 _⟩
  rw [(hact t ht).2]
  funext i; fin_cases i <;> simp [heldMode]

/-- 11.10: the closing member's decided margins: its target's range at t₀ above the bar, at t₁
below it; its cue link's value at t₁ above its value at t₀ beyond both radii. -/
theorem searchClose_margins :
    let D := searchCloseRational
    let C := searchCloseCertificate
    D.awarenessBar < ((D.targetE 0).bound
      (D.endBox C 1 ((C.at 1).ρ + searchError) ![0, 49/1000] ![0, 1])).lo ∧
    ((D.targetE 0).bound
      (D.endBox C 8 ((C.at 8).ρ + searchError) ![0, 49/1000] ![0, 1])).hi < D.awarenessBar ∧
    D.endValue C 1 (.inl (0, 1)) + ((C.at 1).ρ + searchError) <
      D.endValue C 8 (.inl (0, 1)) - ((C.at 8).ρ + searchError) ∧
    D.breaks 2 = 1/4 ∧ D.breaks 9 = 2 ∧ D.breaks 10 = 9/4 := by
  decide +kernel

/-- 11.10: the widening member's decided margins: its target's range at t₀ below the bar, at t₁
above it. -/
theorem searchWiden_margins :
    let D := searchWidenRational
    let C := searchWidenCertificate
    ((D.targetE 0).bound
      (D.endBox C 1 ((C.at 1).ρ + searchError) ![0, 1/20] ![0, 1])).hi < D.awarenessBar ∧
    D.awarenessBar < ((D.targetE 0).bound
      (D.endBox C 8 ((C.at 8).ρ + searchError) ![0, 1/20] ![0, 1])).lo ∧
    D.breaks 2 = 3/20 ∧ D.breaks 9 = 19/10 ∧ D.breaks 10 = 43/20 := by
  decide +kernel

/-- 11.10 paragraph 6, THE CLOSING MEMBER on the actual run: on an event of probability at least
99/100 every relation starts at zero; throughout [0,9/4] the sought's activity is below the
awareness bar and the native focus is the cue's alone; the world input is (1,1) on [0,1/4) and
(0, 49/1000) on [1/4,9/4); the sought's complete target is above the bar at the search's start 1/4
and below it at 2; and its cue link at 2 is above its value at 1/4. -/
theorem searchClose_witness (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (searchExperiment searchClose_facts G hG).data.toPhysicalBrownianData
      (∀ i j, mindRelation ((S.globalData z).state 0) i j = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) (9/4), mindActivity ((S.globalData z).state t) 0 < S.reads.awarenessBar ∧
        (S.globalData z).pulse t = ![0, 1]) ∧
      (∀ t ∈ Ico (0 : ℝ) (1/4), (S.globalData z).input t = ![1, 1]) ∧
      (∀ t ∈ Ico (1/4 : ℝ) (9/4), (S.globalData z).input t = ![0, 49/1000]) ∧
      S.reads.awarenessBar < actualTarget S 0 z (1/4) ∧
      actualTarget S 0 z 2 < S.reads.awarenessBar ∧
      mindRelation ((S.globalData z).state (1/4)) 0 1 <
        mindRelation ((S.globalData z).state 2) 0 1 := by
  obtain ⟨hlo, hhi, hlink, hb2, hb9, hb10⟩ := searchClose_margins
  have hH : ((searchCloseRational.breaks 10 : ℚ) : ℝ) ≤ 9/4 := by rw [hb10]; norm_num
  obtain ⟨good, hmeas, hmass, hev⟩ := searchMember_bounds searchClose_facts hH G hG
  refine ⟨good, hmeas, hmass, fun z hz ↦ ?_⟩
  obtain ⟨hrel, hact, htr, hse, ht0, ht1, hw0, hw1⟩ := hev z hz
  have c2 : ((searchCloseRational.breaks 2 : ℚ) : ℝ) = 1/4 := by rw [hb2]; norm_num
  have c9 : ((searchCloseRational.breaks 9 : ℚ) : ℝ) = 2 := by rw [hb9]; norm_num
  have c10 : ((searchCloseRational.breaks 10 : ℚ) : ℝ) = 9/4 := by rw [hb10]; norm_num
  rw [c2] at htr ht0 hw0 hse
  rw [c9] at ht1 hw1
  rw [c10] at hact hse
  have hlo' : ((searchCloseRational.awarenessBar : ℚ) : ℝ) < ((searchCloseRational.targetE 0).bound
      (searchCloseRational.endBox searchCloseCertificate 1 ((searchCloseCertificate.at 1).ρ +
        searchError) ![0, 49/1000] ![0, 1])).lo := by exact_mod_cast hlo
  have hhi' : (((searchCloseRational.targetE 0).bound
      (searchCloseRational.endBox searchCloseCertificate 8 ((searchCloseCertificate.at 8).ρ +
        searchError) ![0, 49/1000] ![0, 1])).hi : ℝ) <
      ((searchCloseRational.awarenessBar : ℚ) : ℝ) := by exact_mod_cast hhi
  have hlink' : ((searchCloseRational.endValue searchCloseCertificate 1 (.inl (0, 1)) +
      ((searchCloseCertificate.at 1).ρ + searchError) : ℚ) : ℝ) <
      ((searchCloseRational.endValue searchCloseCertificate 8 (.inl (0, 1)) -
      ((searchCloseCertificate.at 8).ρ + searchError) : ℚ) : ℝ) := by exact_mod_cast hlink
  push_cast at hlink'
  refine ⟨hrel, hact, htr, fun t ht ↦ ?_, hlo'.trans_le ht0.1, ht1.2.trans_lt hhi', ?_⟩
  · rw [hse t ht]; funext i; fin_cases i <;> norm_num
  · linarith [(abs_le.mp hw0).2, (abs_le.mp hw1).1]

/-- 11.10 paragraph 6, THE WIDENING MEMBER on the actual run: on an event of probability at least
99/100 every relation starts at zero; throughout [0,43/20] the sought's activity is below the
awareness bar and the native focus is the cue's alone; the world input is (1,1) on [0,3/20) and
(0, 1/20) on [3/20,43/20); and the sought's complete target is below the bar at the search's start
3/20 and above it at 19/10. -/
theorem searchWiden_witness (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (searchExperiment searchWiden_facts G hG).data.toPhysicalBrownianData
      (∀ i j, mindRelation ((S.globalData z).state 0) i j = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) (43/20), mindActivity ((S.globalData z).state t) 0 < S.reads.awarenessBar ∧
        (S.globalData z).pulse t = ![0, 1]) ∧
      (∀ t ∈ Ico (0 : ℝ) (3/20), (S.globalData z).input t = ![1, 1]) ∧
      (∀ t ∈ Ico (3/20 : ℝ) (43/20), (S.globalData z).input t = ![0, 1/20]) ∧
      actualTarget S 0 z (3/20) < S.reads.awarenessBar ∧
      S.reads.awarenessBar < actualTarget S 0 z (19/10) := by
  obtain ⟨hhi, hlo, hb2, hb9, hb10⟩ := searchWiden_margins
  have hH : ((searchWidenRational.breaks 10 : ℚ) : ℝ) ≤ 9/4 := by rw [hb10]; norm_num
  obtain ⟨good, hmeas, hmass, hev⟩ := searchMember_bounds searchWiden_facts hH G hG
  refine ⟨good, hmeas, hmass, fun z hz ↦ ?_⟩
  obtain ⟨hrel, hact, htr, hse, ht0, ht1, -, -⟩ := hev z hz
  have c2 : ((searchWidenRational.breaks 2 : ℚ) : ℝ) = 3/20 := by rw [hb2]; norm_num
  have c9 : ((searchWidenRational.breaks 9 : ℚ) : ℝ) = 19/10 := by rw [hb9]; norm_num
  have c10 : ((searchWidenRational.breaks 10 : ℚ) : ℝ) = 43/20 := by rw [hb10]; norm_num
  rw [c2] at htr ht0 hse
  rw [c9] at ht1
  rw [c10] at hact hse
  have hhi' : (((searchWidenRational.targetE 0).bound
      (searchWidenRational.endBox searchWidenCertificate 1 ((searchWidenCertificate.at 1).ρ +
        searchError) ![0, 1/20] ![0, 1])).hi : ℝ) <
      ((searchWidenRational.awarenessBar : ℚ) : ℝ) := by exact_mod_cast hhi
  have hlo' : ((searchWidenRational.awarenessBar : ℚ) : ℝ) < ((searchWidenRational.targetE 0).bound
      (searchWidenRational.endBox searchWidenCertificate 8 ((searchWidenCertificate.at 8).ρ +
        searchError) ![0, 1/20] ![0, 1])).lo := by exact_mod_cast hlo
  refine ⟨hrel, hact, htr, fun t ht ↦ ?_, ht0.2.trans_lt hhi', hlo'.trans_le ht1.1⟩
  rw [hse t ht]; funext i; fin_cases i <;> norm_num

end
end MindFormal
