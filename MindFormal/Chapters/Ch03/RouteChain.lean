import MindFormal.Example.RouteChainCertificate
import MindFormal.Run.RationalRun
set_option linter.style.header false
set_option linter.style.whitespace false
set_option synthInstance.maxSize 4096

/-!
03.14 (D8)–(D9): the chain in which the deeper content would settle higher, built from data and
carried to the actual run. Two contents, the head 0 and the follower 1; ψ = [z]₊, σ = ν = 1,
g = 1/20, R = 0, c(r) = r, β = 1/2, writing gain 10⁻³, value rate 1/10, no primary delivery,
O = x for both outputs with bar ω = 3/1000, attention unreachable (Y = x, ι = 1), eight
independent innovations; the head driven by u₀ = 5/6 and the follower fed only through the link
W₁₀ = 15/2. In the held comparison the head's target u₀/(1+u₀+15x/2) − g has the single root
A = 1/5, where the follower's target is B = 2/5 > A. The certificate
(`Example/RouteChainCertificate`) encloses the data's own reference over [0,3/128], from the head
at 1/1000 and the follower at rest; the held corridor carries it to the actual run at error 10⁻⁵:
the head's read crosses the bar while the follower's stays below it, so the first native act is
the head's.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory RationalMind
open scoped NNReal

/-- 03.14: the chain's corridor error, 10⁻⁵. -/
def chainError : ℚ := 1/100000

/-- 03.14: the chain's decided facts: the held corridor's checks, the follower's activity below
the action bar on every piece, the head's above it at the end, the horizon and the drive. -/
theorem routeChain_facts :
    routeChainRational.sensed = Finset.univ ∧ 0 < routeChainRational.loadMax ∧
    (∀ p ∈ routeChainRational.schedule, ∀ i,
      p.focus i = if (none : Option (Fin 2)) = some i then 1 else 0) ∧
    routeChainRational.heldCheck routeChainCertificate chainError none = true ∧
    (∀ k < routeChainRational.schedule.length,
      routeChainRational.upperAt routeChainCertificate k (.inr (.inl 1)) + chainError <
        routeChainRational.actionBar) ∧
    routeChainRational.actionBar <
      routeChainRational.endValue routeChainCertificate 4 (.inr (.inl 0)) -
        (routeChainCertificate.at 4).ρ - chainError ∧
    routeChainRational.schedule.length = 5 ∧ routeChainRational.breaks 5 = 3/128 ∧
    (∀ k < 5, (routeChainRational.pieceAt k).input 0 = [5/6] ∧
      (routeChainRational.pieceAt k).input 1 = [0]) := by
  decide +kernel

/-- 03.14 (D8): the drive (5/6, 0). -/
def chainDriveQ : Fin 2 → ℚ := ![5/6, 0]

/-- 03.14 (D8): THE HELD TARGETS AS FUNCTIONS OF THE HEAD. At any state whose links are the chain's
(W₁₀ = 15/2, every other link zero), under the drive (5/6, 0) and no focus, the head's target is
[u₀/(1+u₀+15x/2) − g]₊ and the follower's [(15x/2)/(1+u₀+15x/2) − g]₊, with x the head's
activity: neither depends on the follower's own activity. -/
theorem routeChain_targets (s : MindState (Fin 2) 1 (Fin 1) (Fin 1))
    (hW : ∀ i j, mindRelation s i j = if i = 1 ∧ j = 0 then 15/2 else 0)
    (hx : 0 ≤ mindActivity s 0) :
    let d := routeChainRational.drift routeChainRational_admissible
    let x := mindActivity s 0
    normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d (fun i ↦ (chainDriveQ i : ℝ)) 0 s) 0 =
      max ((5/6) / (1 + 5/6 + 15/2 * x) - 1/20) 0 ∧
    normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d (fun i ↦ (chainDriveQ i : ℝ)) 0 s) 1 =
      max (15/2 * x / (1 + 5/6 + 15/2 * x) - 1/20) 0 := by
  intro d x
  have hJ : assembledInputs d (fun i ↦ (chainDriveQ i : ℝ)) 0 s = ![5/6, 15/2 * x] := by
    funext i
    fin_cases i <;>
      norm_num [assembledInputs, rawInput, d, RationalMind.drift, RationalMind.toInstance,
        EquationInstance.drift, positivePartTransform, oneContentDriftData, routeChainRational,
        chainDriveQ, hW, x, hx]
  have hσ : d.activity.σ = 1 := by
    simp [d, RationalMind.drift, RationalMind.toInstance, EquationInstance.drift,
      routeChainRational]
  have hg : d.activity.g = 1/20 := by
    simp [d, RationalMind.drift, RationalMind.toInstance, EquationInstance.drift,
      routeChainRational]
  rw [hJ, hσ, hg]
  simp only [normalizedTarget, pool, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring_nf

/-- 03.14 (D8): the head's held target meets its activity x ≥ 0 exactly at A = 1/5. -/
theorem routeChain_head_root {x : ℝ} (hx : 0 ≤ x) :
    max ((5/6) / (1 + 5/6 + 15/2 * x) - 1/20) 0 = x ↔ x = 1/5 := by
  have hp : (0 : ℝ) < 1 + 5/6 + 15/2 * x := by linarith
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1/4 < (5/6 : ℝ) / (1 + 5/6 + 15/2 * x) := by rw [lt_div_iff₀ hp]; linarith
      have h2 := le_max_left ((5/6 : ℝ) / (1 + 5/6 + 15/2 * x) - 1/20) 0
      linarith
    · have h1 : (5/6 : ℝ) / (1 + 5/6 + 15/2 * x) < 1/4 := by rw [div_lt_iff₀ hp]; linarith
      have h2 : max ((5/6 : ℝ) / (1 + 5/6 + 15/2 * x) - 1/20) 0 < x :=
        max_lt (by linarith) (by linarith)
      linarith
  · rintro rfl
    norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 03.14: the chain run as an admitted experiment, from its data at noise size e. -/
def routeChainRun {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Fin 8))
    (hG : CompletedEquationGround G) : AdmittedExperiment Ω 2 1 (Fin 1) (Fin 1) (Fin 8) :=
  routeChainRational.experiment routeChainRational_admissible routeChainRational_wellPosed
    routeChain_facts.1 he G hG

/-- 03.14: the size of noise that makes the chain's corridor error 10⁻⁵. -/
def chainNoise : ℝ :=
  routeChainRational.heldNoise routeChainRational_admissible routeChainRational_wellPosed
    routeChainCertificate chainError

theorem chainNoise_pos : 0 < chainNoise :=
  routeChainRational.heldNoise_pos _ _ _ (by norm_num [chainError]) routeChain_facts.2.1

/-- 03.14: the chain run at the size chainNoise. -/
def routeChainExperiment (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω 2 1 (Fin 1) (Fin 1) (Fin 8) :=
  routeChainRun chainNoise_pos G hG

/-- 03.14: with O = x, each output's action guard is its activity minus the bar. -/
theorem routeChain_guard {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Fin 8))
    (hG : CompletedEquationGround G) (s : PhysicalState 2 1 (Fin 1) (Fin 1)) (j : Fin 2) :
    (routeChainRun he G hG).data.toPhysicalBrownianData.reads.guards false s j =
      s.val (.inr (.inl j)) - (routeChainRational.actionBar : ℝ) := by
  change (if routeChainRational.outputs j then readMap routeChainRational.outputActivity
    routeChainRational.outputValue (physicalReadState j s) -
      (routeChainRational.actionBar : ℝ) else -1) = _
  simp [routeChainRational, readMap, linearRead_apply, physicalReadState, mindActivity]

/-- 03.14 (D3)–(D5): THE CHAIN'S FIRST NATIVE ACT AT NOISE SIZE e. On an event of mass at least
1 − min(1, Σ_j 2exp(−(8·chainNoise/e)²/(2H))) of the chain's run at noise size e > 0: it starts
with the chain's links and activities (1/1000, 0); through [0,3/128) its input is the drive
(5/6, 0) and no content has a native focus pulse; and the first native action search records the
head 0, at a time by H = 3/128. -/
theorem routeChain_act_at {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Fin 8))
    (hG : CompletedEquationGround G) :
    let S := (routeChainRun he G hG).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (sourceExcursionFailure (routeChainRational.horizon routeChainRational_wellPosed)
        (fun _ : Fin 8 ↦ 8 * chainNoise / e)) ≤ G.μ.real good ∧
      ∀ z ∈ good,
        (∀ i j, mindRelation ((S.globalData z).state 0) i j =
          if i = 1 ∧ j = 0 then 15/2 else 0) ∧
        mindActivity ((S.globalData z).state 0) = ![1/1000, 0] ∧
        (∀ t ∈ Ico (0 : ℝ) (3/128), (S.globalData z).input t = (fun i ↦ (chainDriveQ i : ℝ)) ∧
          (S.globalData z).pulse t = 0) ∧
        ∃ t ≤ (3/128 : ℝ),
          (((S.globalData z).native (3/128) false).search 0).event = some (t, 0) := by
  intro S
  have hD := routeChainRational_admissible
  have hW := routeChainRational_wellPosed
  have hF := routeChain_facts
  have hHe : (routeChainRational.horizon hW : ℝ) = 3/128 := by
    change ((routeChainRational.breaks routeChainRational.schedule.length : ℚ) : ℝ) = _
    rw [hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1]; norm_num
  obtain ⟨good, hmeas, hmass, hgood⟩ := routeChainRational.noise_event hD hW hF.1
    routeChainCertificate_check (E := chainError) (by norm_num [chainError])
    (by norm_num [chainError]) hF.2.1 none hF.2.2.1 hF.2.2.2.1 he G hG
  refine ⟨good, hmeas, hmass, fun z hz ↦ ?_⟩
  obtain ⟨h0, ht⟩ := hgood z hz
  have hIcc {t : ℝ} (h : t ∈ Icc (0 : ℝ) (3/128)) :
      t ∈ Icc 0 (routeChainRational.horizon hW : ℝ) := by rw [hHe]; exact h
  have hm : 0 < routeChainRational.schedule.length := by rw [hF.2.2.2.2.2.2.1]; norm_num
  let Y := (S.globalData z).native (3/128) false
  have hguard (t : ℝ) (j : Fin 2) : S.reads.guards false ((S.globalData z).realPath t) j =
      (S.globalData z).state t (.inr (.inl j)) - (routeChainRational.actionBar : ℝ) :=
    routeChain_guard he G hG _ j
  have hfollow : ∀ t ∈ Icc (0 : ℝ) (3/128),
      S.reads.guards false ((S.globalData z).realPath t) 1 < 0 := by
    intro t htt
    obtain ⟨k, hk, hkt⟩ := routeChainRational.exists_piece (t := t) (hIcc htt) hm
    have hc := ((routeChainRational.near_reference_coordinates hD hW routeChainCertificate_check
      hk ((S.globalData z).state t) (ht t (hIcc htt)).1).1 hkt (.inr (.inl 1))).2
    have hu : ((routeChainRational.upperAt routeChainCertificate k (.inr (.inl 1)) + chainError :
        ℚ) : ℝ) < routeChainRational.actionBar := by exact_mod_cast hF.2.2.2.2.1 k hk
    push_cast at hu
    rw [hguard]
    linarith
  have hhead : 0 ≤ S.reads.guards false ((S.globalData z).realPath (3/128)) 0 := by
    have hk : 4 < routeChainRational.schedule.length := by rw [hF.2.2.2.2.2.2.1]; norm_num
    have h5 : ((routeChainRational.breaks 5 : ℚ) : ℝ) = 3/128 := by
      rw [hF.2.2.2.2.2.2.2.1]; norm_num
    have hc := (routeChainRational.near_reference_coordinates hD hW routeChainCertificate_check
      hk ((S.globalData z).state (3/128)) (ht _ (hIcc ⟨by norm_num, le_rfl⟩)).1).2 h5.symm
      (.inr (.inl 0))
    have hb : ((routeChainRational.actionBar : ℚ) : ℝ) < ((routeChainRational.endValue
        routeChainCertificate 4 (.inr (.inl 0)) - (routeChainCertificate.at 4).ρ - chainError :
        ℚ) : ℝ) := by exact_mod_cast hF.2.2.2.2.2.1
    push_cast at hb
    rw [hguard]
    linarith [(abs_le.mp hc).1]
  have hrel : Y.release 0 = 0 := Y.initial_release
  obtain ⟨t, j, he, hts⟩ := native_qualified_by (Y.search 0)
    (by rw [hrel]; exact ⟨by norm_num, le_rfl⟩) 0 hhead
  have ha := (Y.search 0).attained t j he
  rw [hrel] at ha
  have hj : j = 0 := by
    by_contra hne
    have h1 : j = 1 := by omega
    subst h1
    exact (not_lt_of_ge ha.2.2) (hfollow t ⟨ha.1, ha.2.1⟩)
  subst hj
  refine ⟨fun i j ↦ ?_, ?_, fun t htt ↦ ⟨?_, ?_⟩, t, hts, he⟩
  · change (S.globalData z).state 0 (.inl (i, j)) = _
    refine (congrFun h0 (.inl (i, j))).trans ?_
    fin_cases i <;> fin_cases j <;> simp [routeChainRational]
  · funext i
    change (S.globalData z).state 0 (.inr (.inl i)) = _
    refine (congrFun h0 (.inr (.inl i))).trans ?_
    fin_cases i <;> simp [routeChainRational]
  · have hlen : routeChainRational.schedule.length = 5 := hF.2.2.2.2.2.2.1
    have h' : t ∈ Ico (0 : ℝ) (routeChainRational.breaks routeChainRational.schedule.length) := by
      rw [hlen, hF.2.2.2.2.2.2.2.1]; exact ⟨htt.1, by norm_num; exact htt.2⟩
    obtain ⟨k, hk, hkt⟩ := routeChainRational.exists_piece_Ico h'
    refine (ht t (hIcc ⟨htt.1, htt.2.le⟩)).2.2.trans ?_
    change schedRead inputRead routeChainRational.schedule 0 t = _
    rw [routeChainRational.schedRead_on_piece inputRead hW hk hkt]
    have hp := hF.2.2.2.2.2.2.2.2 k (by rw [← hlen]; exact hk)
    funext i
    fin_cases i <;> simp [inputRead, hp.1, hp.2, reval, chainDriveQ]
  · refine (ht t (hIcc ⟨htt.1, htt.2.le⟩)).2.1.trans ?_
    funext i
    simp [heldMode]

/-- 03.14 (D3)–(D5): THE CHAIN'S FIRST NATIVE ACT at the size chainNoise, on an event of mass at
least 99/100. -/
theorem routeChain_first_act (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    let S := (routeChainExperiment G hG).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧
      ∀ z ∈ good,
        (∀ i j, mindRelation ((S.globalData z).state 0) i j =
          if i = 1 ∧ j = 0 then 15/2 else 0) ∧
        mindActivity ((S.globalData z).state 0) = ![1/1000, 0] ∧
        (∀ t ∈ Ico (0 : ℝ) (3/128), (S.globalData z).input t = (fun i ↦ (chainDriveQ i : ℝ)) ∧
          (S.globalData z).pulse t = 0) ∧
        ∃ t ≤ (3/128 : ℝ),
          (((S.globalData z).native (3/128) false).search 0).event = some (t, 0) := by
  intro S
  have hF := routeChain_facts
  have hHe : (routeChainRational.horizon routeChainRational_wellPosed : ℝ) = 3/128 := by
    change ((routeChainRational.breaks routeChainRational.schedule.length : ℚ) : ℝ) = _
    rw [hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1]; norm_num
  obtain ⟨good, hmeas, hmass, hgood⟩ := routeChain_act_at chainNoise_pos G hG
  have h8 : (fun _ : Fin 8 ↦ 8 * chainNoise / chainNoise) = fun _ ↦ 8 := by
    funext
    have := chainNoise_pos.ne'
    field_simp
  rw [h8] at hmass
  refine ⟨good, hmeas, ?_, hgood⟩
  have := eight_source_failure (H := routeChainRational.horizon routeChainRational_wellPosed)
    (by rw [hHe]; norm_num) (by rw [hHe]; norm_num)
  linarith

/-- 03.14 (D5): at noise size e the chain's failure is at most 16exp(−b²/(2e²H)), the sum over its
eight sources of 2exp(−b²/(2G_d²H)) with G_d = e, b = 8·chainNoise and H = 3/128. -/
theorem routeChain_D5 {e : ℝ} (he : 0 < e) :
    1 - 16 * Real.exp (-(8 * chainNoise) ^ 2 / (2 * e ^ 2 * (3/128))) ≤
      1 - min 1 (sourceExcursionFailure (routeChainRational.horizon routeChainRational_wellPosed)
        (fun _ : Fin 8 ↦ 8 * chainNoise / e)) := by
  have hF := routeChain_facts
  have hHe : (routeChainRational.horizon routeChainRational_wellPosed : ℝ) = 3/128 := by
    change ((routeChainRational.breaks routeChainRational.schedule.length : ℚ) : ℝ) = _
    rw [hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1]; norm_num
  exact eight_source_bound hHe (by norm_num) he

end
end MindFormal
