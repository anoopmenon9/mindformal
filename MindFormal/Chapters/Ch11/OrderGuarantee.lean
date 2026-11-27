import MindFormal.Chapters.Ch11.OrderMotion
import MindFormal.Chapters.Ch11.OrderDose
import MindFormal.Chapters.Ch11.RoleReadPrefix
import MindFormal.Example.PageOrderRead
set_option linter.style.header false

/-! Equal display totals give different native query outcomes on all-moving own runs. -/
namespace MindFormal.PageOrder
noncomputable section
open Set MeasureTheory Page PageFamily Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 2))
  (hB : CompletedEquationGround B) (forward : Bool)
local notation "P" => parameters
local notation "W" => world forward B
local notation "E" => experimentWorld P B hB horizon W

set_option maxHeartbeats 800000 in
-- The two order cases combine the original native clocks, closure and feedback estimates.
/-- The same positive finite mind receives the same two one-unit pulses in
opposite order. Each original experiment has a measurable event of mass at
least 1−12 exp(−125000): the forward order commands by the query deadline;
the reverse order has no command through it. On that same event both pulses
produce native focus, the role pulse acts and returns χ, both values receive
the displays, and the actual gain varies. No received-stream equality is claimed. -/
theorem order_guarantee :
    (mind P).η 0 ≠ (mind P).η 1 ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - 12 * Real.exp (-125000) ≤ B.μ.real good ∧
      ∀ ω ∈ good,
        (if forward then
          ∃ n τ, τ ∈ Icc (trainEnd : ℝ) horizon ∧
            (E).supportRecord horizon false n ω = (τ, Sum.inl 1) ∧
            ∀ m s i, (E).supportRecord horizon false m ω = (s, Sum.inl i) →
              (trainEnd : ℝ) ≤ s → τ ≤ s
        else ∀ n τ i, τ ∈ Icc (trainEnd : ℝ) horizon →
          (E).supportRecord horizon false n ω ≠ (τ, Sum.inl i)) ∧
        (∀ k, ∃ n τ i, τ ∈ Icc (pulseStart k + 1 / 1000) (pulseStart k + 11 / 1000) ∧
          (E).supportRecord horizon true n ω = (τ, Sum.inl i)) ∧
        (∃ n τ, τ ∈ Icc (pulseStart forward + 1 / 1000) (pulseStart forward + 11 / 1000) ∧
          (E).supportRecord horizon false n ω = (τ, Sum.inl 1) ∧
          ((E).supportHistory ω).input (τ + 1 / 200) 1 - display forward (τ + 1 / 200) 1 = (P).a) ∧
        (∀ s ∈ Icc (0 : ℝ) trainEnd, display forward s ≠ 0 →
          ∀ b, 0 < (P).κ (((E).supportHistory ω).input s) b) ∧
        actualGain ((E).supportHistory ω) 0 = (P).m ∧
          ∃ t ∈ Ioc (0 : ℝ) 1, (P).m < actualGain ((E).supportHistory ω) t := by
  refine ⟨rates_differ P, ?_⟩
  have := B.probability
  conv in (1 - 12 * Real.exp (-125000)) => rw [← sub_zero (1 - 12 * Real.exp (-125000))]
  apply certified_event B.μ ((E).ownExcursion billedRow (fun _ ↦ noiseLevel) (fun _ ↦ 0) horizon)
    Set.univ _ (noise_price B hB forward) (show B.μ.real (Set.univ : Set Ω)ᶜ ≤ 0 by simp)
  filter_upwards [prefix_on_noise B hB forward, motion_on_noise B hB forward,
    billed_driver P B hB horizon W noiseLevel,
    physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData] with ω hp hm hn hgood hbad _
  refine ⟨?_, (hm hbad).2⟩
  let G := (E).supportHistory ω
  let hist := ((G.toFinite horizon).coupledHistory false).val
  have hTH : (trainEnd : ℝ) ≤ horizon := by norm_num [horizon, trainEnd, queryLength]
  have hx s (hs : s ∈ Icc (0 : ℝ) horizon) i :
      |G.driver s.toNNReal (.inr (.inl i))| ≤ noiseLevel := hn hbad s hs (.inr i)
  have hwr a (ha : a ∈ Icc (0 : ℝ) horizon) s (hs : s ∈ Icc (0 : ℝ) horizon) i j :
      |G.driver s.toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤
        2 * noiseLevel := PageRole.restart_bound (fun t ht ↦ hn hbad t ht (.inl (i, j))) ha hs
  have hxr a (ha : a ∈ Icc (0 : ℝ) horizon) s (hs : s ∈ Icc (0 : ℝ) horizon) i :
      |G.driver s.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤
        2 * noiseLevel := PageRole.restart_bound (fun t ht ↦ hx t ht i) ha hs
  have hi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) horizon) :
      G.input s = strictPastInput (W).world s hist ω :=
    input_from_native_history P B hB horizon W ω hgood horizon s hs
  have hinput : ∀ s ∈ Ioc (trainEnd : ℝ) horizon, ∀ i,
      |G.input s i - roleCueInput P 0 i| ≤ (P).a := by
    intro s hs i
    rw [hi ⟨trainEnd.coe_nonneg.trans hs.1.le, hs.2⟩]
    exact world_query forward B hs.1 hist ω i
  have hmax : ∀ s ∈ Ioc (trainEnd : ℝ) horizon, ∀ i,
      G.input s i ≤ (P).activity.σ + (P).a := by
    intro s hs i
    have hh := (abs_le.mp (hinput s hs i)).2
    have hh' : roleCueInput P 0 i ≤ (P).activity.σ := by
      unfold roleCueInput; split_ifs <;> norm_num [parameters, PageRole.parameters]
    linarith
  have hblank : ∀ s ∈ Icc (blankStart : ℝ) trainEnd, ∀ i,
      mindActivity (G.state s) i ≤
        roleBlankBound P 1 relationCap (2 * noiseLevel) (s - blankStart) := by
    intro s hs
    apply role_blank_bound P B hB horizon W ω blankStart.coe_nonneg hs.1
      (by norm_num [relationCap]) (by norm_num [noiseLevel]) (by norm_num [noiseLevel])
      acquisition_numbers.2.2.2.le (by norm_num [parameters, PageRole.parameters, relationCap])
    · exact fun t ht i ↦ hx t ⟨ht.1, (ht.2.trans hs.2).trans hTH⟩ i
    · exact fun t ht i ↦ hxr blankStart
        ⟨blankStart.coe_nonneg, by norm_num [blankStart, horizon, trainEnd, queryLength]⟩
        t ⟨blankStart.coe_nonneg.trans ht.1, (ht.2.trans hs.2).trans hTH⟩ i
    · exact fun t ht i j ↦
        (hp hbad t ⟨blankStart.coe_nonneg.trans ht.1.le, ht.2.trans hs.2⟩).1 i j |>.le
    · intro t ht i
      rw [hi ⟨blankStart.coe_nonneg.trans ht.1.le, (ht.2.trans hs.2).trans hTH⟩]
      exact world_blank forward B ⟨ht.1, ht.2.trans hs.2⟩ hist ω i
  have hblankT : ∀ i, mindActivity (G.state trainEnd) i ≤ 1 / 10 ^ 13 := fun i ↦
    (hblank trainEnd ⟨by norm_num [blankStart, trainEnd], le_rfl⟩ i).trans
      (blank_number (by norm_num [trainEnd, blankStart])).le
  have hq := role_query_cap P B hB horizon W ω trainEnd queryLength rfl
    (by norm_num [queryCap]) (by norm_num [noiseLevel]) (by norm_num [noiseLevel])
    acquisition_numbers.2.2.2.le hx
    (by
      intro s hs i j
      simpa only [Real.toNNReal_coe] using
        hwr trainEnd ⟨trainEnd.coe_nonneg, hTH⟩ s ⟨trainEnd.coe_nonneg.trans hs.1, hs.2⟩ i j)
    hmax (fun i j ↦ (hp hbad trainEnd ⟨trainEnd.coe_nonneg, le_rfl⟩).1 i j |>.le)
    query_numbers.2.2.1
  have hcap : ∀ s ∈ Icc (trainEnd : ℝ) horizon, ∀ i j,
      |mindRelation (G.state s) i j| ≤ queryCap := fun s hs i j ↦ (hq s hs i j).1.le
  have hchange : ∀ s ∈ Icc (trainEnd : ℝ) horizon, ∀ i j,
      |mindRelation (G.state s) i j - mindRelation (G.state trainEnd) i j| ≤ queryChange := by
    intro s hs i j
    apply (hq s hs i j).2.trans
    unfold queryChange roleQueryChange
    have hs' : s ≤ (trainEnd : ℝ) + queryLength := hs.2
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith)
      (roleQueryRate_nonneg P (by norm_num) (by norm_num [queryCap]))) le_rfl
  have hcaps := role_activity_trace_caps P B hB horizon W ω (by norm_num [noiseLevel])
    acquisition_numbers.2.2.2.le hx
  have hencl := (hp hbad trainEnd ⟨trainEnd.coe_nonneg, le_rfl⟩).2
  cases forward
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hrow : |mindRelation (G.state trainEnd) 1 0| ≤ error := by
      have hh := hencl 1 0
      rw [reverse_dose B hB ω, sub_zero] at hh
      exact hh
    have hδ : 0 ≤ queryError := add_nonneg acquisition_numbers.1 query_numbers.1
    have hupper : ∀ s ∈ Icc (trainEnd : ℝ) horizon,
        G.reads.output (physicalReadState 1 (G.realPath s)) < (P).action := by
      intro s hs
      have hb := G.activity_selected_feedback (fun _ : Unit ↦ (1 : Fin 2))
        (X := 1 / 10 ^ 13) (k := queryCap)
        (c := queryError + 5 * (P).a) (b := 2 * noiseLevel)
        trainEnd.coe_nonneg hs.1 (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 13)
        (by norm_num [queryCap]) (by norm_num [queryCap])
        (add_nonneg hδ (mul_nonneg (by norm_num) (P).a_pos.le)) (by norm_num [noiseLevel])
        (fun _ ↦ hblankT 1)
        (fun t ht _ ↦ hxr trainEnd ⟨trainEnd.coe_nonneg, hTH⟩
          t ⟨trainEnd.coe_nonneg.trans ht.1, ht.2.trans hs.2⟩ 1)
        (by
          intro t ht Y hy _
          have htH : t ∈ Icc (0 : ℝ) horizon :=
            ⟨trainEnd.coe_nonneg.trans ht.1.le, ht.2.trans hs.2⟩
          change normalizedTarget (P).activity.σ (P).activity.g
            (assembledInputs (canonicalPresenceData (mind P).drift)
              (G.input t) (G.pulse t) (G.state t)) 1 ≤ queryCap * Y + (queryError + 5 * (P).a)
          rw [← add_assoc]
          apply reverse_target_upper (G.state t) (G.input t) (G.pulse t) hδ
            (G.realPath t).property (hcaps t htH 0).1.2 (hy ()) (hcaps t htH 1).2.2
          · have hh := abs_sub_le (mindRelation (G.state t) 1 0)
              (mindRelation (G.state trainEnd) 1 0) 0
            simp only [sub_zero] at hh
            change _ ≤ error + queryChange
            linarith [hchange t ⟨ht.1.le, ht.2.trans hs.2⟩ 1 0]
          · exact hcap t ⟨ht.1.le, ht.2.trans hs.2⟩ 1 1
          · exact G.input_nonneg t
          · simpa [roleCueInput] using (abs_le.mp (hinput t ⟨ht.1, ht.2.trans hs.2⟩ 1)).2
          · exact G.pulse_mem t 1) ()
      have hexp : Real.exp (-(P).activity.ν * (1 - queryCap) * (s - trainEnd)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          apply mul_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr hs.1)
          norm_num [parameters, PageRole.parameters, queryCap])
      change mindActivity (G.state s) 1 ≤ (1 / 10 ^ 13) *
        Real.exp (-(P).activity.ν * (1 - queryCap) * (s - trainEnd)) +
          (queryError + 5 * (P).a + 4 * (2 * noiseLevel)) / (1 - queryCap) at hb
      have he := (abs_lt.mp (score_error (P).a_pos (physicalReadState 1 (G.realPath s)).val)).2
      change G.reads.output (physicalReadState 1 (G.realPath s)) - mindActivity (G.state s) 1 <
        2 * (P).a at he
      have hm := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 13)
      have hb' : mindActivity (G.state s) 1 ≤
          1 / 10 ^ 13 + (queryError + 5 * (P).a + 8 * noiseLevel) / (1 - queryCap) := by
        apply hb.trans
        convert add_le_add_right hm
          ((queryError + 5 * (P).a + 4 * (2 * noiseLevel)) / (1 - queryCap)) using 1 <;> ring
      calc
        _ < mindActivity (G.state s) 1 + 2 * (P).a := by linarith only [he]
        _ ≤ (1 / 10 ^ 13 + (queryError + 5 * (P).a + 8 * noiseLevel) /
            (1 - queryCap)) + 2 * (P).a := add_le_add hb' le_rfl
        _ < _ := read_numbers.2.2
    have hnone := native_no_event_prefix (G.native horizon false) (a := (trainEnd : ℝ))
      (d := (horizon : ℝ)) (by
        intro t ht _ i
        change (if (P).outputs i then G.reads.output (physicalReadState i (G.realPath t)) -
          (P).action else -1) < 0
        split_ifs with hout
        · have hi : i = 1 := by simpa [parameters] using hout
          subst i
          exact sub_neg.mpr (hupper t ht)
        · norm_num)
    intro n τ i ht he
    exact hnone n τ i ht
      (((experimentWorld P B hB horizon (world false B)).support_record_event_iff
        horizon false n ω τ i).mp he)
  · simp only [↓reduceIte]
    have hrow : learnedDose - error ≤ mindRelation (G.state trainEnd) 1 0 := by
      have hh := hencl 1 0
      linarith [forward_dose B hB ω, (abs_le.mp hh).1]
    have hlower : ∀ j, -error ≤ mindRelation (G.state trainEnd) 1 j := by
      intro j
      have hh := hencl 1 j
      have hd := (role_dose_bounds P B hB horizon (world true B) ω cut
        (inputJump true) (targetJump true) trainEnd.coe_nonneg (X := 1)
        (by norm_num [parameters, PageRole.parameters])
        (fun t _ i ↦ display_bounds true t i)
        (fun t _ i ↦ congrFun (display_model true t) i) 1 j).1
      linarith [(abs_le.mp hh).1]
    have hright := role_query_right_deadline P B hB horizon (world true B) ω 1 0
      trainEnd.coe_nonneg (by norm_num [noiseLevel]) (by norm_num [noiseLevel])
      acquisition_numbers.1 query_numbers.1 acquisition_numbers.2.2.2.le
      query_numbers.2.2.2.1 read_numbers.1.le query_numbers.2.2.2.2.le hx
      (fun s hs i ↦ hxr trainEnd ⟨trainEnd.coe_nonneg, hTH⟩ s
        ⟨trainEnd.coe_nonneg.trans hs.1, hs.2⟩ i) hcap hchange hrow hlower hinput
    change roleRightScore P 1 queryCap learnedDose queryError (2 * noiseLevel) queryLength ≤
      G.reads.output (physicalReadState 1 (G.realPath horizon)) at hright
    have hready : ∀ s ∈ Icc ((trainEnd : ℝ) - G.pause false) trainEnd, ∀ i,
        G.reads.guards false (G.realPath s) i < 0 := by
      intro s hs i
      change (if (P).outputs i then G.reads.output (physicalReadState i (G.realPath s)) -
        (P).action else -1) < 0
      split_ifs
      · have hs' : 9 / 100 ≤ s - blankStart := by
          have hs0 : (trainEnd : ℝ) - (P).pause false ≤ s := hs.1
          norm_num [trainEnd, blankStart, parameters] at hs0 ⊢
          linarith
        have hb := hblank s ⟨by norm_num [blankStart] at hs' ⊢; linarith, hs.2⟩ i
        have hh := blank_number hs'
        have he := (abs_lt.mp (score_error (P).a_pos (physicalReadState i (G.realPath s)).val)).2
        change G.reads.output (physicalReadState i (G.realPath s)) - mindActivity (G.state s) i <
          2 * (P).a at he
        norm_num [parameters, PageRole.parameters] at he ⊢
        linarith
      · norm_num
    obtain ⟨n, τ, ht, he, hf⟩ := native_first_after_blank (G.native horizon false)
      trainEnd.coe_nonneg hTH le_rfl hready (1 : Fin 2) (by
        intro t ht _
        constructor
        · intro i hne
          change (if (P).outputs i then _ else -1) < 0
          have hh : (P).outputs i = false := by simp [parameters, hne]
          rw [hh]; norm_num
        · intro he
          subst t
          change 0 ≤ G.reads.output (physicalReadState 1 (G.realPath horizon)) - (P).action
          exact sub_nonneg.mpr (read_numbers.2.1.le.trans hright))
    refine ⟨n, τ, ht,
      ((experimentWorld P B hB horizon (world true B)).support_record_event_iff
        horizon false n ω τ 1).mpr he, ?_⟩
    intro m s i hm hs
    exact hf m s i
      (((experimentWorld P B hB horizon (world true B)).support_record_event_iff
        horizon false m ω s i).mp hm) hs

end
end MindFormal.PageOrder
