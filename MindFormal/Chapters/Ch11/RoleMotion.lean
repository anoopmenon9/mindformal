import MindFormal.Chapters.Ch11.RoleNoDemo
import MindFormal.Example.PageRoleGain
set_option linter.style.header false

/-! The native teaching events, nonzero causal return, and two value elements. -/
namespace MindFormal.PageRole
noncomputable section
open Set MeasureTheory Page PageFamily Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (π : Equiv.Perm (Fin 11))
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B) (r : Bool)

local notation "P" => parameters π
local notation "W" => world π (some r) B
local notation "E" => experimentWorld P B hB allEnd W
local notation "D" => acquisitionError π

/-- Every teaching plateau has a native focus event and the taught role's
native act, followed by its strictly positive return. Activity exceeds .24
throughout the plateau after .001. Both value elements receive every nonzero
display, and the actual gain varies. The only billed rows are x and W. -/
theorem teaching_motion :
    (mind P).η 0 ≠ (mind P).η 1 ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - 264 * Real.exp (-125000) ≤ B.μ.real good ∧
      ∀ ω ∈ good,
        (∀ k s, s ∈ Icc (demoStart k + 1 / 1000) (demoStart k + 1) →
          24 / 100 < mindActivity (((E).supportHistory ω).state s) (π (roleName r))) ∧
        (∀ k, (∃ n τ i, τ ∈ Icc (demoStart k + 1 / 1000) (demoStart k + 11 / 1000) ∧
          (E).supportRecord allEnd true n ω = (τ, Sum.inl i)) ∧
          ∃ n τ, τ ∈ Icc (demoStart k + 1 / 1000) (demoStart k + 11 / 1000) ∧
            (E).supportRecord allEnd false n ω = (τ, Sum.inl (π (roleName r))) ∧
            ((E).supportHistory ω).input (τ + 1 / 200) (π (roleName r)) -
              display π (some r) (τ + 1 / 200) (π (roleName r)) = (P).a) ∧
        (∀ s ∈ Icc (0 : ℝ) acquisitionEnd, display π (some r) s ≠ 0 →
          ∀ b, 0 < (P).κ (((E).supportHistory ω).input s) b) ∧
        actualGain ((E).supportHistory ω) 0 = (P).m ∧
          ∃ t ∈ Ioc (0 : ℝ) (1 / 10), (P).m < actualGain ((E).supportHistory ω) t := by
  refine ⟨rates_differ P, ?_⟩
  have hD : 0 ≤ D := (role_budgets_nonneg P (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num [relationCap]) (by norm_num : (0 : ℝ) ≤ 20)
    (by norm_num [noiseLevel]) (by norm_num [noiseLevel]) acquisitionEnd.coe_nonneg).2.2.1
  have hclose : roleDoseBound P 1 1 acquisitionEnd +
      roleLinkError P 1 1 relationCap (jumpVariation cut (targetJump π (some r)) acquisitionEnd)
        noiseLevel noiseLevel acquisitionEnd < relationCap :=
    (add_le_add le_rfl (acquisition_error_le π (some r))).trans_lt
      ((acquisition_numbers π).2.2.1.trans (acquisition_numbers π).2.2.2.1)
  have hp := role_prefix_certificate P B hB allEnd W acquisitionEnd cut
    (inputJump π (some r)) (targetJump π (some r)) cut_nonneg rfl (by norm_num)
    (by norm_num [noiseLevel]) (by norm_num [relationCap]) (acquisition_numbers π).2.2.2.2
    (fun s _ i ↦ display_bounds π (some r) s i)
    (fun s _ i ↦ congrFun (display_model π (some r) s) i)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun s hs hist _ i ↦
      world_acquisition π (some r) B s hs.2 hist ω i) hclose
  have := B.probability
  conv in (1 - 264 * Real.exp (-125000)) =>
    rw [← sub_zero (1 - 264 * Real.exp (-125000))]
  apply certified_event B.μ ((E).ownExcursion billedRow (fun _ ↦ noiseLevel)
    (fun _ ↦ 0) allEnd) Set.univ _ (noise_price π B hB W)
    (show B.μ.real (Set.univ : Set Ω)ᶜ ≤ 0 by simp)
  filter_upwards [hp, noise_driver π B hB W, gain_nonconstant π B hB (some r),
    physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData] with ω hp hn hg hgood hbad _
  let G := (E).supportHistory ω
  let hist := ((G.toFinite allEnd).coupledHistory false).val
  have hc : ChronologicalHistory hist := ((G.toFinite allEnd).coupledHistory false).property
  have hTH : (acquisitionEnd : ℝ) ≤ allEnd := by
    norm_num [acquisitionEnd, allEnd, queryLength]
  have hx s (hs : s ∈ Icc (0 : ℝ) acquisitionEnd) i :
      |G.driver s.toNNReal (.inr (.inl i))| ≤ noiseLevel :=
    hn hbad s ⟨hs.1, hs.2.trans hTH⟩ (.inr i)
  have hw s (hs : s ∈ Icc (0 : ℝ) acquisitionEnd) i j :
      |G.driver s.toNNReal (.inl (i, j))| ≤ noiseLevel :=
    hn hbad s ⟨hs.1, hs.2.trans hTH⟩ (.inl (i, j))
  have hp' := hp hx hw
  have hi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) acquisitionEnd) :
      G.input s = strictPastInput (W).world s hist ω :=
    input_from_native_history P B hB allEnd W ω hgood allEnd s ⟨hs.1, hs.2.trans hTH⟩
  have hret s (hs : s ∈ Icc (0 : ℝ) acquisitionEnd) i :
      0 ≤ G.input s i - display π (some r) s i ∧
        G.input s i - display π (some r) s i ≤ (P).a := by
    rw [hi hs]
    exact world_acquisition π (some r) B s hs.2 hist ω i
  have hnear := role_near_step_relaxation P B hB allEnd W ω cut
    (inputJump π (some r)) (targetJump π (some r))
    (by norm_num [noiseLevel]) (by norm_num [relationCap]) (acquisition_numbers π).2.2.2.2.le
    (fun s _ i ↦ (display_bounds π (some r) s i).1)
    (fun s _ i ↦ congrFun (display_model π (some r) s) i)
    (Eventually.of_forall fun s hs i ↦ by
      change |G.input s i - display π (some r) s i| ≤ (P).a
      rw [abs_of_nonneg (hret s hs i).1]; exact (hret s hs i).2)
    hx (fun s hs i j ↦ (hp' s hs).1 i j |>.le)
  have href := role_reference_bounds P cut (inputJump π (some r)) (targetJump π (some r))
    (X := 1) (t := (acquisitionEnd : ℝ)) (by norm_num [parameters])
    (fun s _ i ↦ (display_bounds π (some r) s i).1)
    (fun s _ i ↦ congrFun (display_model π (some r) s) i)
  have hshown : ∀ k s, s ∈ Icc (demoStart k + 1 / 1000) (demoStart k + 1) →
      24 / 100 < mindActivity (G.state s) (π (roleName r)) := by
    intro k s hs
    have hsT : s ∈ Icc (0 : ℝ) acquisitionEnd :=
      ⟨by linarith [demo_intervals.1 k, hs.1], hs.2.trans (demo_intervals.2.1 k)⟩
    have he := expConv_plateau_lower (P).activity.ν_pos (demo_intervals.1 k)
      (show s ∈ Icc (demoStart k) (demoStart k + 1) from ⟨by linarith [hs.1], hs.2⟩)
      (stepSignal_integrable cut (targetJump π (some r)) (π (roleName r)) 0 s)
      (fun t ht ↦ (href t ⟨ht.1, ht.2.trans hsT.2⟩ (π (roleName r))).1.1)
      (fun t ht ↦ (teaching_plateau π r k ht).2.1.ge)
    have he' := exp_large (x := (P).activity.ν * (s - demoStart k)) (by
      norm_num [parameters]; linarith [hs.1])
    have hn' := (abs_le.mp (hnear s hsT (π (roleName r)))).1
    norm_num [parameters, roleTargetError, roleRawError, relationCap, noiseLevel,
      demoTarget] at he he' hn'
    linarith
  have hcps := role_activity_trace_caps P B hB allEnd W ω
    (by norm_num [noiseLevel]) (acquisition_numbers π).2.2.2.2.le hx
  have hwrong : ∀ i, (P).outputs i = true → i ≠ π (roleName r) →
      ∀ s ∈ Icc (0 : ℝ) acquisitionEnd,
        G.reads.output (physicalReadState i (G.realPath s)) < (P).action := by
    intro i hout hne s hs
    have habs := wrong_absent π r i hout hne
    have hrow t (ht : t ∈ Icc (0 : ℝ) acquisitionEnd) j :
        |mindRelation (G.state t) i j| ≤ D := by
      have hh := (hp' t ht).2.2 i j
      rw [role_dose_absent P B hB allEnd W ω cut (inputJump π (some r))
        (targetJump π (some r)) ht.1
        (fun t _ j ↦ congrFun (display_model π (some r) t) j) i j
        (fun t _ ↦ habs.2 t), sub_zero] at hh
      exact hh.trans (role_budgets_mono P (by norm_num) (by norm_num)
        (by norm_num [relationCap]) (by norm_num [noiseLevel])
        (variation_bound π (some r) t) ht.2).2.1
    have hscore := role_left_score_upper P B hB allEnd W ω i (a := 0) (X := 1)
      (Δ := D) (x₀ := 0) (b := noiseLevel) (by norm_num) hs.1
      (by norm_num [noiseLevel]) (by norm_num) hD
      (by rw [physicalGlobal_state_zero]; exact le_rfl)
      (fun t ht ↦ role_left_target_upper P (G.state t) (G.input t) (G.pulse t) i (π 2)
        habs.1 (G.realPath t).property
        (fun j ↦ (hcps t ⟨ht.1.le, ht.2.trans hs.2⟩ j).1.2)
        (hcps t ⟨ht.1.le, ht.2.trans hs.2⟩ i).2.2
        (hrow t ⟨ht.1.le, ht.2.trans hs.2⟩) (G.input_nonneg t)
        (by
          have hh := hret t ⟨ht.1.le, ht.2.trans hs.2⟩ i
          simpa [habs.2 t, roleCueInput, habs.1, abs_of_nonneg (G.input_nonneg t i)] using hh.2)
        (G.pulse_mem t i) hD)
      (by
        intro t ht
        simp only [Real.toNNReal_zero]
        change |G.driver t.toNNReal (.inr (.inl i)) - G.driver 0 (.inr (.inl i))| ≤ noiseLevel
        simpa only [G.driver_zero, Pi.zero_apply, sub_zero]
          using hx t ⟨ht.1, ht.2.trans hs.2⟩ i)
    exact hscore.trans_lt (by norm_num [roleLeftScore, roleLeftTarget, acquisitionError,
      roleLinkError, roleActivityError, roleTargetError, roleRawError, roleLoss,
      parameters, noiseLevel, relationCap, acquisitionEnd])
  have hout : (P).outputs (π (roleName r)) = true := by cases r <;> simp [parameters, roleName]
  refine ⟨hshown, ?_, ?_, hg⟩
  · intro k
    have hd : demoStart k + 11 / 1000 ≤ acquisitionEnd := by
      linarith [demo_intervals.2.1 k]
    have hd0 : 0 ≤ demoStart k + 1 / 1000 := by linarith [demo_intervals.1 k]
    have hact (c : Bool) : ∃ n τ i,
        τ ∈ Icc (demoStart k + 1 / 1000) (demoStart k + 11 / 1000) ∧
          ((G.native allEnd c).search n).event = some (τ, i) := by
      apply native_in_plateau (G.native allEnd c) hd0
        (by change _ + (P).pause c ≤ _; norm_num [parameters]; ring_nf; rfl)
        (hd.trans hTH) (π (roleName r))
      have hh := hshown k (demoStart k + 11 / 1000) ⟨by linarith, by linarith⟩
      have he := (abs_lt.mp (score_error (P).a_pos
        (physicalReadState (π (roleName r)) (G.realPath (demoStart k + 11 / 1000))).val)).1
      cases c
      · change 0 ≤ if (P).outputs (π (roleName r)) then _ else -1
        rw [ite_eq_left hout]
        change 0 ≤ score (P).a _ - (P).action
        change -(2 * (P).a) < score (P).a _ -
          mindActivity (G.state (demoStart k + 11 / 1000)) (π (roleName r)) at he
        norm_num [parameters] at he ⊢
        linarith
      · change 0 ≤ min (mindActivity (G.state (demoStart k + 11 / 1000))
          (π (roleName r)) - (P).awareness) (score (P).a _ - (P).attention)
        apply le_min (by norm_num [parameters]; linarith)
        change -(2 * (P).a) < score (P).a _ -
          mindActivity (G.state (demoStart k + 11 / 1000)) (π (roleName r)) at he
        norm_num [parameters] at he ⊢
        linarith
    constructor
    · obtain ⟨n, τ, i, ht, he⟩ := hact true
      exact ⟨n, τ, i, ht, ((E).support_record_event_iff allEnd true n ω τ i).mpr he⟩
    · obtain ⟨n, τ, i, ht, he⟩ := hact false
      have htT : τ ∈ Icc (0 : ℝ) acquisitionEnd := ⟨hd0.trans ht.1, ht.2.trans hd⟩
      have hi' : i = π (roleName r) := by
        have hq := ((G.native allEnd false).search n).attained τ i he |>.2.2
        change 0 ≤ (if (P).outputs i then _ else -1) at hq
        split_ifs at hq with hi
        · by_contra hn
          have hh := hwrong i hi hn τ htT
          change 0 ≤ G.reads.output (physicalReadState i (G.realPath τ)) - (P).action at hq
          linarith
        · norm_num at hq
      subst i
      have hrec := ((E).support_record_event_iff allEnd false n ω τ (π (roleName r))).mpr he
      refine ⟨n, τ, ht, hrec, ?_⟩
      have hsT : τ + 1 / 200 ∈ Icc (0 : ℝ) acquisitionEnd := by
        constructor
        · linarith [htT.1]
        · linarith [ht.2, demo_intervals.2.1 k]
      rw [hi hsT]
      apply world_return π (some r) B hsT.2 hist ω _ hout
      apply lastRequest_after hist hc hrec (by linarith)
      intro m s j hnm hm
      have hm' := ((E).support_record_event_iff allEnd false m ω s j).mp hm
      have hh := native_event_separated (G.native allEnd false) hnm he hm'
      change τ + (P).pause false ≤ s at hh
      norm_num [parameters] at hh
      linarith
  · intro s hs hd b
    apply PageDelivery.roleDelivery_positive (G.input s) (G.input_nonneg s) _ b
    intro hzero
    apply hd
    ext i
    have hh := (hret s hs i).1
    rw [hzero] at hh
    exact le_antisymm (by simpa using hh) (display_bounds π (some r) s i).1

end
end MindFormal.PageRole
