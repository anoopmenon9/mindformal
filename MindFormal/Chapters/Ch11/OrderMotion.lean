import MindFormal.Chapters.Ch11.OrderPrefix
import MindFormal.Chapters.Ch11.RoleClock
import MindFormal.Chapters.Ch11.RoleDoses
import MindFormal.Example.PageOrderGain
set_option linter.style.header false

/-! Both orders have native focus and teaching acts, with nonzero returns and varying gain. -/
namespace MindFormal.PageOrder
noncomputable section
open Set MeasureTheory Page PageFamily Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 2))
  (hB : CompletedEquationGround B) (forward : Bool)
local notation "P" => parameters
local notation "W" => world forward B
local notation "E" => experimentWorld P B hB horizon W

/-- On the original six-row event every display drives both values, every
pulse produces native focus, and the role pulse produces a native command
and χ return. The actual gain varies almost surely without value noise charges. -/
theorem motion_on_noise :
    ∀ᵐ ω ∂B.μ, ω ∉ (E).ownExcursion billedRow (fun _ ↦ noiseLevel) (fun _ ↦ 0) horizon →
      (∀ k s, s ∈ Icc (pulseStart k + 1 / 1000) (pulseEnd k) →
        49 / 100 < mindActivity (((E).supportHistory ω).state s) (atom forward k)) ∧
      (∀ k, ∃ n τ i, τ ∈ Icc (pulseStart k + 1 / 1000) (pulseStart k + 11 / 1000) ∧
        (E).supportRecord horizon true n ω = (τ, Sum.inl i)) ∧
      (∃ n τ, τ ∈ Icc (pulseStart forward + 1 / 1000) (pulseStart forward + 11 / 1000) ∧
        (E).supportRecord horizon false n ω = (τ, Sum.inl 1) ∧
        ((E).supportHistory ω).input (τ + 1 / 200) 1 - display forward (τ + 1 / 200) 1 = (P).a) ∧
      (∀ s ∈ Icc (0 : ℝ) trainEnd, display forward s ≠ 0 →
        ∀ b, 0 < (P).κ (((E).supportHistory ω).input s) b) ∧
      actualGain ((E).supportHistory ω) 0 = (P).m ∧
        ∃ t ∈ Ioc (0 : ℝ) 1, (P).m < actualGain ((E).supportHistory ω) t := by
  filter_upwards [prefix_on_noise B hB forward, billed_driver P B hB horizon W noiseLevel,
    gain_nonconstant forward B hB,
    physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData] with ω hp hn hg hgood hbad
  let G := (E).supportHistory ω
  let hist := ((G.toFinite horizon).coupledHistory false).val
  have hTH : (trainEnd : ℝ) ≤ horizon := by norm_num [horizon, trainEnd, queryLength]
  have hx s (hs : s ∈ Icc (0 : ℝ) trainEnd) i :
      |G.driver s.toNNReal (.inr (.inl i))| ≤ noiseLevel :=
    hn hbad s ⟨hs.1, hs.2.trans hTH⟩ (.inr i)
  have hi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) trainEnd) :
      G.input s = strictPastInput (W).world s hist ω :=
    input_from_native_history P B hB horizon W ω hgood horizon s ⟨hs.1, hs.2.trans hTH⟩
  have hret s (hs : s ∈ Icc (0 : ℝ) trainEnd) i :
      0 ≤ G.input s i - display forward s i ∧ G.input s i - display forward s i ≤ (P).a := by
    rw [hi hs]
    exact world_acquisition forward B hs.2 hist ω i
  have hnear := role_near_step_relaxation P B hB horizon W ω cut
    (inputJump forward) (targetJump forward) (by norm_num [noiseLevel])
    (by norm_num [relationCap]) acquisition_numbers.2.2.2.le
    (fun s _ i ↦ (display_bounds forward s i).1)
    (fun s _ i ↦ congrFun (display_model forward s) i)
    (Eventually.of_forall fun s hs i ↦ by
      change |G.input s i - display forward s i| ≤ (P).a
      rw [abs_of_nonneg (hret s hs i).1]; exact (hret s hs i).2)
    hx (fun s hs i j ↦ (hp hbad s hs).1 i j |>.le)
  have href := role_reference_bounds P cut (inputJump forward) (targetJump forward)
    (t := (trainEnd : ℝ)) (X := 1) (by norm_num [parameters, PageRole.parameters])
    (fun s _ i ↦ (display_bounds forward s i).1)
    (fun s _ i ↦ congrFun (display_model forward s) i)
  have hstart k : 0 ≤ pulseStart k := by cases k <;> norm_num [pulseStart]
  have hend k : pulseEnd k ≤ trainEnd := by cases k <;> norm_num [pulseEnd, trainEnd]
  have hshown : ∀ k s, s ∈ Icc (pulseStart k + 1 / 1000) (pulseEnd k) →
      49 / 100 < mindActivity (G.state s) (atom forward k) := by
    intro k s hs
    have hsT : s ∈ Icc (0 : ℝ) trainEnd :=
      ⟨by linarith [hstart k, hs.1], hs.2.trans (hend k)⟩
    have he := expConv_plateau_lower (P).activity.ν_pos (hstart k)
      (show s ∈ Icc (pulseStart k) (pulseEnd k) from ⟨by linarith [hs.1], hs.2⟩)
      (stepSignal_integrable cut (targetJump forward) (atom forward k) 0 s)
      (fun t ht ↦ (href t ⟨ht.1, ht.2.trans hsT.2⟩ (atom forward k)).1.1)
      (fun t ht ↦ by
        change plateauTarget ≤ target forward t (atom forward k)
        rw [(plateau forward k ht).2]; simp)
    have hexp := PageRole.exp_large (x := (P).activity.ν * (s - pulseStart k)) (by
      norm_num [parameters, PageRole.parameters]; linarith [hs.1])
    have hh := (abs_le.mp (hnear s hsT (atom forward k))).1
    norm_num [parameters, PageRole.parameters, roleTargetError, roleRawError, relationCap,
      noiseLevel, plateauTarget] at he hexp hh
    linarith
  have hevent k (c : Bool) (hout : c = false → (P).outputs (atom forward k) = true) :
      ∃ n τ i, τ ∈ Icc (pulseStart k + 1 / 1000) (pulseStart k + 11 / 1000) ∧
        ((G.native horizon c).search n).event = some (τ, i) := by
    have hd : pulseStart k + 11 / 1000 ≤ pulseEnd k := by
      cases k <;> norm_num [pulseStart, pulseEnd]
    apply native_in_plateau (G.native horizon c) (by linarith [hstart k])
      (by change _ + (P).pause c ≤ _; norm_num [parameters]; ring_nf; rfl)
      ((hd.trans (hend k)).trans hTH) (atom forward k)
    have hh := hshown k (pulseStart k + 11 / 1000) ⟨by linarith, hd⟩
    have he := (abs_lt.mp (score_error (P).a_pos
      (physicalReadState (atom forward k) (G.realPath (pulseStart k + 11 / 1000))).val)).1
    change -(2 * (P).a) < score (P).a _ -
      mindActivity (G.state (pulseStart k + 11 / 1000)) (atom forward k) at he
    cases c
    · change 0 ≤ if (P).outputs (atom forward k) then _ else -1
      rw [ite_eq_left (hout rfl)]
      change 0 ≤ score (P).a _ - (P).action
      norm_num [parameters, PageRole.parameters] at he ⊢
      linarith
    · change 0 ≤ min (mindActivity (G.state (pulseStart k + 11 / 1000)) (atom forward k) -
        (P).awareness) (score (P).a _ - (P).attention)
      apply le_min
      · norm_num [parameters]; linarith
      · norm_num [parameters, PageRole.parameters] at he ⊢; linarith
  refine ⟨hshown, ?_, ?_, ?_, hg⟩
  · intro k
    obtain ⟨n, τ, i, ht, he⟩ := hevent k true (by simp)
    exact ⟨n, τ, i, ht, ((E).support_record_event_iff horizon true n ω τ i).mpr he⟩
  · obtain ⟨n, τ, i, ht, he⟩ := hevent forward false (by simp [parameters, atom])
    have hi1 : i = 1 := by
      have hq := ((G.native horizon false).search n).attained τ i he |>.2.2
      change 0 ≤ (if (P).outputs i then _ else -1) at hq
      split_ifs at hq with hout
      · simpa [parameters] using hout
      · norm_num at hq
    subst i
    have hrec := ((E).support_record_event_iff horizon false n ω τ 1).mpr he
    refine ⟨n, τ, ht, hrec, ?_⟩
    have hsT : τ + 1 / 200 ∈ Icc (0 : ℝ) trainEnd := by
      cases forward <;> norm_num [pulseStart, trainEnd] at ht ⊢ <;>
        constructor <;> linarith [ht.1, ht.2]
    rw [hi hsT]
    exact world_return forward B hsT.2 hist hrec (by linarith) ω
  · intro s hs hd b
    apply PageDelivery.roleDelivery_positive (G.input s) (G.input_nonneg s) _ b
    intro hz
    apply hd
    ext i
    have hh := (hret s hs i).1
    rw [hz] at hh
    exact le_antisymm (by simpa using hh) (display_bounds forward s i).1

end
end MindFormal.PageOrder
