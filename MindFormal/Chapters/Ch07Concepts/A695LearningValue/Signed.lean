import MindFormal.Run.GivenCompleteHistory.Projection
import MindFormal.Run.A674GeneralNoise.Geometry
import MindFormal.Chapters.Ch07Concepts.L79SignedWriter

set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

variable (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def linkPath (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  mindRelation (GivenCompleteHistory.state E.observed a ω t) i j

def writeLoss (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  let d := (E.observed.member a).drift
  let s := GivenCompleteHistory.state E.observed a ω t
  writerLoss d.β 1 (d.presence (mindTrace s j)) (mindActivity s j) (mindActivity s i)

def writeSource (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  let d := (E.observed.member a).drift
  let s := GivenCompleteHistory.state E.observed a ω t
  writerForcing d.β 1 (d.presence (mindTrace s j))
    (d.drive (E.observed.input t.toNNReal ω a i)
      (E.observed.rawMode t.toNNReal ω a i) (mindValue s i))
    (∑ k ∈ Finset.univ.erase j, mindRelation s i k * mindActivity s k) (mindActivity s i)

def writeGain (a : A) (ω : Ω) (t : ℝ) : ℝ :=
  rowGain (E.observed.member a).drift (E.observed.input t.toNNReal ω a)
    (GivenCompleteHistory.state E.observed a ω t)

def completeLoss (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  writeGain E a ω t * writeLoss E a ω i j t

def completeSource (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  writeGain E a ω t * writeSource E a ω i j t

theorem complete_writer (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) :
    GivenCompleteHistory.writer E a ω t.toNNReal (.inl (i,j)) =
      completeSource E a ω i j t - completeLoss E a ω i j t * linkPath E a ω i j t := by
  rw [GivenCompleteHistory.writer, assembled_writer_forcing_loss]
  simp only [completeSource, completeLoss, linkPath, writeGain, writeSource,
    writeLoss, rowGain, writerForcing, writerLoss, GivenCompleteHistory.state]
  ring

theorem linkPath_continuous (a : A) (ω : Ω) (i j : Fin (N a)) :
    Continuous (linkPath E a ω i j) := by
  exact (continuous_apply (.inl (i,j))).comp
    (GivenCompleteHistory.state_continuous E a ω)

theorem completeLoss_integrable (a : A) (ω : Ω)
    (hp : ∀ t, PhysicalMindState (E.observed.path a t ω))
    (i j : Fin (N a)) (H : ℝ≥0) :
    IntervalIntegrable (completeLoss E a ω i j) volume 0 H := by
  have hc := GivenCompleteHistory.state_continuous E a ω
  have hpres : Continuous (fun t ↦ (E.observed.member a).drift.presence
      (mindTrace (GivenCompleteHistory.state E.observed a ω t) j)) :=
    presence_path_continuous _ (E.admitted a).physical_regular _ hc
      (fun t k ↦ (hp t.toNNReal).2 k) j
  have hu : Measurable (fun t : ℝ ↦ E.observed.input t.toNNReal ω a) :=
    (measurable_pi_apply a).comp ((measurable_progressive_joint
      E.observed.input_progressive).comp (measurable_id.real_toNNReal.prodMk measurable_const))
  apply gain_path_integrable (E.observed.member a).drift (E.admitted a).physical_regular
    H.coe_nonneg _ hu (fun t _ ↦ E.observed.input_nonnegative t.toNNReal ω a)
    _ hc (fun t _ k ↦ (hp t.toNNReal).2 k)
    (writeLoss E a ω i j) ?_
  unfold writeLoss writerLoss mindActivity
  dsimp only
  fun_prop

variable (F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def netWrite (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  completeSource E a ω i j t - completeSource F a ω i j t -
    (completeLoss E a ω i j t - completeLoss F a ω i j t) * linkPath F a ω i j t

def sourceBracket (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  writeSource F a ω i j t - writeLoss F a ω i j t * linkPath F a ω i j t

def sourceRemainder (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  writeSource E a ω i j t - writeSource F a ω i j t -
    (writeLoss E a ω i j t - writeLoss F a ω i j t) * linkPath F a ω i j t

theorem netWrite_split (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) :
    netWrite E F a ω i j t =
      (writeGain E a ω t - writeGain F a ω t) * sourceBracket F a ω i j t +
        writeGain E a ω t * sourceRemainder E F a ω i j t := by
  simp only [netWrite, completeSource, completeLoss, sourceBracket, sourceRemainder]
  ring

/-- A pathwise signed comparison on the literal original complete histories.
The two window indices only identify their original innovations up to H;
coverage supplies them for every H. No integrability certificate is supplied. -/
theorem native_signed_write (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    ∀ᵐ ω ∂μ, ∀ a (H : ℝ≥0), ∃ k l : ℕ,
      H ≤ (E.equations.window k).time ω ∧ H ≤ (F.equations.window l).time ω ∧
      ∀ (i j : Fin (N a)) (sign L γ χ : ℝ), 0 ≤ L → 0 ≤ γ →
      0 ≤ sign * (linkPath E a ω i j 0 - linkPath F a ω i j 0) →
      (∀ t ∈ Icc (0 : ℝ) H,
        0 ≤ completeLoss E a ω i j t ∧ completeLoss E a ω i j t ≤ L) →
      (∀ t ∈ Icc (0 : ℝ) H, γ ≤ sign * netWrite E F a ω i j t) →
      (∀ t ∈ Icc (0 : ℝ) H, |sign *
        (GivenCompleteHistory.innovation E k a (.inl (i,j)) ω t -
          GivenCompleteHistory.innovation F l a (.inl (i,j)) ω t)| ≤ χ) →
      Real.exp (-(L * (H : ℝ))) *
          (sign * (linkPath E a ω i j 0 - linkPath F a ω i j 0)) +
        γ * Concepts.L79.decayIntegral L H - 2 * χ ≤
          sign * (linkPath E a ω i j H - linkPath F a ω i j H) := by
  filter_upwards [GivenCompleteHistory.coordinate_dynamics E,
    GivenCompleteHistory.coordinate_dynamics F, E.equations.coverage, F.equations.coverage,
    GivenCompleteHistory.innovation_continuous E, GivenCompleteHistory.innovation_continuous F,
    E.observed.physical, F.observed.physical,
    A674GeneralNoise.floor_only_push E floorE, A674GeneralNoise.floor_only_push F floorF]
      with ω he hf hce hcf hne hnf hpe hpf hpushE hpushF a H
  obtain ⟨k, hk⟩ := hce H
  obtain ⟨l, hl⟩ := hcf H
  refine ⟨k, l, hk, hl, ?_⟩
  intro i j sign L γ χ hL hγ hZ0 ha hb hχ
  have hiE := (he k a H hk (.inl (i,j))).1
  have hiF := (hf l a H hl (.inl (i,j))).1
  have hle := completeLoss_integrable E a ω (hpe a) i j H
  have hlf := completeLoss_integrable F a ω (hpf a) i j H
  have hsourceE : IntervalIntegrable (completeSource E a ω i j) volume 0 H := by
    convert hiE.add (hle.mul_continuousOn (linkPath_continuous E a ω i j).continuousOn) using 1
    funext t
    rw [complete_writer]
    ring
  have hsourceF : IntervalIntegrable (completeSource F a ω i j) volume 0 H := by
    convert hiF.add (hlf.mul_continuousOn (linkPath_continuous F a ω i j).continuousOn) using 1
    funext t
    rw [complete_writer]
    ring
  have hnet : IntervalIntegrable (netWrite E F a ω i j) volume 0 H :=
    (hsourceE.sub hsourceF).sub
      ((hle.sub hlf).mul_continuousOn (linkPath_continuous F a ω i j).continuousOn)
  let Z := fun t ↦ sign * (linkPath E a ω i j t - linkPath F a ω i j t)
  let NZ := fun t ↦ sign * (GivenCompleteHistory.innovation E k a (.inl (i,j)) ω t -
      GivenCompleteHistory.innovation F l a (.inl (i,j)) ω t)
  have hzc : Continuous Z := continuous_const.mul
    ((linkPath_continuous E a ω i j).sub (linkPath_continuous F a ω i j))
  have hnc : Continuous NZ := continuous_const.mul ((hne k a _).sub (hnf l a _))
  have heq : ∀ t ∈ Icc (0 : ℝ) H, Z t = Z 0 +
      (∫ s in (0 : ℝ)..t, sign * netWrite E F a ω i j s -
        completeLoss E a ω i j s * Z s) + NZ t := by
    intro t ht
    have htH : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have h1 := (he k a H hk (.inl (i,j))).2 t.toNNReal htH
    have h0 := (hf l a H hl (.inl (i,j))).2 t.toNNReal htH
    rw [(hpushE a t.toNNReal).1 i j, add_zero, Real.coe_toNNReal t ht.1] at h1
    rw [(hpushF a t.toNNReal).1 i j, add_zero, Real.coe_toNNReal t ht.1] at h0
    have hs : uIcc 0 t ⊆ uIcc (0 : ℝ) H := by
      rw [uIcc_of_le ht.1, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl ht.2
    have hi : (∫ s in (0 : ℝ)..t, sign * netWrite E F a ω i j s -
        completeLoss E a ω i j s * Z s) = sign *
        ((∫ s in (0 : ℝ)..t, GivenCompleteHistory.writer E a ω s.toNNReal (.inl (i,j))) -
          ∫ s in (0 : ℝ)..t, GivenCompleteHistory.writer F a ω s.toNNReal (.inl (i,j))) := by
      rw [← intervalIntegral.integral_sub (hiE.mono_set hs) (hiF.mono_set hs),
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [complete_writer, complete_writer]
      dsimp only [Z, netWrite]
      ring
    rw [hi]
    simp only [Z, NZ, linkPath, GivenCompleteHistory.state, mindRelation, Real.toNNReal_zero]
    linear_combination sign * h1 - sign * h0
  have hn0 : NZ 0 = 0 := by
    have h1 := (he k a H hk (.inl (i,j))).2 0 bot_le
    have h0 := (hf l a H hl (.inl (i,j))).2 0 bot_le
    rw [(hpushE a 0).1 i j] at h1
    rw [(hpushF a 0).1 i j] at h0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at h1 h0
    dsimp only [NZ]
    rw [show GivenCompleteHistory.innovation E k a (.inl (i,j)) ω 0 = 0 by linarith,
      show GivenCompleteHistory.innovation F l a (.inl (i,j)) ω 0 = 0 by linarith]
    ring
  exact Concepts.L79.signed_write_nonneg_damping H.coe_nonneg hL Z NZ
    (completeLoss E a ω i j) (fun t ↦ sign * netWrite E F a ω i j t)
    hzc.continuousOn hnc.continuousOn hle (hnet.const_mul sign) heq hn0
    (fun t ht ↦ (ha t ht).1) (fun t ht ↦ (ha t ht).2) hb hγ hZ0 hχ

theorem native_clamped_write (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    ∀ᵐ ω ∂μ, ∀ a (H : ℝ≥0), ∃ k l : ℕ,
      H ≤ (E.equations.window k).time ω ∧ H ≤ (F.equations.window l).time ω ∧
      ∀ (i j : Fin (N a)) (sign L γ d0 M ζ χ : ℝ), 0 ≤ L → 0 < γ → 0 < d0 →
      0 < γ * d0 - M * max ζ 0 →
      linkPath E a ω i j 0 = linkPath F a ω i j 0 →
      (∀ t ∈ Icc (0 : ℝ) H, γ ≤ writeGain E a ω t - writeGain F a ω t) →
      (∀ t ∈ Icc (0 : ℝ) H, 0 ≤ writeGain E a ω t ∧ writeGain E a ω t ≤ M) →
      (∀ t ∈ Icc (0 : ℝ) H, d0 ≤ sign * sourceBracket F a ω i j t) →
      (∀ t ∈ Icc (0 : ℝ) H, -ζ ≤ sign * sourceRemainder E F a ω i j t) →
      (∀ t ∈ Icc (0 : ℝ) H,
        0 ≤ completeLoss E a ω i j t ∧ completeLoss E a ω i j t ≤ L) →
      (∀ t ∈ Icc (0 : ℝ) H, |sign *
        (GivenCompleteHistory.innovation E k a (.inl (i,j)) ω t -
          GivenCompleteHistory.innovation F l a (.inl (i,j)) ω t)| ≤ χ) →
      (γ * d0 - M * max ζ 0) * Concepts.L79.decayIntegral L H - 2 * χ ≤
        sign * (linkPath E a ω i j H - linkPath F a ω i j H) := by
  filter_upwards [native_signed_write E F floorE floorF] with ω h a H
  obtain ⟨k, l, hk, hl, h⟩ := h a H
  refine ⟨k, l, hk, hl, ?_⟩
  intro i j sign L γ d0 M ζ χ hL hγ hd hc hz hm hM hf hu ha hχ
  have hb : ∀ t ∈ Icc (0 : ℝ) H,
      γ * d0 - M * max ζ 0 ≤ sign * netWrite E F a ω i j t := by
    intro t ht
    rw [netWrite_split]
    have hh := Concepts.L79.clamped_coefficient (hm t ht) (hf t ht) (hu t ht)
      (hM t ht).1 (hM t ht).2 hγ.le hd.le
    nlinarith only [hh]
  simpa only [hz, sub_self, mul_zero, add_zero, zero_add] using
    h i j sign L (γ * d0 - M * max ζ 0) χ hL hc.le (by rw [hz]; simp) ha hb hχ

end
end MindFormal.A695LearningValue
