/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.WriteAndRace
import MindFormal.Run.WritingVariation
import MindFormal.Tools.CompanionAttention.GainEndpoint

/-! Paired full relation equations and their original innovation difference.
The two complete experiments retain their own worlds, both native clocks,
all state coordinates, and every term of the full III gain. -/
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def relationA (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  (1 - (E.observed.member a).β) * nativePresence E a ω j t.toNNReal *
      mindActivity (E.observed.path a t.toNNReal ω) j +
    (E.observed.member a).β * mindActivity (E.observed.path a t.toNNReal ω) i

def relationB (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  nativePresence E a ω j t.toNNReal *
    ((1 - (E.observed.member a).β) * (nativeDrive E a ω i t.toNNReal -
      ∑ l ∈ Finset.univ.erase j, mindRelation (E.observed.path a t.toNNReal ω) i l *
        mindActivity (E.observed.path a t.toNNReal ω) l) +
      (E.observed.member a).β * mindActivity (E.observed.path a t.toNNReal ω) i)

def relationPath (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  mindRelation (E.observed.path a t.toNNReal ω) i j

def pairLoss (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  nativeGain E a ω t.toNNReal * relationA E a ω i j t

def pairLowLearning (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  relationB F a ω i j t - relationA F a ω i j t * relationPath F a ω i j t

def pairCorrection (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  (relationB E a ω i j t - relationB F a ω i j t) -
    (relationA E a ω i j t - relationA F a ω i j t) * relationPath F a ω i j t

def pairForcing (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  (nativeGain E a ω t.toNNReal - nativeGain F a ω t.toNNReal) *
      pairLowLearning F a ω i j t +
    nativeGain E a ω t.toNNReal * pairCorrection E F a ω i j t

def pairNoise (k K : ℕ) (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  (innovation E k a (.inl (i, j)) ω t - innovation E k a (.inl (i, j)) ω 0) -
    (innovation F K a (.inl (i, j)) ω t - innovation F K a (.inl (i, j)) ω 0)

theorem relation_forcing_loss (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) :
    writer E a ω t.toNNReal (.inl (i, j)) = nativeGain E a ω t.toNNReal *
      (relationB E a ω i j t - relationA E a ω i j t * relationPath E a ω i j t) := by
  rw [writer, assembled_writer_forcing_loss]
  dsimp [writerForcing, writerLoss, relationA, relationB, relationPath,
    nativeGain, nativePresence, nativeDrive, EquationInstance.drift]
  ring

theorem relation_path_continuous (a : A) (ω : Ω) (i j : Fin (N a)) :
    Continuous (relationPath E a ω i j) := by
  change Continuous (fun t : ℝ ↦ E.observed.path a t.toNNReal ω (.inl (i, j)))
  exact ((continuous_apply (.inl (i, j))).comp (E.observed.continuous a ω)).comp
    continuous_real_toNNReal

theorem pair_loss_integrable (a : A) (ω : Ω)
    (hphysical : ∀ t, PhysicalMindState (E.observed.path a t ω))
    (i j : Fin (N a)) (H : ℝ≥0) : IntervalIntegrable (pairLoss E a ω i j) volume 0 H := by
  let x : ℝ → MindState (Fin (N a)) (n a) (V a) (Λ a) :=
    fun s ↦ E.observed.path a s.toNNReal ω
  have hx : Continuous x := (E.observed.continuous a ω).comp continuous_real_toNNReal
  have hp := presence_path_continuous (E.observed.member a).drift
    (E.admitted a).physical_regular x hx (fun s l ↦ (hphysical s.toNNReal).2 l) j
  have ha : Continuous (relationA E a ω i j) := by
    exact ((continuous_const.mul hp).mul ((continuous_apply _).comp hx)).add
      (continuous_const.mul ((continuous_apply _).comp hx))
  have hu : Measurable (fun s : ℝ ↦ E.observed.input s.toNNReal ω a) :=
    (measurable_pi_apply a).comp ((measurable_progressive_joint
      E.observed.input_progressive).comp (measurable_id.real_toNNReal.prodMk measurable_const))
  exact gain_path_integrable (E.observed.member a).drift (E.admitted a).physical_regular
    H.coe_nonneg _ hu (fun s _ ↦ E.observed.input_nonnegative s.toNNReal ω a)
    x hx (fun s _ l ↦ (hphysical s.toNNReal).2 l) _ ha

theorem pair_writer_identity (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) :
    writer E a ω t.toNNReal (.inl (i, j)) - writer F a ω t.toNNReal (.inl (i, j)) =
      pairForcing E F a ω i j t - pairLoss E a ω i j t *
        (relationPath E a ω i j t - relationPath F a ω i j t) := by
  rw [relation_forcing_loss, relation_forcing_loss]
  dsimp [pairForcing, pairLowLearning, pairCorrection, pairLoss]
  ring

theorem native_pair_variation (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    ∀ᵐ ω ∂μ, ∀ k K a (H : ℝ≥0),
      H ≤ (E.equations.window k).time ω → H ≤ (F.equations.window K).time ω →
      ∀ i j, relationPath E a ω i j 0 = relationPath F a ω i j 0 →
      IntervalIntegrable (pairLoss E a ω i j) volume 0 H ∧
      IntervalIntegrable (pairForcing E F a ω i j) volume 0 H ∧
      Continuous (pairNoise E F k K a ω i j) ∧
      relationPath E a ω i j H - relationPath F a ω i j H =
        (∫ s in (0 : ℝ)..(H : ℝ),
          doseKernel (pairLoss E a ω i j) H s * pairForcing E F a ω i j s) +
        (pairNoise E F k K a ω i j H - ∫ s in (0 : ℝ)..(H : ℝ),
          doseKernel (pairLoss E a ω i j) H s * pairLoss E a ω i j s *
            pairNoise E F k K a ω i j s) := by
  filter_upwards [native_relation_interval E floorE, native_relation_interval F floorF,
    innovation_continuous E, innovation_continuous F, E.observed.physical]
    with ω he hf hnE hnF hp k K a H hE hF i j hstart
  have hA := pair_loss_integrable E a ω (hp a) i j H
  have hZc := (relation_path_continuous E a ω i j).sub
    (relation_path_continuous F a ω i j)
  have hNc : Continuous (pairNoise E F k K a ω i j) := by
    unfold pairNoise
    exact ((hnE k a (.inl (i, j))).sub continuous_const).sub
      ((hnF K a (.inl (i, j))).sub continuous_const)
  have hFI : IntervalIntegrable (pairForcing E F a ω i j) volume 0 H := by
    have hh := ((he k a H hE i j 0 H zero_le le_rfl).1.sub
      (hf K a H hF i j 0 H zero_le le_rfl).1).add (hA.mul_continuousOn hZc.continuousOn)
    apply hh.congr
    intro t _
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [pair_writer_identity]
    ring
  have hvol : ∀ t ∈ Icc (0 : ℝ) H,
      relationPath E a ω i j t - relationPath F a ω i j t =
        0 + (∫ s in (0 : ℝ)..t,
          pairForcing E F a ω i j s - pairLoss E a ω i j s *
            (relationPath E a ω i j s - relationPath F a ω i j s)) +
          pairNoise E F k K a ω i j t := by
    intro t ht
    have htn : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have hE' := (he k a H hE i j 0 t.toNNReal zero_le htn).2
    have hF' := (hf K a H hF i j 0 t.toNNReal zero_le htn).2
    rw [NNReal.coe_zero, Real.coe_toNNReal _ ht.1] at hE' hF'
    have hi := intervalIntegral.integral_sub
      (he k a H hE i j 0 t.toNNReal zero_le htn).1
      (hf K a H hF i j 0 t.toNNReal zero_le htn).1
    rw [NNReal.coe_zero, Real.coe_toNNReal _ ht.1] at hi
    simp_rw [pair_writer_identity] at hi
    have hzE : relationPath E a ω i j 0 = mindRelation (E.observed.path a 0 ω) i j := by
      simp [relationPath]
    have hzF : relationPath F a ω i j 0 = mindRelation (F.observed.path a 0 ω) i j := by
      simp [relationPath]
    change relationPath E a ω i j t - mindRelation (E.observed.path a 0 ω) i j = _ at hE'
    change relationPath F a ω i j t - mindRelation (F.observed.path a 0 ω) i j = _ at hF'
    rw [← hzE] at hE'
    rw [← hzF] at hF'
    dsimp only [pairNoise]
    linarith
  have hv := linear_variation H.coe_nonneg _ _ _ _ hA hFI hZc hNc hvol
  have hparts := A641Practice.exponential_noise_parts
    (pairLoss E a ω i j) (pairNoise E F k K a ω i j) H
  refine ⟨hA, hFI, hNc, ?_⟩
  have hperm : (fun s ↦ Real.exp (∫ u in (0 : ℝ)..s, pairLoss E a ω i j u) *
        pairLoss E a ω i j s * pairNoise E F k K a ω i j s) =
      (fun s ↦ pairNoise E F k K a ω i j s *
        (pairLoss E a ω i j s * Real.exp (∫ u in (0 : ℝ)..s, pairLoss E a ω i j u))) := by
    funext s
    ring
  rw [zero_add, mul_add, hperm, hparts] at hv
  rw [← intervalIntegral.integral_const_mul] at hv
  convert hv using 1
  congr 2
  funext s
  dsimp [doseKernel]
  rw [Real.exp_add]
  ring

end
end MindFormal.CompanionAttention
