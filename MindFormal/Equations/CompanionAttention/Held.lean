/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.AdmittedMind
import MindFormal.Tools.CompanionAttention.HeldFlow
import Mathlib.Analysis.Calculus.TangentCone.Pi

/-! Binding the held calculation to the complete assembled I--III/D4 drift.
The hypotheses specify primitives, never a desired Jacobian or drift sign. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set Filter
open scoped Topology
attribute [local instance] Classical.decEq

structure HeldBinding {n J} [Fintype J] (P : HeldParameters n)
    (I : EquationInstance 1 n Unit Unit J) : Prop where
  ν : I.activity.ν = P.ν
  σ : I.activity.σ = P.σ
  g : I.activity.g = P.g
  β : I.β = P.β
  η : I.η = P.η
  τ : I.τ = fun _ ↦ P.τ
  rate : I.rate = fun _ ↦ P.lam
  transform : I.transform.ψ = fun z ↦ max z 0
  drive : ∀ q v, I.drive 0 q v = P.a * q
  residue : I.residue = fun r ↦ P.γ * r ()
  presence : I.presence = fun r ↦ r ()
  delivery : I.delivery 0 = 0
  response : I.response = id
  gain : I.gain = fun _ ↦ P.m

def heldEmbed {n} (z : HeldState n) : MindState (Fin 1) n Unit Unit :=
  Sum.elim (fun _ ↦ z (.inl 2)) (Sum.elim (fun _ ↦ z (.inl 0))
    (Sum.elim (fun b ↦ z (.inr b.2.1)) (fun _ ↦ z (.inl 1))))

def heldRead {n} (z : MindState (Fin 1) n Unit Unit) : HeldState n :=
  Sum.elim ![mindActivity z 0, mindTrace z 0 (), mindRelation z 0 0]
    (fun b ↦ mindValue z 0 b ())

theorem held_read_embed {n} (z : HeldState n) : heldRead (heldEmbed z) = z := by
  funext j
  rcases j with j | j
  · fin_cases j <;> rfl
  · rfl

theorem held_embed_read {n} (z : MindState (Fin 1) n Unit Unit) :
    heldEmbed (heldRead z) = z := by
  funext j
  rcases j with ⟨i, j⟩ | (i | (⟨i, b, t⟩ | ⟨i, l⟩))
  · fin_cases i
    fin_cases j
    rfl
  · fin_cases i
    rfl
  · fin_cases i
    cases t
    rfl
  · fin_cases i
    cases l
    rfl

theorem held_presence_gradient {n J} [Fintype J] {P : HeldParameters n}
    {I : EquationInstance 1 n Unit Unit J} (bind : HeldBinding P I)
    (r : Unit → ℝ) (hr : 0 ≤ r) : canonicalPresenceGradient I.presence r () = 1 := by
  unfold canonicalPresenceGradient
  rw [bind.presence]
  have hu : UniqueDiffOn ℝ {r : Unit → ℝ | 0 ≤ r} := by
    simpa only [Set.pi, Set.mem_univ, forall_const, Set.mem_Ici, Pi.le_def, Pi.zero_apply] using
      (UniqueDiffOn.pi (I := Set.univ) (fun (_ : Unit) _ ↦ uniqueDiffOn_Ici (0 : ℝ)))
  have hder : fderivWithin ℝ (fun r : Unit → ℝ ↦ r ()) {r | 0 ≤ r} r =
      ContinuousLinearMap.proj () :=
    (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).fderivWithin (hu r hr)
  rw [hder]
  simp

theorem held_assembled_flow {n J} [Fintype J] {P : HeldParameters n}
    {I : EquationInstance 1 n Unit Unit J} (bind : HeldBinding P I)
    (z : HeldState n) (hr : 0 ≤ z (.inl 1)) :
    heldRead (assembledDrift I.drift 0 1 (heldEmbed z)) = heldFullFlow P z := by
  have hg : canonicalPresenceGradient I.presence (fun _ ↦ z (.inl 1)) () = 1 :=
    held_presence_gradient bind _ (fun _ ↦ hr)
  have hd : I.drift.reward 0 = 0 := bind.delivery
  have hpr : assembledPresenceRate I.drift (heldEmbed z) 0 =
      P.lam * (z (.inl 0) - z (.inl 1)) := by
    simp only [assembledPresenceRate, Fintype.sum_unique]
    change canonicalPresenceGradient I.presence (fun _ ↦ z (.inl 1)) () *
      I.rate () * (z (.inl 0) - z (.inl 1)) = _
    rw [hg, bind.rate, one_mul]
  have hres (b : Fin n) : assembledResidual I.drift 0 (heldEmbed z) () b =
      (P.lam * (z (.inl 0) - z (.inl 1)) - z (.inl 1) / P.τ) * z (.inr b) := by
    simp only [assembledResidual, hd, Pi.zero_apply, Fin.sum_univ_one, zero_add, hpr]
    change (P.lam * (z (.inl 0) - z (.inl 1)) -
      I.presence (fun _ ↦ z (.inl 1)) / I.τ ()) * z (.inr b) = _
    rw [bind.presence, bind.τ]
  funext j
  rcases j with j | b
  · fin_cases j <;>
      simp [heldRead, heldEmbed, heldFullFlow, heldRaw, assembledDrift, EquationInstance.drift,
        assembledInputs, rawInput, normalizedTarget, pool, mindActivity, mindRelation,
        mindTrace, mindValue, bind.ν, bind.σ, bind.g, bind.β, bind.η, bind.τ,
        bind.rate, bind.transform, bind.drive, bind.residue, bind.presence, bind.gain]; ring
  · change I.presence (fun _ ↦ z (.inl 1)) * I.η b *
      I.response (assembledResidual I.drift 0 (heldEmbed z) ()) b = _
    rw [bind.response]
    change I.presence (fun _ ↦ z (.inl 1)) * I.η b *
      assembledResidual I.drift 0 (heldEmbed z) () b = _
    rw [hres, bind.presence, bind.η]
    dsimp [heldFullFlow]
    ring

theorem held_assembled_linearization {n J} [Fintype J] {P : HeldParameters n}
    {I : EquationInstance 1 n Unit Unit J} (bind : HeldBinding P I) {s w : ℝ}
    (hs : 0 < s) (hI : 0 < P.a + P.γ * s + w * s)
    (hden : P.σ + (P.a + P.γ * s + w * s) ≠ 0)
    (hx : (P.a + P.γ * s + w * s) / (P.σ + (P.a + P.γ * s + w * s)) - P.g = s)
    (hw : (1 - P.β) * P.a + P.β * s = w * (P.β + (1 - P.β) * s))
    (v : HeldState n) :
    HasDerivAt (fun t : ℝ ↦ heldRead (assembledDrift I.drift 0 1
      (heldEmbed (heldEquilibrium s w + t • v))))
      ((heldFullMatrix P s w).mulVec v) 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, 0 < (heldEquilibrium (n := n) s w + t • v) (.inl 1) := by
    have hc : Continuous (fun t : ℝ ↦ (heldEquilibrium (n := n) s w + t • v) (.inl 1)) :=
      by fun_prop
    apply hc.continuousAt.tendsto.eventually (lt_mem_nhds ?_)
    simpa [heldEquilibrium] using hs
  apply (held_full_linearization P hs hI hden hx hw v).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  exact held_assembled_flow bind _ ht.le

end
end MindFormal.CompanionAttention
