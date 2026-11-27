/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A946ScalarBridge.FrozenEvent

set_option linter.style.header false

namespace MindFormal.A946ScalarBridge
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- (1)--(7), (9) and (10) on one original native event, with enclosure and all read tests. -/
def frozenBridgeLaw : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (experiment : StateExperiment Ω N n T Λ J)
    (s0 : PhysicalState N n T Λ)
    (_hstart : ∀ z, experiment.start.state z = s0) {H : ℝ≥0}
    {X Xr ρW ρv KW Kv ϖx ϖW ϖv lam Lu Lq Lv LR Lψ Δu Δq d0 εu : ℝ}
    {Ureg : Set (Fin N → ℝ)}
    (ϖ Gd : CoordinateIndex (Fin N) n T Λ → ℝ) (_hϖ : ∀ c, 0 < ϖ c)
    (_hϖx : ∀ i, ϖ (.inr (.inl i)) ≤ ϖx) (_hϖW : ∀ i j, ϖ (.inl (i, j)) ≤ ϖW)
    (_hϖv : ∀ i b τ, ϖ (.inr (.inr (.inl (i, b, τ)))) ≤ ϖv)
    (_hϖx0 : 0 ≤ ϖx) (_hϖW0 : 0 ≤ ϖW) (_hϖv0 : 0 ≤ ϖv)
    (Eu : Set Ω) (_hEu : MeasurableSet Eu) (_hEuμ : 1 - εu ≤ experiment.ground.μ.real Eu)
    (_hEuU : ∀ z ∈ Eu, ∀ s ∈ Icc (0 : ℝ) H,
      (experiment.data.toPhysicalNoiseData.globalData z).input s ∈ Ureg)
    (_hXr : X ≤ Xr) (_hr0 : ∀ i l, mindTrace s0.val i l ≤ Xr) (_hlam0 : 0 ≤ lam)
    (_hlam : ∀ l, experiment.data.toPhysicalNoiseData.data.rate l ≤ lam)
    (_hKW0 : 0 ≤ KW) (_hKv0 : 0 ≤ Kv)
    (_hKW : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s (.inl (i, j))| ≤ KW)
    (_hKv : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (_hcW : KW * H + ϖW < ρW) (_hcv : Kv * H + ϖv < ρv)
    (_hcx : ∀ i, max (mindActivity s0.val i)
      (1 - experiment.data.toPhysicalNoiseData.data.activity.g) + 2 * ϖx ≤ X)
    (ub qb : ℝ → Fin N → ℝ) (xb0 : Fin N → ℝ) (xb : ℝ → Fin N → ℝ)
    (_hub : ∀ w ∈ Icc (0 : ℝ) H, 0 ≤ ub w ∧ ub w ∈ Ureg)
    (_hqb : ∀ w ∈ Icc (0 : ℝ) H, ∀ i, qb w i ∈ ({0, 1} : Set ℝ))
    (_hxb0 : ∀ i, 0 ≤ xb0 i ∧
      max (xb0 i) (1 - experiment.data.toPhysicalNoiseData.data.activity.g) ≤ X)
    (_hTbi : ∀ i, IntervalIntegrable (fun w ↦ normalizedTarget
      experiment.data.toPhysicalNoiseData.data.activity.σ
      experiment.data.toPhysicalNoiseData.data.activity.g
      (assembledInputs experiment.data.toPhysicalNoiseData.data (ub w) (qb w)
        (heldState s0.val (xb w))) i) volume 0 H)
    (_hxb : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, xb t i =
      expConv experiment.data.toPhysicalNoiseData.data.activity.ν (xb0 i)
        (fun w ↦ normalizedTarget experiment.data.toPhysicalNoiseData.data.activity.σ
          experiment.data.toPhysicalNoiseData.data.activity.g
          (assembledInputs experiment.data.toPhysicalNoiseData.data (ub w) (qb w)
            (heldState s0.val (xb w))) i) t)
    (_hd0 : ∀ i, |mindActivity s0.val i - xb0 i| ≤ d0)
    (_hLD : ∀ (ℓ : Fin N) (u u' : Fin N → ℝ) (q q' : ℝ) (v : Fin n → T → ℝ), u ∈ Ureg →
      u' ∈ Ureg → q ∈ ({0, 1} : Set ℝ) → q' ∈ ({0, 1} : Set ℝ) →
      (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ ρv) →
      |experiment.data.toPhysicalNoiseData.data.drive (u ℓ) q v -
        experiment.data.toPhysicalNoiseData.data.drive (u' ℓ) q' (mindValue s0.val ℓ)| ≤
        Lu * |u ℓ - u' ℓ| + Lq * |q - q'| + Lv * ‖v - mindValue s0.val ℓ‖)
    (_hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ Xr) →
      |experiment.data.toPhysicalNoiseData.data.residue r -
        experiment.data.toPhysicalNoiseData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (_hLψ : ∀ s s' (u u' q q' : Fin N → ℝ), InCorridorBox s0.val X Xr ρW ρv s →
      InCorridorBox s0.val X Xr ρW ρv s' → 0 ≤ u → u ∈ Ureg → 0 ≤ u' → u' ∈ Ureg →
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ) -
        experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u' q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ -
          corridorRaw experiment.data.toPhysicalNoiseData.data u' q' s' ℓ|)
    (_hLu0 : 0 ≤ Lu) (_hLq0 : 0 ≤ Lq) (_hLv0 : 0 ≤ Lv) (_hLR0 : 0 ≤ LR) (_hLψ0 : 0 ≤ Lψ)
    (_hui : ∀ z ∈ Eu, IntervalIntegrable (fun w ↦
      ‖(experiment.data.toPhysicalNoiseData.globalData z).input w - ub w‖) volume 0 H)
    (_hqi : ∀ z ∈ Eu, IntervalIntegrable (fun w ↦
      ‖(experiment.data.toPhysicalNoiseData.globalData z).pulse w - qb w‖) volume 0 H)
    (_hΔu : ∀ z ∈ Eu, ∀ t ∈ Icc (0 : ℝ) H,
      experiment.data.toPhysicalNoiseData.data.activity.ν * ∫ w in (0:ℝ)..t,
        Real.exp (-experiment.data.toPhysicalNoiseData.data.activity.ν * (t - w)) *
          ‖(experiment.data.toPhysicalNoiseData.globalData z).input w - ub w‖ ≤ Δu)
    (_hΔq : ∀ z ∈ Eu, ∀ t ∈ Icc (0 : ℝ) H,
      experiment.data.toPhysicalNoiseData.data.activity.ν * ∫ w in (0:ℝ)..t,
        Real.exp (-experiment.data.toPhysicalNoiseData.data.activity.ν * (t - w)) *
          ‖(experiment.data.toPhysicalNoiseData.globalData z).pulse w - qb w‖ ≤ Δq)
    (_hGd : ∀ c, ∀ x : MindState (Fin N) n T Λ, PhysicalMindState x →
      InCorridorBox s0.val X Xr ρW ρv x → ∀ u : Fin N → ℝ, 0 ≤ u → u ∈ Ureg →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
        ∑ k, (experiment.mind.amplitude (x, u, q) c k) ^ 2 ≤ Gd c ^ 2)
    (_hHE : H ≤ experiment.horizon)
    (_hboxR : ∀ x, InCorridorBox s0.val X Xr ρW ρv x → ‖x‖ < experiment.radius)
    (_hUR : ∀ u ∈ Ureg, ‖u‖ ≤ experiment.inputBound),
let d := experiment.data.toPhysicalNoiseData.data
    let ν := d.activity.ν
    let εW := KW * H + ϖW
    let εv := Kv * H + ϖv
    let εr := min Xr (lam * Xr * H)
    let LT := (Fintype.card (Fin N) : ℝ) * Lψ / d.activity.σ
    let Lstar := Lψ / d.activity.σ * ∑ ℓ, ∑ j, |mindRelation s0.val ℓ j|
    let εT := LT * ((Lv * εv + LR * εr + (Fintype.card (Fin N) : ℝ) * X * εW) *
      (1 - Real.exp (-ν * H)) + Lu * Δu + Lq * Δq)
    let εx := (d0 + 2 * ϖx + εT) * Real.exp (ν * Lstar * H)
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (εu + ∑ c ∈ Finset.univ.filter (fun c ↦ Gd c ≠ 0),
        2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H)))) ≤ experiment.ground.μ.real good ∧
      (∀ z ∈ good, experiment.OnOwnNoise z H ∧ ∀ t ∈ Icc (0 : ℝ) H,
        let st := (experiment.data.toPhysicalNoiseData.globalData z).state t
        (∀ i, |mindActivity st i - xb t i| ≤ εx) ∧
        (∀ i j, |mindRelation st i j - mindRelation s0.val i j| ≤ εW) ∧
        (∀ i b τ, |mindValue st i b τ - mindValue s0.val i b τ| ≤ εv) ∧
        (∀ i l, |mindTrace st i l - mindTrace s0.val i l| ≤ εr) ∧
        ∀ (Sc : ℝ → (Fin n → T → ℝ) → ℝ) (LSx LSv : ℝ), 0 ≤ LSx → 0 ≤ LSv →
          (∀ i x x' (v : Fin n → T → ℝ), 0 ≤ x → x ≤ X → 0 ≤ x' → x' ≤ X →
            (∀ b τ, |v b τ - mindValue s0.val i b τ| ≤ ρv) →
            |Sc x v - Sc x' (mindValue s0.val i)| ≤
              LSx * |x - x'| + LSv * ‖v - mindValue s0.val i‖) →
          ∀ i, |Sc (mindActivity st i) (mindValue st i) - Sc (xb t i) (mindValue s0.val i)| ≤
            LSx * εx + LSv * εv) ∧
      ∀ z ∈ good, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        |mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state t) i - xb t i| ≤
          (d0 + 2 * ϖx + εT) * dampedAmplification ν Lstar H ∧
        (xb0 i = mindActivity s0.val i →
          |mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state t) i - xb t i| ≤
            2 * ϖx + (1 - d.activity.g) * (1 - Real.exp (-ν * t)))

theorem frozen_bridge_law : frozenBridgeLaw := @frozen_native_bridge

end
end MindFormal.A946ScalarBridge
