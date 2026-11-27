/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.OwnCorridor
import MindFormal.Run.LearningBrownianEvent
import MindFormal.Run.A946ScalarBridge.FrozenDamped
import MindFormal.Run.A946ScalarBridge.BridgeMargins

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A946ScalarBridge
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The complete sharp held-bank bridge, with original state-dependent rows,
full writers, all pool contributors, and changing input/focus allowances.
The enclosing box is proved on the probability event. -/
theorem frozen_native_bridge (experiment : StateExperiment Ω N n T Λ J)
    (s0 : PhysicalState N n T Λ)
    (hstart : ∀ z, experiment.start.state z = s0) {H : ℝ≥0}
    {X Xr ρW ρv KW Kv ϖx ϖW ϖv lam Lu Lq Lv LR Lψ Δu Δq d0 εu : ℝ}
    {Ureg : Set (Fin N → ℝ)}
    (ϖ Gd : CoordinateIndex (Fin N) n T Λ → ℝ) (hϖ : ∀ c, 0 < ϖ c)
    (hϖx : ∀ i, ϖ (.inr (.inl i)) ≤ ϖx) (hϖW : ∀ i j, ϖ (.inl (i, j)) ≤ ϖW)
    (hϖv : ∀ i b τ, ϖ (.inr (.inr (.inl (i, b, τ)))) ≤ ϖv)
    (hϖx0 : 0 ≤ ϖx) (hϖW0 : 0 ≤ ϖW) (hϖv0 : 0 ≤ ϖv)
    (Eu : Set Ω) (hEu : MeasurableSet Eu) (hEuμ : 1 - εu ≤ experiment.ground.μ.real Eu)
    (hEuU : ∀ z ∈ Eu, ∀ s ∈ Icc (0 : ℝ) H,
      (experiment.data.toPhysicalNoiseData.globalData z).input s ∈ Ureg)
    (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace s0.val i l ≤ Xr) (hlam0 : 0 ≤ lam)
    (hlam : ∀ l, experiment.data.toPhysicalNoiseData.data.rate l ≤ lam)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hcW : KW * H + ϖW < ρW) (hcv : Kv * H + ϖv < ρv)
    (hcx : ∀ i, max (mindActivity s0.val i)
      (1 - experiment.data.toPhysicalNoiseData.data.activity.g) + 2 * ϖx ≤ X)
    (ub qb : ℝ → Fin N → ℝ) (xb0 : Fin N → ℝ) (xb : ℝ → Fin N → ℝ)
    (hub : ∀ w ∈ Icc (0 : ℝ) H, 0 ≤ ub w ∧ ub w ∈ Ureg)
    (hqb : ∀ w ∈ Icc (0 : ℝ) H, ∀ i, qb w i ∈ ({0, 1} : Set ℝ))
    (hxb0 : ∀ i, 0 ≤ xb0 i ∧
      max (xb0 i) (1 - experiment.data.toPhysicalNoiseData.data.activity.g) ≤ X)
    (hTbi : ∀ i, IntervalIntegrable (fun w ↦ normalizedTarget
      experiment.data.toPhysicalNoiseData.data.activity.σ
      experiment.data.toPhysicalNoiseData.data.activity.g
      (assembledInputs experiment.data.toPhysicalNoiseData.data (ub w) (qb w)
        (heldState s0.val (xb w))) i) volume 0 H)
    (hxb : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, xb t i =
      expConv experiment.data.toPhysicalNoiseData.data.activity.ν (xb0 i)
        (fun w ↦ normalizedTarget experiment.data.toPhysicalNoiseData.data.activity.σ
          experiment.data.toPhysicalNoiseData.data.activity.g
          (assembledInputs experiment.data.toPhysicalNoiseData.data (ub w) (qb w)
            (heldState s0.val (xb w))) i) t)
    (hd0 : ∀ i, |mindActivity s0.val i - xb0 i| ≤ d0)
    (hLD : ∀ (ℓ : Fin N) (u u' : Fin N → ℝ) (q q' : ℝ) (v : Fin n → T → ℝ), u ∈ Ureg →
      u' ∈ Ureg → q ∈ ({0, 1} : Set ℝ) → q' ∈ ({0, 1} : Set ℝ) →
      (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ ρv) →
      |experiment.data.toPhysicalNoiseData.data.drive (u ℓ) q v -
        experiment.data.toPhysicalNoiseData.data.drive (u' ℓ) q' (mindValue s0.val ℓ)| ≤
        Lu * |u ℓ - u' ℓ| + Lq * |q - q'| + Lv * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ Xr) →
      |experiment.data.toPhysicalNoiseData.data.residue r -
        experiment.data.toPhysicalNoiseData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s' (u u' q q' : Fin N → ℝ), InCorridorBox s0.val X Xr ρW ρv s →
      InCorridorBox s0.val X Xr ρW ρv s' → 0 ≤ u → u ∈ Ureg → 0 ≤ u' → u' ∈ Ureg →
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ) -
        experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u' q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ -
          corridorRaw experiment.data.toPhysicalNoiseData.data u' q' s' ℓ|)
    (hLu0 : 0 ≤ Lu) (hLq0 : 0 ≤ Lq) (hLv0 : 0 ≤ Lv) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hui : ∀ z ∈ Eu, IntervalIntegrable (fun w ↦
      ‖(experiment.data.toPhysicalNoiseData.globalData z).input w - ub w‖) volume 0 H)
    (hqi : ∀ z ∈ Eu, IntervalIntegrable (fun w ↦
      ‖(experiment.data.toPhysicalNoiseData.globalData z).pulse w - qb w‖) volume 0 H)
    (hΔu : ∀ z ∈ Eu, ∀ t ∈ Icc (0 : ℝ) H,
      experiment.data.toPhysicalNoiseData.data.activity.ν * ∫ w in (0:ℝ)..t,
        Real.exp (-experiment.data.toPhysicalNoiseData.data.activity.ν * (t - w)) *
          ‖(experiment.data.toPhysicalNoiseData.globalData z).input w - ub w‖ ≤ Δu)
    (hΔq : ∀ z ∈ Eu, ∀ t ∈ Icc (0 : ℝ) H,
      experiment.data.toPhysicalNoiseData.data.activity.ν * ∫ w in (0:ℝ)..t,
        Real.exp (-experiment.data.toPhysicalNoiseData.data.activity.ν * (t - w)) *
          ‖(experiment.data.toPhysicalNoiseData.globalData z).pulse w - qb w‖ ≤ Δq)
    (hGd : ∀ c, ∀ x : MindState (Fin N) n T Λ, PhysicalMindState x →
      InCorridorBox s0.val X Xr ρW ρv x → ∀ u : Fin N → ℝ, 0 ≤ u → u ∈ Ureg →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
        ∑ k, (experiment.mind.amplitude (x, u, q) c k) ^ 2 ≤ Gd c ^ 2)
    (hHE : H ≤ experiment.horizon)
    (hboxR : ∀ x, InCorridorBox s0.val X Xr ρW ρv x → ‖x‖ < experiment.radius)
    (hUR : ∀ u ∈ Ureg, ‖u‖ ≤ experiment.inputBound) :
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
            2 * ϖx + (1 - d.activity.g) * (1 - Real.exp (-ν * t))) := by
  intro d ν εW εv εr LT Lstar εT εx
  obtain ⟨good, hgm, hgsub, hgμ, hown⟩ := experiment.corridor_own s0 hstart hHE ϖ Gd hϖ hGd hϖx
    hϖW hϖv hXr hr0 hlam hKW0 hKv0 hKW hKv hcW hcv hcx hboxR hUR (fun _ ↦ H)
    (fun _ ↦ ⟨H.coe_nonneg, le_rfl⟩) Eu hEu hEuμ hEuU
  have hgξ := fun z hz ↦ (hown z hz).2
  have hcorr := sharp_corridor_of_event experiment.toNoise s0 hstart ϖ hϖx hϖW hϖv
    hϖx0 hϖW0 hϖv0 Eu hEuU hXr hr0 hlam0 hlam hKW0 hKv0 hKW hKv hcW hcv hcx ub qb xb0 xb hub hqb
    hxb0 hTbi hxb hd0 hLD hLR hLψ hLu0 hLq0 hLv0 hLR0 hLψ0 hui hqi hΔu hΔq good hgsub hgξ
  refine ⟨good, hgm, hgμ, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, hcorr z hz⟩
    have h := (hown z hz).1
    rwa [Real.toNNReal_coe] at h
  · intro z hz t ht i
    let G := experiment.data.toPhysicalNoiseData.globalData z
    have hdata : G.data = d := rfl
    have h0 : G.state 0 = s0.val := by
      rw [physicalGlobal_state_zero]
      change (experiment.start.state z).val = s0.val
      rw [hstart z]
    have hzE := hgsub hz
    have hξx : ∀ s ∈ Icc (0 : ℝ) H, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ ϖx :=
      fun s hs i ↦ (hgξ z hz s hs _).le.trans (hϖx i)
    have hξW : ∀ s ∈ Icc (0 : ℝ) H, ∀ i j, |G.driver s.toNNReal (.inl (i, j))| ≤ ϖW :=
      fun s hs i j ↦ (hgξ z hz s hs _).le.trans (hϖW i j)
    have hξv : ∀ s ∈ Icc (0 : ℝ) H, ∀ i b τ,
        |G.driver s.toNNReal (.inr (.inr (.inl (i, b, τ))))| ≤ ϖv :=
      fun s hs i b τ ↦ (hgξ z hz s hs _).le.trans (hϖv i b τ)
    have hLD' : ∀ w ∈ Icc (0 : ℝ) H, ∀ (ℓ : Fin N) (v : Fin n → T → ℝ),
        (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ ρv) →
        |G.data.drive (G.input w ℓ) (G.pulse w ℓ) v -
          G.data.drive (ub w ℓ) (qb w ℓ) (mindValue s0.val ℓ)| ≤
          Lu * |G.input w ℓ - ub w ℓ| + Lq * |G.pulse w ℓ - qb w ℓ| +
            Lv * ‖v - mindValue s0.val ℓ‖ :=
      fun w hw ℓ v hv ↦ hLD ℓ (G.input w) (ub w) (G.pulse w ℓ) (qb w ℓ) v
        (hEuU z hzE w hw) (hub w hw).2 (G.pulse_mem w ℓ) (hqb w hw ℓ) hv
    have hdamp := frozen_damped_corridor G (t1 := H) (H := H) le_rfl hXr
      (by rw [h0]; exact hr0) hlam0 hlam hKW0 hKv0 hϖx0 hϖW0 hϖv0 (hEuU z hzE)
      (by rw [h0]; exact hKW) (by rw [h0]; exact hKv) hξx hξW hξv hcW hcv
      (by rw [h0]; exact hcx) ub qb xb0 xb hub hqb hxb0
      (by unfold PhysicalGlobalData.heldTarget; rw [h0]; exact hTbi)
      (by unfold PhysicalGlobalData.heldTarget; rw [h0]; exact hxb)
      (by rw [h0]; exact hd0) (by rw [h0]; exact hLD')
      (by rw [h0]; exact hLR) (by rw [h0]; exact hLψ)
      hLu0 hLq0 hLv0 hLR0 hLψ0 (hui z hzE) (hqi z hzE) (hΔu z hzE) (hΔq z hzE)
    rw [h0] at hdamp
    refine ⟨hdamp t ht i, ?_⟩
    intro hinit
    let R := fun w ↦ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (ub w) (qb w) (heldState s0.val (xb w))) i
    have hsub : uIcc 0 t ⊆ uIcc 0 (H : ℝ) := by
      rw [uIcc_of_le ht.1, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl ht.2
    have hc := native_coarse_corridor G i ht.1 R ((hTbi i).mono_set hsub)
      (fun w _ ↦ ⟨(assembledTarget_bounds d (ub w) (qb w) _ i).1,
        (assembledTarget_bounds d (ub w) (qb w) _ i).2.le⟩)
      (fun s hs ↦ hξx s ⟨hs.1, hs.2.trans ht.2⟩ i)
    rw [h0, ← hinit, hdata] at hc
    simpa only [hxb t ht i, R, G, d, ν] using hc

end
end MindFormal.A946ScalarBridge
