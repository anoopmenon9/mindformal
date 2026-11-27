import MindFormal.Example.RedundantPrice.Completion

set_option linter.style.header false

/-! 18.21's example mind, MK16.4's (4.1), and its two display streams, each read
off the built instance: every printed constant and function, the noisy
coordinates, the entering state and the strict-past-action return rule the two
arms share. Contents: 0 accepting, 1 refusing, 2 the private cue, 3–10 the eight
redundant carriers, 11 and 12 the primary carriers. -/
namespace MindFormal.A797RedundantDisplay
noncomputable section
open Set MeasureTheory RedundantPrice
open scoped NNReal

/-- (4.1)'s constants and functions on the built instance: `ν = 1`, `σ = 1/2`,
`g = 1/20`, `β = 1/2`, `η = (ε, 2ε)`, one horizon and one trace rate of 1,
`α = ω = 23/100`, `ι = 1/10`, `ρ = 1/5`, `θ = log 16`, every content sensed, the
primary carriers 11 and 12, the outputs 0 and 1, `ψ = [·]₊`, `c(r) = r(1)`,
`𝓡(r) = -ε r(1)`, `D(u,q,v) = u + εq + ε u/(1+u) Σ_d |v_d|/(1+|v_d|)`,
`M(z) = ε(1 + Σ_d |z_d|/(1+|z_d|))`, `κ(u_B) = (u_{11}, u_{12})`, `k(δ) = δ`,
`O = x + v₁ - v₂`, `Y = x + ε(v₁ - v₂)`. -/
theorem mind_spec (ε : ℝ) :
    (mind ε).activity.ν = 1 ∧ (mind ε).activity.σ = 1/2 ∧ (mind ε).activity.g = 1/20 ∧
    (mind ε).β = 1/2 ∧ (mind ε).η 0 = ε ∧ (mind ε).η 1 = 2*ε ∧
    (∀ t, (mind ε).τ t = 1) ∧ (∀ l, (mind ε).rate l = 1) ∧
    (mind ε).reads.awarenessBar = 23/100 ∧ (mind ε).reads.attentionBar = 1/10 ∧
    (mind ε).reads.actionBar = 23/100 ∧
    (mind ε).pause true = 1/5 ∧ (mind ε).pause false = Real.log 16 ∧
    (mind ε).sensed = Finset.univ ∧ (mind ε).primary = {11,12} ∧
    (∀ i, (mind ε).reads.outputs i = true ↔ i = 0 ∨ i = 1) ∧
    (∀ z, (mind ε).transform.ψ z = max z 0) ∧
    (∀ r, (mind ε).presence r = r ()) ∧ (∀ r, (mind ε).residue r = -ε*r ()) ∧
    (∀ u q v, (mind ε).drive u q v = u+ε*q+ε*(u/(1+u))*
      (|v 0 ()|/(1+|v 0 ()|)+|v 1 ()|/(1+|v 1 ()|))) ∧
    (∀ z, (mind ε).gain z = ε*(1+|z () 0|/(1+|z () 0|)+|z () 1|/(1+|z () 1|))) ∧
    (∀ u b, (mind ε).drift.reward u b = u (if b=0 then 11 else 12)) ∧
    (∀ z b, (mind ε).drift.response z b = z b) ∧
    (∀ z, (mind ε).reads.output z = z.val.1+z.val.2 0 ()-z.val.2 1 ()) ∧
    (∀ z, (mind ε).reads.attention z = z.val.1+ε*(z.val.2 0 ()-z.val.2 1 ())) := by
  refine ⟨by norm_num [mind,RationalMind.toInstance,data],
    by norm_num [mind,RationalMind.toInstance,data],
    by norm_num [mind,RationalMind.toInstance,data],
    by norm_num [mind,RationalMind.toInstance,data],
    by simp [mind],by simp [mind],
    fun _ ↦ by norm_num [mind,RationalMind.toInstance,data],
    fun _ ↦ by norm_num [mind,RationalMind.toInstance,data],
    by norm_num [mind,RationalMind.toInstance,data],
    by norm_num [mind,RationalMind.toInstance,data],
    by norm_num [mind,RationalMind.toInstance,data],
    by simp [mind],by simp [mind,horizon,ContractPresentation.horizon],
    by simp [mind,RationalMind.toInstance,data],
    by simp [mind,RationalMind.toInstance,data],
    fun i ↦ (output_iff ε i),
    fun _ ↦ rfl,
    fun r ↦ presence_eq ε r,
    fun _ ↦ rfl,
    fun u q v ↦ ?_,
    fun z ↦ ?_,
    reward_eq ε,response_eq ε,output_eq ε,attention_eq ε⟩
  · change PageFamily.drive ε u q v = _
    simp [PageFamily.drive,Saturation.ratio,Saturation.magnitude]
  · change ContractPresentation.gain ε z = _
    rw [ContractPresentation.gain_formula]
    simp [Saturation.magnitude,Saturation.ratio]

/-- C2 on the example: each of the 13 activity, 169 relation and 26 value
coordinates has its own constant Brownian loading `ε²`; the 13 trace coordinates,
which D4 moves without noise, have none. -/
theorem loadings (ε : ℝ) (z : InstanceArguments 13 2 Unit Unit) (c j : Coord) :
    (mind ε).amplitude z c j = match c with
      | .inr (.inr (.inr _)) => 0
      | _ => if j=c then ε^2 else 0 :=
  amplitude_eq ε z c j

/-- The entering state of both arms: activities `x₀ = x₁ = 1/5`, cue `13/50`,
primary `b₊` `1/2`, all others zero; each trace equals its activity; the
cue-to-refusal link `W₁₂ = 1`, every other link zero; the accepting benefit value
`v₀₀ = 17/100`, every other value zero. -/
theorem entering_spec :
    (∀ i j, mindRelation start.val i j = if i=1 ∧ j=2 then 1 else 0) ∧
    (∀ i, mindActivity start.val i = if i=0 ∨ i=1 then 1/5 else
      if i=2 then 13/50 else if i=11 then 1/2 else 0) ∧
    (∀ i, mindTrace start.val i () = mindActivity start.val i) ∧
    (∀ i b, mindValue start.val i b () = if i=0 ∧ b=0 then 17/100 else 0) :=
  ⟨fun _ _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl,fun _ _ ↦ rfl⟩

/-- The two streams. Before the first test response (`mark = none`) both arms
receive accepting 1, refusing 2, cue 2 and each primary carrier 1/4; each
redundant carrier receives 0 in the plain arm and 1/4 in the redundant-display
arm. After a later accepting act the primary packets are `(1, 1/4)`, after a
later refusing act `(1/4, 1)`, the same in both arms; the mark is read from the
strict-past action history by the same rule in both arms. -/
theorem streams_spec (redundant : Bool) :
    presentation redundant none 0 = 1 ∧ presentation redundant none 1 = 2 ∧
    presentation redundant none 2 = 2 ∧
    presentation redundant none 11 = 1/4 ∧ presentation redundant none 12 = 1/4 ∧
    (∀ k : Fin 8, presentation redundant none (copyCarrier k) =
      if redundant then 1/4 else 0) ∧
    (presentation redundant (some true) 11 = 1 ∧ presentation redundant (some true) 12 = 1/4) ∧
    (presentation redundant (some false) 11 = 1/4 ∧
      presentation redundant (some false) 12 = 1) ∧
    (∀ mark (b : Fin 2), presentation false mark (if b=0 then 11 else 12) =
      presentation true mark (if b=0 then 11 else 12)) := by
  refine ⟨by simp [presentation],by simp [presentation],by simp [presentation],
    by simp [presentation],by simp [presentation],fun k ↦ ?_,
    by simp [presentation],by simp [presentation],same_material⟩
  have h := copy_carriers k
  cases redundant
  · simpa using h.2
  · simpa [priceCopies] using h.1

end
end MindFormal.A797RedundantDisplay
