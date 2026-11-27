import MindFormal.Run.ScoreCorridor
import MindFormal.Run.A595Carried.Trace
import MindFormal.Run.A641Awareness.ReadBar
import MindFormal.Run.ActualWriting
import MindFormal.Equations.CompanionNoisePilot.Completion
import MindFormal.Tools.A910SearchReturns.Restart
set_option linter.style.header false
set_option linter.style.longLine false

/-! The 11.6 cue witness family: two contents (0 the cue, 1 the thought it
learns to reach), ν=σ=λ=τ=η=1, g = α = 1/20000, β = 1/2, ψ(z)=[z]₊, zero
residue, c(r)=r, D(u,q,v)=u+q, identity k, no primary delivery, constant
write gain 1/50000, Y=O=x with attention and action bars 1. The world
co-presents both contents at input 1 before time 200, leaves a blank until
212, and then presents the cue alone at strength κ. Every coefficient is
value-blind, so values enter no activity or relation. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

abbrev CueState := MindState (Fin 2) 1 Unit Unit

/-- The family's complete coefficients. -/
def cueData : MindDriftData (Fin 2) 1 Unit Unit where
  activity := pilotActivity (1 / 20000) (by norm_num) (by norm_num)
  transform := pilotTransform
  β := 1 / 2
  η _ := 1
  τ _ := 1
  rate _ := 1
  drive u q _ := u + q
  residue _ := 0
  presence r := r ()
  presenceDerivative _ _ := 1
  reward _ _ := 0
  response δ := δ
  gain _ := 1 / 50000

/-- Y = O = x; awareness bar 1/20000; attention and action bars 1. -/
def cueReads : PhysicalNativeReads 2 1 Unit where
  attention := ⟨fun z ↦ z.val.1, by fun_prop⟩
  output := ⟨fun z ↦ z.val.1, by fun_prop⟩
  outputs _ := true
  awarenessBar := 1 / 20000
  attentionBar := 1
  actionBar := 1

/-- The world: both contents at 1 before 200, a blank until 212, then the cue alone at κ. -/
def cueSched (κ t : ℝ) (i : Fin 2) : ℝ :=
  if t < 200 then 1 else if t < 212 then 0 else if i = 0 then κ else 0

/-- One actual run of the family under the schedule with cue strength κ. -/
structure CueSetup (G : PhysicalGlobalData 2 1 Unit Unit) (κ : ℝ) : Prop where
  data : G.data = cueData
  input : ∀ t, 0 ≤ t → G.input t = cueSched κ t
  reads : G.reads = cueReads
  start : G.state 0 = 0
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ 1

/-- Every original innovation within b through 218. -/
def CueNoise (G : PhysicalGlobalData 2 1 Unit Unit) (b : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 218, ∀ c, |G.driver t.toNNReal c| ≤ b

variable {G : PhysicalGlobalData 2 1 Unit Unit} {κ : ℝ}

/-- The prediction Σ_j W_ij x_j. -/
def cuePred (s : CueState) (i : Fin 2) : ℝ :=
  mindRelation s i 0 * mindActivity s 0 + mindRelation s i 1 * mindActivity s 1

/-- I's transformed inputs: [u_i + q_i + Σ_j W_ij x_j]₊. -/
theorem cue_inputs (u q : Fin 2 → ℝ) (s : CueState) (i : Fin 2) :
    assembledInputs cueData u q s i = max (u i + q i + cuePred s i) 0 := by
  simp [assembledInputs, rawInput, cueData, pilotTransform, cuePred, Fin.sum_univ_two]

/-- The complete II drift of W_ij: gain times the full writer. -/
theorem cue_link_drift (u q : Fin 2 → ℝ) (s : CueState) (i j : Fin 2) :
    assembledDrift cueData u q s (.inl (i, j)) = 1 / 50000 *
      (1 / 2 * mindTrace s j () * (u i + q i - cuePred s i) +
        1 / 2 * mindActivity s i * (mindTrace s j () - mindRelation s i j)) := by
  simp only [assembledDrift, Sum.elim_inl, cuePred, Fin.sum_univ_two]
  simp only [cueData]
  ring

/-- The normalized clipped target on the two-content pool. -/
theorem cue_target_eq (J : Fin 2 → ℝ) (i : Fin 2) :
    normalizedTarget cueData.activity.σ cueData.activity.g J i =
      max (J i / (1 + J 0 + J 1) - 1 / 20000) 0 := by
  simp [normalizedTarget, pool, cueData, pilotActivity, Fin.sum_univ_two, add_assoc]

theorem CueSetup.target (S : CueSetup G κ) (i : Fin 2) {s : ℝ} (hs : 0 ≤ s) :
    G.target i s = max (max (cueSched κ s i + G.pulse s i + cuePred (G.state s) i) 0 /
      (1 + max (cueSched κ s 0 + G.pulse s 0 + cuePred (G.state s) 0) 0 +
        max (cueSched κ s 1 + G.pulse s 1 + cuePred (G.state s) 1) 0) - 1 / 20000) 0 := by
  unfold PhysicalGlobalData.target
  rw [S.data, S.input s hs, cue_target_eq]
  simp only [cue_inputs]

theorem CueSetup.nu (S : CueSetup G κ) : G.data.activity.ν = 1 := by
  rw [S.data]; rfl

theorem CueSetup.g (S : CueSetup G κ) : G.data.activity.g = 1 / 20000 := by
  rw [S.data]; rfl

theorem CueSetup.conv (S : CueSetup G κ) (i : Fin 2) (t : ℝ) :
    G.targetConv i t = expConv 1 0 (G.target i) t := by
  unfold PhysicalGlobalData.targetConv
  rw [S.nu, S.start]; rfl

/-- D4 from the empty start: the trace is the unit-rate convolution of activity. -/
theorem CueSetup.trace (S : CueSetup G κ) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (G.state t) i () = expConv 1 0 (fun s ↦ mindActivity (G.state s) i) t := by
  rw [A595Carried.actual_trace_convolution G i () ht, expConv_eq]
  have hr : G.data.rate () = 1 := by rw [S.data]; rfl
  rw [hr, S.start]
  simp [mindTrace]

/-- Links start at zero: W_ij(t) is its full drift integral plus its innovation. -/
theorem CueSetup.link (S : CueSetup G κ) (i j : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    mindRelation (G.state t) i j =
      (∫ s in (0 : ℝ)..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)))
        + G.driver t.toNNReal (.inl (i, j)) := by
  have h := physicalGlobal_increment G (.inl (i, j)) rfl le_rfl ht
  have h0 : G.state 0 (.inl (i, j)) = 0 := by rw [S.start]; rfl
  rw [h0] at h
  have hz : G.driver (0 : ℝ).toNNReal (.inl (i, j)) = 0 := by
    rw [Real.toNNReal_zero, G.driver_zero]; rfl
  rw [hz] at h
  change G.state t (.inl (i, j)) = _
  linarith

/-- With every activity below the attention bar on [0,H], no focus occurs and q = 0. -/
theorem CueSetup.pulse_zero (S : CueSetup G κ) (H : ℝ≥0)
    (hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, mindActivity (G.state t) i < 1) :
    ∀ t ∈ Icc (0 : ℝ) H, G.pulse t = 0 := by
  apply A641Awareness.pulse_zero_of_attention_quiet G H
  intro t ht i
  rw [S.reads]
  exact hx t ht i

end
end MindFormal.A910SearchReturns
