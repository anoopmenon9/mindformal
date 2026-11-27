import MindFormal.Example.PageReductions.FlatRun
set_option linter.style.header false

/-! The entire NC1 neutral primitive family. Both value time constants are
arbitrary positive numbers; the constant positive noises use distinct original sources. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
abbrev Coord (N : ℕ) := PageReductions.Flat.Coord N

structure Parameters where
  activity : ActivityParameters
  β : ℝ
  m : ℝ
  rate : ℝ
  η : ℝ
  τ : ℝ
  sx : ℝ
  sW : ℝ
  sv : ℝ
  β_pos : 0 < β
  β_lt_one : β < 1
  m_pos : 0 < m
  rate_pos : 0 < rate
  η_pos : 0 < η
  τ_pos : 0 < τ
  sx_pos : 0 < sx
  sW_pos : 0 < sW
  sv_pos : 0 < sv

variable {N : ℕ}

def noise (P : Parameters) (c : Coord N) : ℝ := match c with
  | .inl _ => P.sW
  | .inr (.inl _) => P.sx
  | .inr (.inr (.inl _)) => P.sv
  | .inr (.inr (.inr _)) => P.sx

theorem noise_pos (P : Parameters) (c : Coord N) : 0 < noise P c := by
  rcases c with c | (c | (c | c))
  · exact P.sW_pos
  · exact P.sx_pos
  · exact P.sv_pos
  · exact P.sx_pos

def flat (P : Parameters) : PageReductions.Flat.Parameters N where
  activity := P.activity
  β := P.β
  focus := 1/8
  residue := 0
  gain := P.m
  rate := P.rate
  saturated := false
  κ := 0
  awareness := 0
  attention := 2
  action := 3
  outputs := fun _ ↦ true
  pause := fun _ ↦ 1
  noise := noise P
  source := id
  β_pos := P.β_pos
  β_lt_one := P.β_lt_one
  focus_pos := by norm_num
  gain_pos := P.m_pos
  rate_pos := P.rate_pos
  awareness_nonneg := le_rfl
  pause_pos := fun _ ↦ by norm_num
  noise_pos := noise_pos P
  κ_nonnegative := fun _ _ ↦ by simp

def mind (P : Parameters) : EquationInstance N 1 Unit Unit (Coord N) :=
  { PageReductions.Flat.mind (flat P) with η := fun _ ↦ P.η, τ := fun _ ↦ P.τ }

theorem admission (P : Parameters) : InstanceAdmission (mind (N := N) P) := by
  refine { PageReductions.Flat.admission (flat P) with
    horizon_positive := fun _ ↦ P.τ_pos
    horizon_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    learning_positive := fun _ ↦ P.η_pos
    regular := by
      have h := PageReductions.Flat.regular (flat (N := N) P)
      exact ⟨h.transform,h.drive,h.residue,h.presence,h.reward,h.response,h.gain,
        h.beta_nonnegative,h.beta_le_one,h.drive_growth,h.reward_growth,
        h.response_growth,h.gain_bound⟩ }

def constantNoise (P : Parameters) : ConstantInstanceNoise (mind (N := N) P) :=
  ⟨PageReductions.Flat.matrix (flat P),fun _ ↦ rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def experimentWorld (P : Parameters) (G : EquationGround Ω (Coord N))
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    (W : ConstructedWorld (mind P) G) :
    StateExperiment Ω N 1 Unit Unit (Coord N) where
  mind := mind P
  admission := admission P
  ground := G
  completed := hG
  world := W
  start := ⟨fun _ ↦ PageReductions.Flat.zeroState,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := noise P
  bound_pos := noise_pos P
  amp_bound := by
    intro c z _ _ _
    change (∑ j,(PageReductions.Flat.matrix (flat P) c j)^2) ≤ (noise P c)^2
    have hh (c : Coord N) :
        (∑ j, (if j = c then noise P c else 0)^2) = (noise P c)^2 := by
      simp only [ite_pow,zero_pow (by decide : 2 ≠ 0)]
      rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rcases c with c | (c | (c | c))
    · exact (hh _).le
    · exact (hh _).le
    · exact (hh _).le
    · simpa [PageReductions.Flat.matrix] using sq_nonneg (noise P (.inr (.inr (.inr c))))

end
end MindFormal.A617Judgment.EpisodeFamily
