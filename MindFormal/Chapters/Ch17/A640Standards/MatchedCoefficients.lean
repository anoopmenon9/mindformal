import MindTag
import MindFormal.Chapters.Ch17.A640Standards.FiniteStandards

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards
noncomputable section
open Set
open scoped BigOperators

/-- Changing one learning rate changes its whole signed III writer. Every
other coordinate, including both gain-weighted II writers, is unchanged at
this matched state. All residual kinds, horizons and D4 terms are retained. -/
@[clause "19.22" 56]
theorem result_19_22_56_L641 {C T Λ : Type*} [Fintype C] [Fintype Λ] {n : ℕ}
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ)
    (b : Fin n) (δ : ℝ) (c : CoordinateIndex C n T Λ) :
    assembledDrift {d with η := Function.update d.η b (d.η b + δ)} u q s c =
      assembledDrift d u q s c +
      (match c with
      | .inr (.inr (.inl (i,k,a))) =>
        if k = b then d.presence (mindTrace s i) * δ *
          d.response (assembledResidual d u s a) k else 0
      | _ => 0) := by
  classical
  have hR : assembledResidual {d with η := Function.update d.η b (d.η b + δ)} u s =
      assembledResidual d u s := rfl
  have hI : assembledInputs {d with η := Function.update d.η b (d.η b + δ)} u q s =
      assembledInputs d u q s := rfl
  rcases c with ij | c
  · simp [assembledDrift, hR]
  rcases c with i | c
  · simp [assembledDrift, hI]
  rcases c with ⟨i,k,a⟩ | il
  · by_cases hk : k = b
    · subst k
      simp only [assembledDrift, hR, Sum.elim_inr, Sum.elim_inl,
        Function.update_self, ↓reduceIte]
      ring
    · simp [assembledDrift, hR, hk]
  · simp [assembledDrift]

/-- Value magnitude has the drive direction declared by admission. This is
an instantaneous partial with the same external input and focus mode. -/
@[clause "19.22" 57]
theorem result_19_22_57_L641 {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (u q : ℝ) (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ))
    (v w : Fin n → T → ℝ) (h : ∀ b t, |v b t| ≤ |w b t|) :
    I.drive u q v ≤ I.drive u q w := A.drive_magnitude_monotone u hu q hq v w h

/-- The signed orientation of each Y/O value coordinate is supplied by the
admitted readout, uniformly in every other coordinate. No episode ordering
or globally positive signed orientation follows. -/
@[clause "19.22" 58]
theorem result_19_22_58_L641 {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (A : InstanceAdmission I) :
    ReadValueMonotone I.reads.attention ∧ ReadValueMonotone I.reads.output :=
  ⟨A.attention_value_monotone, A.output_value_monotone⟩

/-- The action read keeps its own declared signed orientation at each
value coordinate, with arbitrary activities and remaining value coordinates. -/
@[clause "19.22" 61]
theorem result_19_22_61_L641 {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (A : InstanceAdmission I) :
    ReadValueMonotone I.reads.output := A.output_value_monotone

/-- A calibrated interior drift probe recovers the complete pool and raw
inputs, not just a selected subpool. Both clipping branches must be interior.
The supplied b is the calibrated instantaneous drift, not a noisy difference
quotient without an error certificate. -/
@[clause "19.22" 73]
theorem result_19_22_73_L641 {C T Λ : Type*} [Fintype C] [Fintype Λ] {n : ℕ}
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ)
    (relu : ∀ r, d.transform.ψ r = max r 0)
    (rawInterior : ∀ i, 0 < rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i)
    (targetInterior : ∀ i, 0 < assembledInputs d u q s i /
      pool d.activity.σ (assembledInputs d u q s) - d.activity.g) :
    let b := fun i ↦ assembledDrift d u q s (.inr (.inl i))
    let z := fun i ↦ mindActivity s i + b i / d.activity.ν + d.activity.g
    0 < 1 - ∑ i, z i ∧
      pool d.activity.σ (assembledInputs d u q s) = d.activity.σ / (1 - ∑ i, z i) ∧
      ∀ i, rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
        (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i =
        d.activity.σ * z i / (1 - ∑ j, z j) := by
  dsimp only
  let z := fun i ↦ mindActivity s i +
    assembledDrift d u q s (.inr (.inl i)) / d.activity.ν + d.activity.g
  have hz (i : C) : z i = assembledInputs d u q s i /
      (d.activity.σ + ∑ j, assembledInputs d u q s j) := by
    dsimp only [z, assembledDrift, normalizedTarget, Sum.elim_inr, Sum.elim_inl]
    rw [max_eq_left (targetInterior i).le]
    unfold pool
    field_simp [d.activity.ν_pos.ne']
    ring
  have hp := pool_pos d.activity.σ (assembledInputs d u q s) d.activity.σ_pos
    (fun i ↦ d.transform.nonneg _)
  obtain ⟨hd,hP,hI⟩ := full_pool_reconstruction
    (assembledInputs d u q s) d.activity.σ_pos z hz hp
  refine ⟨hd,hP,fun i ↦ ?_⟩
  have he : assembledInputs d u q s i = rawInput
      (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i := by
    rw [assembledInputs, relu, max_eq_left (rawInterior i).le]
  exact he.symm.trans (hI i)

/-- A full-rank activity design identifies the signed relation row. When
probes are at different times, the verified transport hold below identifies
the row being probed; full-rank data alone do not freeze a learning row.
Every drive and residue is removed at its actual matched probe state. -/
@[clause "19.22" 74]
theorem result_19_22_74_L641 {C Q T Λ : Type*} [Fintype C] {n : ℕ}
    (s : Q → MindState C n T Λ) (i : C) (e r : Q → C → ℝ)
    (W V : C → ℝ)
    (transport : ∀ q j, mindRelation (s q) i j = W j)
    (rank : LinearIndependent ℝ (fun j q ↦ mindActivity (s q) j))
    (fits : ∀ q, e q i + r q i + ∑ j, V j * mindActivity (s q) j =
      rawInput (e q) (r q) (mindRelation (s q)) (mindActivity (s q)) i) : W = V := by
  apply full_rank_row_identification (fun j q ↦ mindActivity (s q) j) rank W V
  intro q
  have h := fits q
  unfold rawInput at h
  simp_rw [transport q] at h
  linarith

end
end MindFormal.A640Standards
