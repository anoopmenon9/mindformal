import MindFormal.Chapters.Ch15.MarketResponseCalculus.Pool
set_option linter.style.header false

/-! Full-state support comparisons. Only the displayed bank changes; the
complete recurrent input, traces and every other content remain in the pool. -/
namespace MindFormal.MarketResponseCalculus
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

omit [Fintype Λ] in
theorem bank_physical (s : MindState (Fin N) n T Λ) (i : Fin N)
    (v : Fin n → T → ℝ) (hs : PhysicalMindState s) :
    PhysicalMindState (withBank s i v) := hs

omit [Fintype Λ] in
theorem drive_support_strict (I : EquationInstance N n T Λ J)
    (s : MindState (Fin N) n T Λ) (e : Fin N → ℝ) (i : Fin N) (de : ℝ)
    (hde : 0 < de)
    (ha : 0 < rawInput e (fun j ↦ I.residue (mindTrace s j))
      (mindRelation s) (mindActivity s) i + de) :
    supportFromDrive I s e i <
      supportFromDrive I s (Function.update e i (e i + de)) i := by
  simp only [supportFromDrive, rawInput, Function.update_self]
  apply transform_strict I.transform
  · linarith
  · dsimp [rawInput] at ha
    linarith

theorem magnitude_support (I : EquationInstance N n T Λ J)
    (hD : ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v w,
      (∀ b a, |v b a| ≤ |w b a|) → I.drive u q v ≤ I.drive u q w)
    (s : MindState (Fin N) n T Λ) (u q : Fin N → ℝ) (i : Fin N)
    (hu : 0 ≤ u i) (hq : q i ∈ ({0,1} : Set ℝ)) (w : Fin n → T → ℝ)
    (hw : ∀ b a, |mindValue s i b a| ≤ |w b a|) :
    I.drive (u i) (q i) (mindValue s i) ≤ I.drive (u i) (q i) w ∧
      PoolComparison I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) (assembledInputs I.drift u q (withBank s i w)) i ∧
      (I.drive (u i) (q i) (mindValue s i) < I.drive (u i) (q i) w →
        0 < rawInput (driveVector I u q (withBank s i w))
          (fun j ↦ I.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i →
        assembledInputs I.drift u q s i <
          assembledInputs I.drift u q (withBank s i w) i) := by
  have hc := magnitude_drive I hD s u q i hu hq w hw
  let de := I.drive (u i) (q i) w - driveVector I u q s i
  have hde : 0 ≤ de := sub_nonneg.mpr hc.1
  have he : Function.update (driveVector I u q s) i (driveVector I u q s i + de) =
      driveVector I u q (withBank s i w) := by
    rw [hc.2]
    congr 1
    dsimp [de]
    ring
  have hp := direct_drive_support I s (driveVector I u q s) i de hde
  rw [he] at hp
  refine ⟨hc.1, ?_, ?_⟩
  · rw [actual_support, actual_support, bank_support]
    exact hp
  · intro hd ha
    have hd' : 0 < de := sub_pos.mpr hd
    rw [actual_support, actual_support, bank_support]
    rw [← he] at ha ⊢
    apply drive_support_strict I s (driveVector I u q s) i de hd'
    simp only [rawInput, Function.update_self] at ha ⊢
    linarith

end
end MindFormal.MarketResponseCalculus
