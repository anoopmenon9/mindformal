import MindTag
import MindFormal.Chapters.Ch18.SameObject
import MindFormal.Run.A641Awareness.Directions
import MindFormal.Equations.SupportRead

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  (I : EquationInstance N n T Λ J)

omit [Fintype T] in
/-- MC1.6. P: two actual input evaluations at a matched complete state
and native mode. C: the changed II drift is changed gain times the full
old bracket, plus the new-gain changed-drive term. Both original writers,
all predictors, value horizons and primary-return dependence remain. -/
@[clause "21.11" 11]
theorem result_21_11_11_L645 (u u' q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift I.drift u' q s (.inl (i,j))-
      assembledDrift I.drift u q s (.inl (i,j))=
      (currentGain I.drift u' s-currentGain I.drift u s)*
        structuralBracket I.drift u q s i j+
      currentGain I.drift u' s*(1-I.β)*I.presence (mindTrace s j)*
        (I.drive (u' i) (q i) (mindValue s i)-I.drive (u i) (q i) (mindValue s i)) := by
  simp only [relation_drift_eq,structuralBracket,EquationInstance.drift]
  ring

omit [Fintype T] in
/-- MC1.6's separate nonlinear III difference. The input changes the
actual primary delivery vector inside the full residual; response is
neither linearized nor replaced by a sign of desirability. -/
@[clause "21.11" 12]
theorem result_21_11_12_L645 (u u' q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T) :
    assembledDrift I.drift u' q s (.inr (.inr (.inl (i,b,a))))-
      assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a))))=
      I.η b*I.presence (mindTrace s i)*
        (I.response (fun k ↦ assembledResidual I.drift u s a k+
          (I.drift.reward u' k-I.drift.reward u k)) b-
          I.response (assembledResidual I.drift u s a) b) := by
  have hr : assembledResidual I.drift u' s a =
      fun k ↦ assembledResidual I.drift u s a k+
        (I.drift.reward u' k-I.drift.reward u k) := by
    funext k
    simp only [assembledResidual]
    ring
  change I.presence (mindTrace s i)*I.η b*I.response (assembledResidual I.drift u' s a) b-
    I.presence (mindTrace s i)*I.η b*I.response (assembledResidual I.drift u s a) b=_
  rw [hr]
  ring

variable [Fintype J] (hI : InstanceAdmission I)
include hI

/-- MC1.6: residual magnitudes increase coordinatewise at a fixed full
II bracket. C: gain rises weakly and amplifies either sign; zero and a
constant-gain response are retained. -/
@[clause "21.11" 13]
theorem result_21_11_13_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (z z' : T → Fin n → ℝ) (h : ∀ a b,|z a b| ≤ |z' a b|) (i j : Fin N) :
    I.gain (fun a b ↦ |z a b|) ≤ I.gain (fun a b ↦ |z' a b|) ∧
    (I.gain (fun a b ↦ |z' a b|)*structuralBracket I.drift u q s i j-
      I.gain (fun a b ↦ |z a b|)*structuralBracket I.drift u q s i j =
      (I.gain (fun a b ↦ |z' a b|)-I.gain (fun a b ↦ |z a b|))*
        structuralBracket I.drift u q s i j) ∧
    (0 ≤ structuralBracket I.drift u q s i j →
      I.gain (fun a b ↦ |z a b|)*structuralBracket I.drift u q s i j ≤
      I.gain (fun a b ↦ |z' a b|)*structuralBracket I.drift u q s i j) ∧
    (structuralBracket I.drift u q s i j ≤ 0 →
      I.gain (fun a b ↦ |z' a b|)*structuralBracket I.drift u q s i j ≤
      I.gain (fun a b ↦ |z a b|)*structuralBracket I.drift u q s i j) := by
  have hg := hI.gain_monotone (fun a b ↦ abs_nonneg _) (fun a b ↦ abs_nonneg _) h
  exact ⟨hg,by ring,fun hf ↦ mul_le_mul_of_nonneg_right hg hf,
    fun hf ↦ mul_le_mul_of_nonpos_right hg hf⟩

omit hI

omit [Fintype T] [Fintype J] in
/-- MC1.6's distinct positive element-rate direction, on the entire
signed III writer. Increasing a rate does not choose its response sign. -/
@[clause "21.11" 14]
theorem result_21_11_14_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (rates : Fin n → ℝ) (i : Fin N) (b : Fin n) (a : T) :
    assembledDrift {I.drift with η:=rates} u q s (.inr (.inr (.inl (i,b,a))))-
      assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a))))=
      (rates b-I.η b)*I.presence (mindTrace s i)*
        I.response (assembledResidual I.drift u s a) b :=
  value_rate_direction I u q s rates i b a

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The signed trace-presence partial in MC1 §3, holding every other
argument of the full bracket fixed, including its complete prediction. -/
@[clause "21.11" 15]
theorem result_21_11_15_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (i j : Fin N) (p : ℝ) :
    HasDerivAt (fun c ↦ writerFactor I.β c (mindActivity s i)
      (I.drive (u i) (q i) (mindValue s i)-∑ d,mindRelation s i d*mindActivity s d)
        (mindRelation s i j))
      ((1-I.β)*(I.drive (u i) (q i) (mindValue s i)-
        ∑ d,mindRelation s i d*mindActivity s d)+I.β*mindActivity s i) p := by
  have he : (fun c ↦ writerFactor I.β c (mindActivity s i)
      (I.drive (u i) (q i) (mindValue s i)-∑ d,mindRelation s i d*mindActivity s d)
        (mindRelation s i j)) = fun c ↦
      c*((1-I.β)*(I.drive (u i) (q i) (mindValue s i)-
        ∑ d,mindRelation s i d*mindActivity s d)+I.β*mindActivity s i)-
          I.β*mindActivity s i*mindRelation s i j := by
    funext c
    unfold writerFactor
    ring
  rw [he]
  convert ((hasDerivAt_id p).mul_const _).sub_const _ using 1 <;> (first | rfl | ring)

/-- MC1.8. P: a complete transformed numerator and pool change. H:
both full pools are positive. C: the exact share change, the final clipped
target change and its strict-increase branch qualification. -/
@[clause "21.11" 18]
theorem result_21_11_18_L645 {P z ΔP Δz g : ℝ} (hP : 0 < P) (hP' : 0 < P+ΔP) :
    (z+Δz)/(P+ΔP)-z/P=(P*Δz-z*ΔP)/(P*(P+ΔP)) ∧
    (max (z/P-g) 0 < max ((z+Δz)/(P+ΔP)-g) 0 ↔
      z/P < (z+Δz)/(P+ΔP) ∧ g < (z+Δz)/(P+ΔP)) := by
  constructor
  · field_simp
    ring
  · rw [lt_max_iff]
    constructor
    · intro h
      have h0 := le_max_right (z/P-g) 0
      have h1 := le_max_left (z/P-g) 0
      rcases h with h | h <;> constructor <;> linarith
    · rintro ⟨h1,h2⟩
      left
      apply max_lt
      · linarith
      · linarith

end
end MindFormal.A641Awareness
