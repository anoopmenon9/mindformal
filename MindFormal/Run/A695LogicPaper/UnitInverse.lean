import MindFormal.Run.A695LogicPaper.UnitAdmission

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Units
noncomputable section
open Set MeasureTheory GroupsWorld UnitTransport
open scoped NNReal

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Fintype J]

omit [Fintype V] [Fintype Λ] [Fintype J] in
theorem inverse_denominator {I : EquationInstance N n V Λ J}
    (hβ : 0 < I.β) (hβ1 : I.β < 1) (a : ℝ) (ha : 0 < a) :
    1-(rescale I a ha).β+a⁻¹*(rescale I a ha).β = (1-I.β+a*I.β)⁻¹ := by
  have hd : 1-I.β+a*I.β ≠ 0 := (add_pos (sub_pos.mpr hβ1) (mul_pos ha hβ)).ne'
  dsimp only [rescale]
  field_simp [ha.ne', hd]
  ring

omit [Fintype J] in
/-- The reciprocal coefficient map recovers the whole primitive instance,
including all its full loading rows. -/
theorem inverse_instance [Finite J] {I : EquationInstance N n V Λ J} (A : HSInstanceAdmission I)
    (a : ℝ) (ha : 0 < a) : rescale (rescale I a ha) a⁻¹ (inv_pos.mpr ha) = I := by
  let : Fintype J := Fintype.ofFinite J
  let I' := rescale (rescale I a ha) a⁻¹ (inv_pos.mpr ha)
  have hd : 1-I.β+a*I.β ≠ 0 := (denominator_pos (finiteAdmission A) ha).ne'
  have hd' : 1-I.β+I.β*a ≠ 0 := by simpa only [mul_comm] using hd
  have hi := inverse_denominator A.binding_positive A.binding_lt_one a ha
  have hactivity : I'.activity = I.activity := by
    rcases h : I.activity with ⟨ν, σ, g, hν, hσ, hg, hg1⟩
    simp only [I', rescale, h]
    congr 1
    exact inv_mul_cancel_left₀ ha.ne' σ
  have htransform : I'.transform = I.transform := by
    cases h : I.transform
    simp only [I', rescale, h]
    congr 1
    funext z
    simp [div_inv_eq_mul, ha.ne']
  have hbeta : I'.β = I.β := by
    change a⁻¹*(rescale I a ha).β/(1-(rescale I a ha).β+a⁻¹*(rescale I a ha).β) = I.β
    rw [hi]
    simp only [rescale]
    field_simp [hd, ha.ne']
  have heta : I'.η = I.η := by
    funext b
    change I.η b/a^2/(a⁻¹)^2 = I.η b
    field_simp [ha.ne']
  have hdrive : I'.drive = I.drive := by
    funext u q v
    simp [I', rescale, smul_smul, ha.ne']
  have hresidue : I'.residue = I.residue := by
    funext r
    simp [I', rescale, ha.ne']
  have hpresence : I'.presence = I.presence := by
    funext r
    simp [I', rescale, ha.ne']
  have hgain : I'.gain = I.gain := by
    funext z
    change (1-(rescale I a ha).β+a⁻¹*(rescale I a ha).β)*
      ((1-I.β+a*I.β)*I.gain z/a)/a⁻¹ = I.gain z
    rw [hi]
    field_simp [hd, hd', ha.ne']
  have hrarg (z : NativeReadState n V) : readArgument a (readArgument a⁻¹ z) = z := by
    apply Subtype.ext
    simp [readArgument, smul_smul, ha.ne']
  have hreads : I'.reads = I.reads := by
    have hat : I'.reads.attention = I.reads.attention := by
      apply ContinuousMap.ext
      intro z
      change I.reads.attention (readArgument a (readArgument a⁻¹ z)) = _
      rw [hrarg]
    have hout : I'.reads.output = I.reads.output := by
      apply ContinuousMap.ext
      intro z
      change I.reads.output (readArgument a (readArgument a⁻¹ z)) = _
      rw [hrarg]
    cases h : I.reads
    simp only [I', rescale, h, PhysicalNativeReads.mk.injEq] at hat hout ⊢
    exact ⟨hat, hout, trivial, trivial, trivial, trivial⟩
  have hamplitude : I'.amplitude = I.amplitude := by
    funext z c j
    have hinv : state a⁻¹ (state a z.1) = z.1 := state_inv ha.ne' z.1
    dsimp only [I', rescale]
    simp only [inv_inv]
    change factor a⁻¹ c*(factor a c*I.amplitude (state a⁻¹ (state a z.1), z.2) c j) = _
    rw [hinv]
    rcases c with ij | i | iba | il <;> simp [factor, ha.ne']
  change rescale (rescale I a ha) a⁻¹ (inv_pos.mpr ha) = I
  cases I
  dsimp only [rescale]
  simp only [EquationInstance.mk.injEq]
  exact ⟨hactivity, htransform, hbeta, heta, trivial, trivial, trivial, trivial,
    hdrive, hresidue, hpresence, HEq.rfl, trivial, hgain, hreads, trivial, hamplitude⟩

end
end MindFormal.A695LogicPaper.Units
