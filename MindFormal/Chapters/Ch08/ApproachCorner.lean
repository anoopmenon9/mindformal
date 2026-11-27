import MindFormal.Chapters.Ch08.ApproachAndLiking
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! VI5.3's fixed-bank and fixed-COMPLETE-target read corner. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
namespace ApproachCorner
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

theorem curve (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    (a : T) (ell : Fin n → ℝ) (gamma target bank : ℝ)
    (h_bank : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      ApproachAndLiking.liking (C.refState z t) i a ell = bank)
    (h_target : ∀ t ∈ Ioc 0 (C.horizon : ℝ), (C.reference z).target i t = target) :
    ∀ t ∈ Icc 0 (C.horizon : ℝ), C.refAct z i t +
      gamma*ApproachAndLiking.liking (C.refState z t) i a ell =
      target+(C.refAct z i 0-target)*Real.exp (-C.data.toPhysicalNoiseData.data.activity.ν*t)+
        gamma*bank := by
  intro t ht
  have hl := learningRun_refAct_lower C z i (t0 := 0) (t := t) (c := target)
    (z0 := C.refAct z i 0) le_rfl ht.1 ht.2 le_rfl
    (fun s hs ↦ (h_target s ⟨hs.1,hs.2.trans ht.2⟩).ge)
  have hu := learningRun_refAct_upper C z i (t0 := 0) (t := t) (c := target)
    (z0 := C.refAct z i 0) le_rfl ht.1 ht.2 le_rfl
    (fun s hs ↦ (h_target s ⟨hs.1,hs.2.trans ht.2⟩).le)
  have hx := le_antisymm hu hl
  rw [hx,h_bank t ht]
  simp only [referenceActivity,sub_zero]

theorem crossing {nu target x0 omega gamma bank : ℝ} (hnu : 0 < nu)
    (below : x0 < omega-gamma*bank) :
    let threshold := omega-gamma*bank
    let score := fun t ↦ target+(x0-target)*Real.exp (-nu*t)+gamma*bank
    (threshold < target →
      let tc := (1/nu)*Real.log ((target-x0)/(target-threshold))
      0 < tc ∧ score tc = omega ∧ ∀ t, 0 ≤ t → t < tc → score t < omega) ∧
    (target ≤ threshold → ∀ t, 0 ≤ t → score t < omega) := by
  intro threshold score
  have h := held_read_crossing (T := target) hnu below
  constructor
  · intro ht tc
    obtain ⟨ha,_,heq,hpos,hbefore⟩ := h.1 ht
    have htc : tc = -(1/nu)*Real.log ((target-threshold)/(target-x0)) := by
      dsimp only [tc]
      rw [show (target-x0)/(target-threshold) =
        (((target-threshold)/(target-x0))⁻¹) by rw [inv_div], Real.log_inv]
      ring
    rw [htc]
    refine ⟨hpos,?_,fun t h0 hb ↦ ?_⟩
    · dsimp only [score,threshold]
      dsimp only at heq
      linarith
    · have hh := hbefore t h0 hb
      dsimp only [score,threshold] at *
      linarith
  · intro ht t h0
    have hh := h.2 ht t h0
    dsimp only [score,threshold] at *
    linarith

end ApproachCorner
end
end MindFormal
