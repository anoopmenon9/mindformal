import MindFormal.Chapters.Ch17.PayCredit
import MindFormal.Chapters.Ch17.NumericalNative
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.PayCredit
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Complete signed excitation gives an original native action. The selected
index may be either side of a payment contrast; every actual output is tested.
All bounds are on coordinates, forcing and original innovations, not a supplied
winner, score expansion, certificate or record. -/
theorem native_direction {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0) (k : ℕ) (R χ : ℝ)
    (ell : T → Fin n → ℝ) (i : Fin N)
    (lower : Fin N → ℝ → ℝ) (absolute : ℝ → ℝ)
    (d bv : Fin N → ℝ) (activityFloor absoluteNoise : ℝ) :
    let G := E.supportHistory ω
    ∀ (_domain : R ∈ Icc 0 (H : ℝ))
      (_released : NumericalCode.readTime E ω H k ≤ R)
      (_early : ∀ t, NumericalCode.readTime E ω H k ≤ t → t < R →
        ∀ j, G.reads.guards false (G.realPath t) j < 0)
      (_affine : ∀ (x : PhysicalState N n T Λ) j,
        G.reads.scores false x j = χ*mindActivity x.val j+
          ∑ a, ∑ b, ell a b*mindValue x.val j b a)
      (_output : E.mind.reads.outputs i = true)
      (_hi : ∀ j, IntervalIntegrable (lower j) volume 0 R)
      (_ha : IntervalIntegrable absolute volume 0 R)
      (_excitation : ∀ t ∈ Icc 0 R, ∀ j, E.mind.reads.outputs j = true → j ≠ i →
        lower j t ≤ Replay.eligibility G i j t*Replay.surprise G ell t)
      (_background : ∀ j, E.mind.reads.outputs j = true → j ≠ i →
        -d j ≤ χ*(G.x R i-G.x R j)+Replay.values G ell i j 0)
      (_noise : ∀ j, E.mind.reads.outputs j = true → j ≠ i →
        |Transactions.ownershipNoise G ell i j R| ≤ bv j)
      (_margin : ∀ j, E.mind.reads.outputs j = true → j ≠ i →
        d j+bv j < ∫ t in (0 : ℝ)..R, lower j t)
      (_floor : activityFloor ≤ χ*G.x R i)
      (_absoluteExcitation : ∀ t ∈ Icc 0 R,
        absolute t ≤ G.p t i*Replay.surprise G ell t)
      (_absoluteInnovation : |∑ a, ∑ b, ell a b*
        G.driver R.toNNReal (.inr (.inr (.inl (i,b,a))))| ≤ absoluteNoise)
      (_qualification : E.mind.reads.actionBar < activityFloor+
        (∑ a, ∑ b, ell a b*G.v 0 i b a)+
          (∫ t in (0 : ℝ)..R, absolute t)-absoluteNoise),
    E.supportRecord H false k ω = (R,Sum.inl i) ∧
    ∀ j, E.mind.reads.outputs j = true → j ≠ i →
      (∫ t in (0 : ℝ)..R, lower j t)-d j-bv j ≤ Replay.score G χ ell i j R := by
  dsimp only
  intro domain released early affine output hi ha excitation background noise margin floor absoluteExcitation absoluteInnovation qualification
  let G := E.supportHistory ω
  have contrasts (j : Fin N) (hj : E.mind.reads.outputs j = true) (hne : j ≠ i) :
      (∫ t in (0 : ℝ)..R, lower j t)-d j-bv j ≤ Replay.score G χ ell i j R := by
    have he := Replay.value_accounting G ell i j domain.1
    have hl := intervalIntegral.integral_mono_on domain.1 (hi j)
      (Replay.credit_integrable G ell i j domain.1) (fun t ht ↦ excitation t ht j hj hne)
    have hn := (abs_le.mp (noise j hj hne)).1
    have hb := background j hj hne
    dsimp only [Replay.score]
    linarith
  have qualifies : E.mind.reads.actionBar < χ*G.x R i+∑ a, ∑ b, ell a b*G.v R i b a := by
    have he := actual_read_accounting G R domain.1 i ell
    have hl := intervalIntegral.integral_mono_on domain.1 ha
      (Replay.credit_at_integrable G ell i domain.1) absoluteExcitation
    have hn := (abs_le.mp absoluteInnovation).1
    change (∑ a, ∑ b, ell a b*G.v R i b a)-(∑ a, ∑ b, ell a b*G.v 0 i b a) =
      (∫ t in (0 : ℝ)..R, G.p t i*Replay.surprise G ell t)+
        ∑ a, ∑ b, ell a b*G.driver R.toNNReal (.inr (.inr (.inl (i,b,a)))) at he
    linarith
  refine ⟨event_from_components E ω H k ell i R χ affine output ⟨released,domain.2⟩ early qualifies ?_,contrasts⟩
  intro j hj hne
  have hm := margin j hj hne
  have hc := contrasts j hj hne
  linarith

/-- MM1.4 retains every pool contribution when both compared branches are
positive. If a branch clips, the original positive parts must instead be read. -/
theorem full_pool_change {P dP Ja Jd dJa dJd : ℝ}
    (hP : P ≠ 0) (hP' : P+dP ≠ 0) :
    ((Ja+dJa)/(P+dP)-(Jd+dJd)/(P+dP))-(Ja/P-Jd/P) =
      (P*(dJa-dJd)-(Ja-Jd)*dP)/(P*(P+dP)) := by
  field_simp
  ring

end
end MindFormal.PayCredit
