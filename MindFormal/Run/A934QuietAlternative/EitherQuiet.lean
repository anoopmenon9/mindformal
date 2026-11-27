import MindFormal.Run.A924MovingReturnRepair.QuietPrice
set_option linter.style.header false

/-! R5's same-q requirement on the formation event and the future innovation
tube, discharged by either printed route: the activity cap keeping Y below ι,
or a level below which the focus guard is negative with the comparison plus
the full allowance below it ("on the event of no earlier focus both calendars
still agree"). -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A934QuietAlternative
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
  A924MovingReturnRepair
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0} {N n : ℕ}
  {T : Type*} [Fintype T]

/-- Either discharge leaves the read without a focus pulse on the paid
formation event, the future innovation tube and the input calendar. -/
theorem either_quiet_pulse (C : ConstantSetting S Ω N n T Unit) (F : FormationPlan N n T)
    (hd : C.deterministic.data = F.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {ε : ℝ} (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F (y ⟨S, S.coe_nonneg, le_rfl⟩) ε G H)
    (R : FrozenQuery F.activity G H)
    (hdrive : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |R.e t i| ≤ B.E)
    (hR : ∀ i, |mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i - R.y 0 i| + ε ≤ B.E₀)
    (hquiet : (∀ z : NativeReadState n T, z.val.1 < B.X →
        C.mind.reads.attention z < C.mind.reads.attentionBar) ∨
      ∃ level : ℝ, (∀ (z : PhysicalState N n T Unit) i, mindActivity z.val i < level →
          C.mind.reads.guards true z i < 0) ∧
        ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.y t i + B.allowance < level) :
    ∀ ω, ω ∈ seedEvent C y ε →
      (∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        |(postSeedPath C ω).driver t.toNNReal (.inr (.inl i))| ≤ B.bx) →
      (∀ t ∈ Icc (0 : ℝ) H, ∀ i j,
        |(postSeedPath C ω).driver t.toNNReal (.inl (i, j))| ≤ B.bW) →
      (∀ t ∈ Icc (0 : ℝ) H, (postSeedPath C ω).input t = R.e t) →
      ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (postSeedPath C ω).pulse t i = 0 := by
  intro ω hω hx hW hin
  rcases hquiet with hY | ⟨level, hguard, hmargin⟩
  · exact cap_quiet_pulse C F hd y G B hY hω hx
  · exact margin_quiet_pulse C F hd y G B R hguard hdrive hR hmargin hω hx hW hin

end
end MindFormal.A934QuietAlternative
