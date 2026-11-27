import MindFormal.Chapters.Ch17.NumericalNative
import MindFormal.Chapters.Ch17.PayNative
import MindFormal.Chapters.Ch17.ReceiptPassing
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

namespace NumericalCode
/-- On the source's complete raw enclosure event, the native conclusion has
at least that event's probability. No native act or conditional success chance
is a premise; the pathwise theorem derives it from every raw margin. -/
theorem calibrated_response_event {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (k : ℕ)
    (number : Fin N → ℝ) (nearest : Fin N) (ell : T → Fin n → ℝ)
    (χ a₀ b₀ old goal common dx dv bx : ℝ) (a b dT : ℝ → ℝ)
    (cap : Set Ω) {ε : ℝ} (mass : 1-ε ≤ E.ground.μ.real cap)
    (conditions : ∀ ω ∈ cap,
    let G := E.supportHistory ω
    let R := readTime E ω H k
    let q₀ := Real.exp (-G.data.activity.ν*R)*b₀
    let q₁ := G.data.activity.ν * ∫ t in (0 : ℝ)..R,
      Real.exp (-G.data.activity.ν*(R-t))*b t
    let err := χ*(Real.exp (-G.data.activity.ν*R)*dx +
      G.data.activity.ν*(∫ t in (0 : ℝ)..R,
        Real.exp (-G.data.activity.ν*(R-t))*dT t)+4*bx)+dv
    let intercept := χ*(expConv G.data.activity.ν a₀ a R -
      q₀*q₁/(q₀+q₁)*(old-goal)^2)+common
(R ∈ Icc 0 (H : ℝ)) ∧
      (E.mind.reads.outputs nearest = true) ∧
      (0 < χ) ∧
      (0 < b₀) ∧
      (∀ t ∈ Icc 0 R, 0 ≤ b t) ∧
      (0 ≤ dx) ∧
      (0 ≤ dv) ∧
      (0 ≤ bx) ∧
      (∀ t ∈ Icc 0 R, 0 ≤ dT t) ∧
      (IntervalIntegrable a volume 0 R) ∧
      (IntervalIntegrable b volume 0 R) ∧
      (IntervalIntegrable dT volume 0 R) ∧
      (∀ (x : PhysicalState N n T Λ) j, G.reads.scores false x j =
        χ*mindActivity x.val j+∑ r, ∑ d, ell r d*mindValue x.val j d r) ∧
      (∀ j, E.mind.reads.outputs j = true →
        |G.x 0 j-(a₀-b₀*(number j-old)^2)| ≤ dx) ∧
      (∀ t ∈ Icc 0 R, ∀ j, E.mind.reads.outputs j = true →
        |G.target j t-(a t-b t*(number j-goal)^2)| ≤ dT t) ∧
      (∀ t ∈ Icc 0 R, ∀ j, E.mind.reads.outputs j = true →
        |G.driver t.toNNReal (.inr (.inl j))| ≤ bx) ∧
      (∀ j, E.mind.reads.outputs j = true →
        |(∑ r, ∑ d, ell r d*G.v R j d r)-common| ≤ dv) ∧
      (E.mind.reads.actionBar+err <
        intercept-χ*(q₀+q₁)*(number nearest-center q₀ q₁ old goal)^2)) :
    1-ε ≤ E.ground.μ.real {ω |
    let G := E.supportHistory ω
    let R := readTime E ω H k
    let q₀ := Real.exp (-G.data.activity.ν*R)*b₀
    let q₁ := G.data.activity.ν * ∫ t in (0 : ℝ)..R,
      Real.exp (-G.data.activity.ν*(R-t))*b t
    let err := χ*(Real.exp (-G.data.activity.ν*R)*dx +
      G.data.activity.ν*(∫ t in (0 : ℝ)..R,
        Real.exp (-G.data.activity.ν*(R-t))*dT t)+4*bx)+dv
    let _intercept := χ*(expConv G.data.activity.ν a₀ a R -
      q₀*q₁/(q₀+q₁)*(old-goal)^2)+common
0 ≤ weight q₀ q₁ ∧ weight q₀ q₁ < 1 ∧
    center q₀ q₁ old goal-old = weight q₀ q₁*(goal-old) ∧
    ∃ chosen : Fin N, E.mind.reads.outputs chosen = true ∧
      E.supportRecord H false k ω = (R,Sum.inl chosen) ∧
      |number chosen-center q₀ q₁ old goal| ≤
        Real.sqrt ((number nearest-center q₀ q₁ old goal)^2+2*err/(χ*(q₀+q₁))) ∧
      ((∀ j, E.mind.reads.outputs j = true → j ≠ nearest → 2*err < χ*(q₀+q₁)*
        ((number j-center q₀ q₁ old goal)^2-(number nearest-center q₀ q₁ old goal)^2)) →
        chosen = nearest)} := by
  have := E.ground.probability
  apply mass.trans (measureReal_mono (fun ω hω ↦ ?_))
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ := conditions ω hω
  exact calibrated_response E ω H k number nearest ell χ a₀ b₀ old goal common dx dv bx a b dT h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
end NumericalCode

namespace PayCredit
/-- On the source's complete raw enclosure event, the native conclusion has
at least that event's probability. No native act or conditional success chance
is a premise; the pathwise theorem derives it from every raw margin. -/
theorem native_direction_event {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (k : ℕ) (R : Ω → ℝ) (χ : ℝ)
    (ell : T → Fin n → ℝ) (i : Fin N)
    (lower : Fin N → ℝ → ℝ) (absolute : ℝ → ℝ)
    (d bv : Fin N → ℝ) (activityFloor absoluteNoise : ℝ)
    (cap : Set Ω) {ε : ℝ} (mass : 1-ε ≤ E.ground.μ.real cap)
    (conditions : ∀ ω ∈ cap,
    let G := E.supportHistory ω
((R ω) ∈ Icc 0 (H : ℝ)) ∧
      (NumericalCode.readTime E ω H k ≤ (R ω)) ∧
      (∀ t, NumericalCode.readTime E ω H k ≤ t → t < (R ω) →
        ∀ j, G.reads.guards false (G.realPath t) j < 0) ∧
      (∀ (x : PhysicalState N n T Λ) j,
        G.reads.scores false x j = χ*mindActivity x.val j+
          ∑ a, ∑ b, ell a b*mindValue x.val j b a) ∧
      (E.mind.reads.outputs i = true) ∧
      (∀ j, IntervalIntegrable (lower j) volume 0 (R ω)) ∧
      (IntervalIntegrable absolute volume 0 (R ω)) ∧
      (∀ t ∈ Icc 0 (R ω), ∀ j, E.mind.reads.outputs j = true → j ≠ i →
        lower j t ≤ Replay.eligibility G i j t*Replay.surprise G ell t) ∧
      (∀ j, E.mind.reads.outputs j = true → j ≠ i →
        -d j ≤ χ*(G.x (R ω) i-G.x (R ω) j)+Replay.values G ell i j 0) ∧
      (∀ j, E.mind.reads.outputs j = true → j ≠ i →
        |Transactions.ownershipNoise G ell i j (R ω)| ≤ bv j) ∧
      (∀ j, E.mind.reads.outputs j = true → j ≠ i →
        d j+bv j < ∫ t in (0 : ℝ)..(R ω), lower j t) ∧
      (activityFloor ≤ χ*G.x (R ω) i) ∧
      (∀ t ∈ Icc 0 (R ω),
        absolute t ≤ G.p t i*Replay.surprise G ell t) ∧
      (|∑ a, ∑ b, ell a b*
        G.driver (R ω).toNNReal (.inr (.inr (.inl (i,b,a))))| ≤ absoluteNoise) ∧
      (E.mind.reads.actionBar < activityFloor+
        (∑ a, ∑ b, ell a b*G.v 0 i b a)+
          (∫ t in (0 : ℝ)..(R ω), absolute t)-absoluteNoise)) :
    1-ε ≤ E.ground.μ.real {ω |
    let G := E.supportHistory ω
E.supportRecord H false k ω = ((R ω),Sum.inl i) ∧
    ∀ j, E.mind.reads.outputs j = true → j ≠ i →
      (∫ t in (0 : ℝ)..(R ω), lower j t)-d j-bv j ≤ Replay.score G χ ell i j (R ω)} := by
  have := E.ground.probability
  apply mass.trans (measureReal_mono (fun ω hω ↦ ?_))
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := conditions ω hω
  exact native_direction E ω H k (R ω) χ ell i lower absolute d bv activityFloor absoluteNoise h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
end PayCredit

namespace ReceiptCue
/-- On the source's complete raw enclosure event, the native conclusion has
at least that event's probability. No native act or conditional success chance
is a premise; the pathwise theorem derives it from every raw margin. -/
theorem native_passing_event {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (k : ℕ) (R : Ω → ℝ) (χ : ℝ)
    (ell : T → Fin n → ℝ) (i o : Fin N) (a : T)
    (u v c f s d bv : Fin N → ℝ) (absolute : ℝ → ℝ)
    (activityFloor absoluteNoise : ℝ)
    (cap : Set Ω) {ε : ℝ} (mass : 1-ε ≤ E.ground.μ.real cap)
    (conditions : ∀ ω ∈ cap,
    let G := E.supportHistory ω
((R ω) ∈ Icc 0 (H : ℝ)) ∧
      (NumericalCode.readTime E ω H k ≤ (R ω)) ∧
      (∀ t, NumericalCode.readTime E ω H k ≤ t → t < (R ω) →
        ∀ j, G.reads.guards false (G.realPath t) j < 0) ∧
      (∀ (x : PhysicalState N n T Λ) j,
        G.reads.scores false x j = χ*mindActivity x.val j+
          ∑ r, ∑ b, ell r b*mindValue x.val j b r) ∧
      (E.mind.reads.outputs i = true) ∧
      (o ∉ E.mind.primary) ∧
      (∀ z, G.data.response z = z) ∧
      (∀ j, E.mind.reads.outputs j = true → j ≠ i → 0 ≤ u j ∧ u j ≤ v j ∧ v j ≤ (R ω)) ∧
      (∀ j, E.mind.reads.outputs j = true → j ≠ i → 0 ≤ c j ∧ 0 ≤ f j ∧ 0 ≤ s j) ∧
      (∀ j, E.mind.reads.outputs j = true → j ≠ i → IntervalIntegrable (Replay.cueDensity G ell i j o) volume 0 (R ω)) ∧
      (∀ j, E.mind.reads.outputs j = true → j ≠ i → IntervalIntegrable (Replay.restDensity G ell i j o) volume 0 (R ω)) ∧
      (∀ j, E.mind.reads.outputs j = true → j ≠ i → IntervalIntegrable (selectedCredit G ell i j o a) volume 0 (R ω)) ∧
      (∀ j, E.mind.reads.outputs j = true → j ≠ i → ∀ t ∈ Icc (u j) (v j), c j ≤ Replay.eligibility G i j t ∧
        f j ≤ Replay.cueRate G o a t ∧ s j ≤ Replay.cueValue G ell o a t) ∧
      (∀ j, E.mind.reads.outputs j = true → j ≠ i →
        -d j ≤ χ*(G.x (R ω) i-G.x (R ω) j)+Replay.values G ell i j 0+
          ((∫ t in (0 : ℝ)..(R ω), Replay.cueDensity G ell i j o t)-
            (∫ t in u j..v j, selectedCredit G ell i j o a t))+
          (∫ t in (0 : ℝ)..(R ω), Replay.restDensity G ell i j o t)) ∧
      (∀ j, E.mind.reads.outputs j = true → j ≠ i →
        |Transactions.ownershipNoise G ell i j (R ω)| ≤ bv j) ∧
      (∀ j, E.mind.reads.outputs j = true → j ≠ i →
        d j+bv j < (v j-u j)*c j*f j*s j) ∧
      (IntervalIntegrable absolute volume 0 (R ω)) ∧
      (activityFloor ≤ χ*G.x (R ω) i) ∧
      (∀ t ∈ Icc 0 (R ω), absolute t ≤ G.p t i*Replay.surprise G ell t) ∧
      (|∑ r, ∑ b, ell r b*
        G.driver (R ω).toNNReal (.inr (.inr (.inl (i,b,r))))| ≤ absoluteNoise) ∧
      (E.mind.reads.actionBar < activityFloor+
        (∑ r, ∑ b, ell r b*G.v 0 i b r)+
          (∫ t in (0 : ℝ)..(R ω), absolute t)-absoluteNoise)) :
    1-ε ≤ E.ground.μ.real {ω |
    let G := E.supportHistory ω
E.supportRecord H false k ω = ((R ω),Sum.inl i) ∧
    (∀ j, E.mind.reads.outputs j = true → j ≠ i →
      (v j-u j)*c j*f j*s j-d j-bv j ≤ Replay.score G χ ell i j (R ω)) ∧
    ∀ input amount, E.mind.drift.reward (Function.update input o amount) = E.mind.drift.reward input} := by
  have := E.ground.probability
  apply mass.trans (measureReal_mono (fun ω hω ↦ ?_))
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20⟩ := conditions ω hω
  exact native_passing E ω H k (R ω) χ ell i o a u v c f s d bv absolute activityFloor absoluteNoise h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
end ReceiptCue

end
end MindFormal
