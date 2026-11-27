import MindFormal.Chapters.Ch05.RetellingApplication
import MindFormal.Chapters.Ch05.RetellingBounds
import MindFormal.Chapters.Ch05.RetellingCorners
import MindFormal.Chapters.Ch05.RetellingHistory
import MindFormal.Chapters.Ch05.RetellingMatching
import MindFormal.Chapters.Ch05.RetellingOwn
import MindFormal.Chapters.Ch05.RetellingRehearsal
import MindFormal.Chapters.Ch05.RetellingSource
import MindFormal.Chapters.Ch05.RetellingWriter
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Retelling
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal BigOperators

/-- Full collected native statement; every field is derived below. -/
structure SourceIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop where
  source_drift : ∀(G : PhysicalGlobalData N n T Λ) (i j l : Fin N) (t : ℝ),
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j)) -
          assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,l)) =
        sourceForcing G i j l t-ProjectedHistory.loss G i t*source G i j l t
  source_equal_presence : ∀(G : PhysicalGlobalData N n T Λ) (i j l : Fin N)
        (t : ℝ) (_hp : G.p t j = G.p t l),
    sourceForcing G i j l t = 0
  source_increment : ∀(G : PhysicalGlobalData N n T Λ) (i j l : Fin N)
        {a t : ℝ} (_ha : 0 ≤ a) (_hat : a ≤ t),
    source G i j l t-source G i j l a =
          (∫ s in a..t, sourceForcing G i j l s-ProjectedHistory.loss G i s*source G i j l s)+
            (sourceNoise G i j l t-sourceNoise G i j l a)
  source_history : ∀(G : PhysicalGlobalData N n T Λ) (i j l : Fin N)
        {t : ℝ} (_ht : 0 ≤ t),
    source G i j l t = doseRetention (ProjectedHistory.loss G i) t*source G i j l 0+
          (∫ s in (0 : ℝ)..t, doseKernel (ProjectedHistory.loss G i) t s*sourceForcing G i j l s)+
          (sourceNoise G i j l t-∫ s in (0 : ℝ)..t,
            doseKernel (ProjectedHistory.loss G i) t s*ProjectedHistory.loss G i s*sourceNoise G i j l s)
  source_equal_presence_history : ∀(E : StateExperiment Ω N n T Λ J) (ω : Ω)
        (i j l : Fin N) {t : ℝ} (_ht : 0 ≤ t)
        (_hp : ∀ s ∈ Icc 0 t, (E.supportHistory ω).p s j = (E.supportHistory ω).p s l),
    let G := E.supportHistory ω;
        source G i j l t = doseRetention (ProjectedHistory.loss G i) t*source G i j l 0+
          (sourceNoise G i j l t-∫ s in (0 : ℝ)..t,
            doseKernel (ProjectedHistory.loss G i) t s*ProjectedHistory.loss G i s*sourceNoise G i j l s)
  own_noise_ident : ∀(E : StateExperiment Ω N n T Λ J) (d b c i j l : Fin N),
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ,
          detailNoise (E.supportHistory ω) d b c t =
            E.ownPath t.toNNReal ω (.inl (d,c))-E.ownPath t.toNNReal ω (.inl (b,c)) ∧
          sourceNoise (E.supportHistory ω) i j l t =
            E.ownPath t.toNNReal ω (.inl (i,j))-E.ownPath t.toNNReal ω (.inl (i,l))
  clock_nonnegative : ∀ (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (s : ℝ),
    0 ≤ ProjectedHistory.loss (E.supportHistory ω) i s

theorem sourceIdentity (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : SourceIdentity Ω N n T Λ J where
  source_drift := source_drift
  source_equal_presence := source_equal_presence
  source_increment := source_increment
  source_history := source_history
  source_equal_presence_history := source_equal_presence_history
  own_noise_ident := own_noise_ident
  clock_nonnegative := ProjectedHistory.own_loss_nonneg

/-- Full collected native statement; every field is derived below. -/
structure FiniteBounds (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop where
  detail_comparison : ∀(G : PhysicalGlobalData N n T Λ) (d b c : Fin N)
        {γ w start e0 ε noise t : ℝ} (_hγ : 0 < γ) (_ht : 0 ≤ t)
        (_h0 : |detail G d b c 0-start| ≤ e0)
        (_hr : ∀ s ∈ Icc 0 t, |detailResidual G d b c γ w s| ≤ ε)
        (_hn : ∀ s ∈ Icc 0 t, |detailNoise G d b c s| ≤ noise),
    |detail G d b c t-(w+(start-w)*Real.exp (-γ*t))| ≤
          e0*Real.exp (-γ*t)+(ε/γ)*(1-Real.exp (-γ*t))+2*noise
  source_comparison : ∀(E : StateExperiment Ω N n T Λ J) (ω : Ω)
        (i j l : Fin N) {t noise : ℝ} (_ht : 0 ≤ t)
        (_hn : ∀ s ∈ Icc 0 t, |sourceNoise (E.supportHistory ω) i j l s| ≤ noise),
    let G := E.supportHistory ω;
        |source G i j l t-doseRetention (ProjectedHistory.loss G i) t*source G i j l 0| ≤
          (∫ s in (0 : ℝ)..t, doseKernel (ProjectedHistory.loss G i) t s*sourceMajorant G i j l s)+2*noise
  extra_rehearsal : ∀(E : StateExperiment Ω N n T Λ J) (ω : Ω) (d b c : Fin N)
        {a t pc xc ec wc m noise : ℝ} (_ha : 0 ≤ a) (_hat : a ≤ t)
        (_hcap : ∀ s ∈ Icc a t,
          (E.supportHistory ω).p s c ≤ pc ∧
          (E.supportHistory ω).x s d ≤ xc ∧ (E.supportHistory ω).x s b ≤ xc ∧
          |actualError (E.supportHistory ω) d s| ≤ ec ∧ |actualError (E.supportHistory ω) b s| ≤ ec ∧
          |(E.supportHistory ω).W s d c| ≤ wc ∧ |(E.supportHistory ω).W s b c| ≤ wc ∧
          (E.supportHistory ω).gain s ≤ m)
        (_hn : |detailNoise (E.supportHistory ω) d b c t-
          detailNoise (E.supportHistory ω) d b c a| ≤ noise),
    |detail (E.supportHistory ω) d b c t-detail (E.supportHistory ω) d b c a| ≤
          (t-a)*m*(2*(1-E.mind.β)*pc*ec+2*E.mind.β*xc*(pc+wc))+noise
  extra_rehearsal_sum : ∀{I : Type*} (S : Finset I)
        (E : StateExperiment Ω N n T Λ J) (ω : Ω) (d b c : Fin N)
        (a t pc xc ec wc m noise : I → ℝ)
        (_ha : ∀ k ∈ S, 0 ≤ a k) (_hat : ∀ k ∈ S, a k ≤ t k)
        (_hcap : ∀ k ∈ S, ∀ s ∈ Icc (a k) (t k),
          (E.supportHistory ω).p s c ≤ pc k ∧
          (E.supportHistory ω).x s d ≤ xc k ∧ (E.supportHistory ω).x s b ≤ xc k ∧
          |actualError (E.supportHistory ω) d s| ≤ ec k ∧ |actualError (E.supportHistory ω) b s| ≤ ec k ∧
          |(E.supportHistory ω).W s d c| ≤ wc k ∧ |(E.supportHistory ω).W s b c| ≤ wc k ∧
          (E.supportHistory ω).gain s ≤ m k)
        (_hn : ∀ k ∈ S, |detailNoise (E.supportHistory ω) d b c (t k)-
          detailNoise (E.supportHistory ω) d b c (a k)| ≤ noise k),
    |∑ k ∈ S, (detail (E.supportHistory ω) d b c (t k)-detail (E.supportHistory ω) d b c (a k))| ≤
          ∑ k ∈ S, ((t k-a k)*m k*(2*(1-E.mind.β)*pc k*ec k+2*E.mind.β*xc k*(pc k+wc k))+noise k)
  detail_corner : ∀(E : StateExperiment Ω N n T Λ J) (ω : Ω) (d b c : Fin N)
        {m pc xc xi de ds t : ℝ} (_ht : 0 ≤ t) (_hm : 0 < m) (_hp : 0 < pc)
        (_hc : 0 < xc) (_hi : 0 < xi)
        (_hh : ∀ s ∈ Icc 0 t,
          (E.supportHistory ω).gain s = m ∧ (E.supportHistory ω).p s c = pc ∧
          (E.supportHistory ω).x s c = xc ∧ (E.supportHistory ω).x s d = xi ∧
          (E.supportHistory ω).x s b = xi ∧
          ((E.supportHistory ω).data.drive ((E.supportHistory ω).input s d)
            ((E.supportHistory ω).pulse s d) (mindValue ((E.supportHistory ω).state s) d)-
          (E.supportHistory ω).data.drive ((E.supportHistory ω).input s b)
            ((E.supportHistory ω).pulse s b) (mindValue ((E.supportHistory ω).state s) b)) = de ∧
          (∑ j ∈ Finset.univ.erase c,
            ((E.supportHistory ω).W s d j-(E.supportHistory ω).W s b j)*(E.supportHistory ω).x s j) = ds)
        (_hn : ∀ s ∈ Icc 0 t, detailNoise (E.supportHistory ω) d b c s = 0),
    detail (E.supportHistory ω) d b c t =
          cornerLevel E.mind.β pc xc xi de ds+
            (detail (E.supportHistory ω) d b c 0-cornerLevel E.mind.β pc xc xi de ds)*
              Real.exp (-cornerRate E.mind.β m pc xc xi*t)
  source_corner : ∀(E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j l : Fin N)
        {m xi t : ℝ} (_ht : 0 ≤ t)
        (_hh : ∀ s ∈ Icc 0 t, (E.supportHistory ω).gain s = m ∧
          (E.supportHistory ω).x s i = xi ∧ (E.supportHistory ω).p s j = 0 ∧
          (E.supportHistory ω).p s l = 0)
        (_hn : ∀ s ∈ Icc 0 t, sourceNoise (E.supportHistory ω) i j l s = 0),
    source (E.supportHistory ω) i j l t =
          source (E.supportHistory ω) i j l 0*Real.exp (-E.mind.β*m*xi*t)
  finite_native_application : ∀(E : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
        (B : RetellingBox E H) (_hH : H ≤ E.horizon) (d b c i j l : Fin N)
        {γ w start e0 ε : ℝ} (_hγ : 0 < γ)
        (_hstart : ∀ s0 ∈ B.starts, |mindRelation s0.val d c-mindRelation s0.val b c-start| ≤ e0)
        (_hr : ∀ s0 ∈ B.starts, ∀ s, InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s →
          ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ B.inputs → (∀ k, q k ∈ ({0,1} : Set ℝ)) →
          |detailResidualAt E.mind.drift u q s d b c γ w| ≤ ε),
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
          1-B.errorProbability ≤ E.ground.μ.real good ∧
          ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
            |detail (E.supportHistory ω) d b c t-(w+(start-w)*Real.exp (-γ*t))| ≤
              e0*Real.exp (-γ*t)+(ε/γ)*(1-Real.exp (-γ*t))+
                2*(B.allowance (.inl (d,c))+B.allowance (.inl (b,c))) ∧
            |source (E.supportHistory ω) i j l t-
              doseRetention (ProjectedHistory.loss (E.supportHistory ω) i) t*source (E.supportHistory ω) i j l 0| ≤
              (∫ s in (0 : ℝ)..t, doseKernel (ProjectedHistory.loss (E.supportHistory ω) i) t s*
                sourceMajorant (E.supportHistory ω) i j l s)+
                  2*(B.allowance (.inl (i,j))+B.allowance (.inl (i,l)))

theorem finiteBounds (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : FiniteBounds Ω N n T Λ J where
  detail_comparison := detail_comparison
  source_comparison := source_comparison
  extra_rehearsal := extra_rehearsal
  extra_rehearsal_sum := extra_rehearsal_sum
  detail_corner := detail_corner
  source_corner := source_corner
  finite_native_application := finite_native_application

/-- Full collected native statement; every field is derived below. -/
structure MatchedHistories (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : Prop where
  detail_change_difference : ∀(G K : PhysicalGlobalData N n T Λ)
        (d b c d' b' c' : Fin N) {t : ℝ} (_ht : 0 ≤ t),
    (detail G d b c t-detail G d b c 0)-(detail K d' b' c' t-detail K d' b' c' 0) =
          (doseRetention (detailLoss G d c) t-1)*detail G d b c 0-
            (doseRetention (detailLoss K d' c') t-1)*detail K d' b' c' 0+
          (historyRemainder (detailLoss G d c) (detailForcing G d b c) (detailNoise G d b c) t-
            historyRemainder (detailLoss K d' c') (detailForcing K d' b' c') (detailNoise K d' b' c') t)
  source_change_difference : ∀(G K : PhysicalGlobalData N n T Λ)
        (i j l i' j' l' : Fin N) {t : ℝ} (_ht : 0 ≤ t),
    (source G i j l t-source G i j l 0)-(source K i' j' l' t-source K i' j' l' 0) =
          (doseRetention (ProjectedHistory.loss G i) t-1)*source G i j l 0-
            (doseRetention (ProjectedHistory.loss K i') t-1)*source K i' j' l' 0+
          (historyRemainder (ProjectedHistory.loss G i) (sourceForcing G i j l) (sourceNoise G i j l) t-
            historyRemainder (ProjectedHistory.loss K i') (sourceForcing K i' j' l') (sourceNoise K i' j' l') t)
  matched_detail_loss : ∀(G K : PhysicalGlobalData N n T Λ)
        (d b c d' b' c' : Fin N) {t : ℝ} (_ht : 0 ≤ t)
        (_h0 : detail G d b c 0 = detail K d' b' c' 0)
        (_h : matchedHistory (detailLoss G d c) (detailForcing G d b c) (detailNoise G d b c)
          (detailLoss K d' c') (detailForcing K d' b' c') (detailNoise K d' b' c') t),
    detail G d b c t-detail G d b c 0 = detail K d' b' c' t-detail K d' b' c' 0
  matched_source_loss : ∀(G K : PhysicalGlobalData N n T Λ)
        (i j l i' j' l' : Fin N) {t : ℝ} (_ht : 0 ≤ t)
        (_h0 : source G i j l 0 = source K i' j' l' 0)
        (_h : matchedHistory (ProjectedHistory.loss G i) (sourceForcing G i j l) (sourceNoise G i j l)
          (ProjectedHistory.loss K i') (sourceForcing K i' j' l') (sourceNoise K i' j' l') t),
    source G i j l t-source G i j l 0 = source K i' j' l' t-source K i' j' l' 0
  detail_loss_tolerance : ∀(G K : PhysicalGlobalData N n T Λ)
        (d b c d' b' c' : Fin N) {t : ℝ} (_ht : 0 ≤ t) (tolerance : ℝ),
    |(detail G d b c t-detail G d b c 0)-(detail K d' b' c' t-detail K d' b' c' 0)| ≤ tolerance ↔
        |(doseRetention (detailLoss G d c) t-1)*detail G d b c 0-
            (doseRetention (detailLoss K d' c') t-1)*detail K d' b' c' 0+
          (historyRemainder (detailLoss G d c) (detailForcing G d b c) (detailNoise G d b c) t-
            historyRemainder (detailLoss K d' c') (detailForcing K d' b' c') (detailNoise K d' b' c') t)| ≤ tolerance
  source_loss_tolerance : ∀(G K : PhysicalGlobalData N n T Λ)
        (i j l i' j' l' : Fin N) {t : ℝ} (_ht : 0 ≤ t) (tolerance : ℝ),
    |(source G i j l t-source G i j l 0)-(source K i' j' l' t-source K i' j' l' 0)| ≤ tolerance ↔
        |(doseRetention (ProjectedHistory.loss G i) t-1)*source G i j l 0-
            (doseRetention (ProjectedHistory.loss K i') t-1)*source K i' j' l' 0+
          (historyRemainder (ProjectedHistory.loss G i) (sourceForcing G i j l) (sourceNoise G i j l) t-
            historyRemainder (ProjectedHistory.loss K i') (sourceForcing K i' j' l') (sourceNoise K i' j' l') t)| ≤ tolerance

theorem matchedHistories (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] : MatchedHistories Ω N n T Λ J where
  detail_change_difference := detail_change_difference
  source_change_difference := source_change_difference
  matched_detail_loss := matched_detail_loss
  matched_source_loss := matched_source_loss
  detail_loss_tolerance := detail_loss_tolerance
  source_loss_tolerance := source_loss_tolerance

end
end MindFormal.Retelling
