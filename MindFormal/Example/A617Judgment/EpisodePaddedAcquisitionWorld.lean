import MindFormal.Example.A617Judgment.EpisodePaddedAcquisitionPath
import MindFormal.Example.A617Judgment.EpisodeEmbeddedEvent
import MindFormal.Example.A617Judgment.EpisodeEmbeddedWorld
import MindFormal.Example.A617Judgment.EpisodePaddedScaling
set_option linter.style.header false

/-! N3 depends only on the actual training prefix. Any installed causal
continuation with that prefix inherits the same single acquisition event. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    (P : Parameters) (B : EquationGround Ω (Coord (N + 1))) (hB : CompletedEquationGround B)
    (H : ℝ≥0)

theorem padded_acquisition_event_world
    (Q : Generator (Fin N)) (hir : Q.Irreducible) (d : Fin N → ℝ)
    (hd : d ᵥ* Q.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (C : Embedded.ClockRealization B q (Q.markLaw q hq hcap))
    (T : ℝ≥0) (hT : 0 < T) (hTH : T ≤ H) (K : ℕ) (hTK : (T : ℝ) < K)
    (D : PaddedAcquisitionCertificate P Q d T) (W : ConstructedWorld (mind P) B)
    (initial : Fin N)
    (hinput : ∀ ω,
      (experimentWorld P B hB H W).own.data.toPhysicalNoiseData.Good ω →
      Clock.Simple (C.sample ω) → ∀ t ∈ Icc (0 : ℝ) T,
      ((experimentWorld P B hB H W).supportHistory ω).input t =
        Pi.single (Clock.world (C.sample ω) K initial t).castSucc D.U) :
    let E := experimentWorld P B hB H W
    ∃ S : Set Ω, MeasurableSet S ∧
      1-paddedAcquisitionPrice P Q d D.U T D.bx D.bw q D.z ≤ B.μ.real S ∧
      ∀ ω ∈ S, E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (C.sample ω) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j,
          |mindRelation ((E.supportHistory ω).state t) i j| < D.Kw) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j,
          |mindRelation ((E.supportHistory ω).state t) i j -
            paddedLearning Q d P.activity.ν P.rate (amplitude P D.U) D.U P.β P.m t i j| ≤
            paddedAcquisitionError P Q d D.U T D.Kw D.X D.bx D.bw D.z) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
          |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ D.bx) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ i j,
          |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ D.bw) := by
  intro E
  obtain ⟨S,hS,hp,hpath⟩ := embedded_occupation_noise_event P B hB H W Q hir d hd hds
    D.amplitude_pos.le T hT hTH K hTK initial q hq hcap C.sample C.marginal D.z
    D.z_pos D.bx_pos D.bw_pos
  refine ⟨S,hS,hp,?_⟩
  intro ω hω
  obtain ⟨hg,hs,ho,hx,hw⟩ := hpath ω hω
  let world := Clock.world (C.sample ω) K initial
  have hm (i : Fin N) : MeasurableSet {t | world t=i} :=
    (Clock.world_measurable (C.sample ω) K initial) (measurableSet_singleton i)
  have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (E.supportHistory ω).input t = Pi.single (world t).castSucc D.U := hinput ω hg hs t ht
  have hoc (j : Forcing (Fin N)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      |∫ s in 0..t, centeredForcing Q d P.activity.ν P.rate (amplitude P D.U)
        world j s| ≤ occupationSize P Q d D.U D.z j := ho j t ht
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin N) :
      |∫ s in 0..t, centeredForcing Q d P.activity.ν P.rate (amplitude P D.U)
        world (.inl i) s| ≤ occupationX P Q d D.U D.z :=
    (hoc (.inl i) t ht).trans ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,occupationX] using
        (norm_le_pi_norm (fun k ↦ occupationSize P Q d D.U D.z (.inl k)) i)))
  have h2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j k : Fin N) :
      |∫ s in 0..t, centeredForcing Q d P.activity.ν P.rate (amplitude P D.U)
        world (.inr (.inl (j, k))) s| ≤ occupationRX P Q d D.U D.z :=
    (hoc (.inr (.inl (j, k))) t ht).trans ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,occupationRX] using
        (norm_le_pi_norm (fun p : Fin N × Fin N ↦
          occupationSize P Q d D.U D.z (.inr (.inl p))) (j, k))))
  have h3 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j i : Fin N) :
      |∫ s in 0..t, centeredForcing Q d P.activity.ν P.rate (amplitude P D.U)
        world (.inr (.inr (j, i))) s| ≤ occupationRS P Q d D.U D.z :=
    (hoc (.inr (.inr (j, i))) t ht).trans ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,occupationRS] using
        (norm_le_pi_norm (fun p : Fin N × Fin N ↦
          occupationSize P Q d D.U D.z (.inr (.inr p))) (j, i))))
  have ha := padded_acquisition_path P B hB H W ω Q hir d hd hds hdpos q hq hcap
    T.coe_nonneg D world hm hin hx hw h1 h2 h3
  exact ⟨hg,hs,ha.1,ha.2,hx,hw⟩


end
end MindFormal.A617Judgment.EpisodeFamily
