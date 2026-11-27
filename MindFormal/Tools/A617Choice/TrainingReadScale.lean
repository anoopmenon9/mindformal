import MindFormal.Tools.A617Choice.TrainingGeneralTuning

set_option linter.style.header false

namespace MindFormal.A617Choice.Training
noncomputable section
open Set Filter A617Judgment.SupportLearning
open scoped Topology

/-- Fixed numerical quantities for the joint slow-training and native-read
limit. The varying e is the separately computed training error. -/
structure ReadScale (d : ℕ) where
  ε : ℝ
  L : ℝ
  σ : ℝ
  η : ℝ
  γ : ℝ
  X : ℝ
  K : ℝ
  V : ℝ
  blank : ℝ
  query : ℝ
  Uq : ℝ

namespace ReadScale
variable {d : ℕ} (S : ReadScale d)

def rate : ℝ := (d + 3 : ℝ) * S.K / S.σ

def blankDrive (t : ℝ) : ℝ := 2 * t ^ 2 * (S.ε + S.L) + t

def queryDrive (t : ℝ) : ℝ := S.Uq * (S.ε + S.L) + S.blankDrive t

def relationBound (t E : ℝ) : ℝ :=
  t ^ 4 * (1 + t) * (S.X * (t * E + (1 - t) * S.X) +
    (t * (d + 3 : ℝ) * S.X ^ 2 + (1 - t) * S.X) * S.K)

def valueBound (t : ℝ) : ℝ :=
  max (t ^ 4 * S.η * S.X * (2 * t + 3 * (d + 3 : ℝ) * S.X * S.V))
    (2 * (t ^ 4 * S.η) * S.X * (2 * t + 3 * (d + 3 : ℝ) * S.X * S.V))

def ΔWB (e t : ℝ) : ℝ := e + S.blank * S.relationBound t (S.blankDrive t) + t

def ΔvB (e t : ℝ) : ℝ := e + S.blank * S.valueBound t + t

def ΔW (e t : ℝ) : ℝ := S.ΔWB e t + S.query * S.relationBound t (S.queryDrive t) + t

def Δv (e t : ℝ) : ℝ := S.ΔvB e t + S.query * S.valueBound t + t

def cleared (t a : ℝ) : ℝ :=
  S.X * Real.exp (-(1 - S.rate) * a) +
    (S.blankDrive t / S.σ + 4 * t) / (1 - S.rate)

def targetError (e t : ℝ) : ℝ :=
  (d + 3 + 1 : ℝ) / S.σ *
    (S.Uq * S.Δv e t + S.blankDrive t + (d + 3 : ℝ) * S.K * S.X)

def error (e t : ℝ) : ℝ := S.cleared t S.blank + S.targetError e t +
  2 * S.γ * S.Δv e t + 2 * t

def poolError : ℝ := (d + 3 + 1 : ℝ) / S.σ * ((d + 3 : ℝ) * S.K * S.X)

def decay (a : ℝ) : ℝ := S.X * Real.exp (-(1 - S.rate) * a)

/-- Only the clearable activity and the suppressible recurrent-input term
survive the tuning limit; all bank changes and learning errors vanish. -/
theorem limits {e : ℝ → ℝ} (he : Tendsto e (𝓝 0) (𝓝 0)) :
    Tendsto (fun t ↦ S.ΔW (e t) t) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun t ↦ S.Δv (e t) t) (𝓝 0) (𝓝 0) ∧
    (∀ a, Tendsto (S.cleared · a) (𝓝 0) (𝓝 (S.decay a))) ∧
    Tendsto (fun t ↦ S.targetError (e t) t) (𝓝 0) (𝓝 S.poolError) ∧
    Tendsto (fun t ↦ S.error (e t) t) (𝓝 0)
      (𝓝 (S.decay S.blank + S.poolError)) := by
  have hp : Tendsto (fun t : ℝ ↦ (e t, t)) (𝓝 0) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    he.prodMk_nhds tendsto_id
  have hw : Continuous (fun p : ℝ × ℝ ↦ S.ΔW p.1 p.2) := by
    unfold ΔW ΔWB relationBound queryDrive blankDrive
    fun_prop
  have hv : Continuous (fun p : ℝ × ℝ ↦ S.Δv p.1 p.2) := by
    unfold Δv ΔvB valueBound
    fun_prop
  have hc (a : ℝ) : Continuous (S.cleared · a) := by
    unfold cleared blankDrive
    fun_prop
  have ht : Continuous (fun p : ℝ × ℝ ↦ S.targetError p.1 p.2) := by
    unfold targetError Δv ΔvB valueBound blankDrive
    fun_prop
  have herr : Continuous (fun p : ℝ × ℝ ↦ S.error p.1 p.2) := by
    unfold error targetError Δv ΔvB valueBound cleared blankDrive
    fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Function.comp_def, ΔW, ΔWB, relationBound, queryDrive, blankDrive] using
      hw.continuousAt.tendsto.comp hp
  · simpa [Function.comp_def, Δv, ΔvB, valueBound] using hv.continuousAt.tendsto.comp hp
  · intro a
    simpa [cleared, blankDrive, decay] using (hc a).continuousAt.tendsto (x := 0)
  · simpa [Function.comp_def, targetError, Δv, ΔvB, valueBound, blankDrive, poolError] using
      ht.continuousAt.tendsto.comp hp
  · simpa [Function.comp_def, error, targetError, Δv, ΔvB, valueBound, cleared, blankDrive,
      decay, poolError] using
      herr.continuousAt.tendsto.comp hp

end ReadScale
end
end MindFormal.A617Choice.Training
