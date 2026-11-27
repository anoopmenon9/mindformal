import MindFormal.Tools.A617Judgment.EpisodeBindingBounds
set_option linter.style.header false

/-! The deterministic population-error part of N3 vanishes along the
same finite corner path, with the entering activity allowance bx=t.
Occupation excursions and relation noise are paid separately. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Filter
open scoped Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

def cornerActivityError (N : ℕ) (σ Kw X t : ℝ) : ℝ :=
  (N+1)*((N : ℝ)*Kw*X)*t/(1+(σ-(N : ℝ)*Kw*X)*t)+2*t
def cornerForceError (N : ℕ) (σ g Kw X t : ℝ) : ℝ :=
  (t+(1-t^2)*(X+cornerAmplitude σ g t))*cornerActivityError N σ Kw X t
def cornerMatrixError (N : ℕ) (σ g Kw X t : ℝ) : ℝ :=
  ((N : ℝ)*t^2*(X+cornerAmplitude σ g t)+(1-t^2))*cornerActivityError N σ Kw X t
def cornerMatrixBound (N : ℕ) (X t : ℝ) : ℝ := (N : ℝ)*t^2*X^2+(1-t^2)*X
def cornerPopulationError (G : Generator I) (d : I → ℝ) (N : ℕ)
    (rate σ g dose Kw X t : ℝ) : ℝ :=
  Real.exp (dose*cornerMatrixBound N X t)*dose*
    (cornerForceError N σ g Kw X t+
      cornerMatrixError N σ g Kw X t*cornerCeiling G d rate σ g t)

theorem cornerActivityError_continuousAt (N : ℕ) (σ Kw X : ℝ) :
    ContinuousAt (cornerActivityError N σ Kw X) 0 := by
  unfold cornerActivityError
  fun_prop (disch := norm_num)

theorem cornerPopulationError_continuousAt (G : Generator I) (d : I → ℝ)
    (hdpos : ∀ i, 0 < d i) (N : ℕ) (rate σ dose Kw X : ℝ) {g : ℝ} (hg : g < 1) :
    ContinuousAt (cornerPopulationError G d N rate σ g dose Kw X) 0 := by
  have hA := cornerAmplitude_continuousAt σ g
  have hdx := cornerActivityError_continuousAt N σ Kw X
  have hK := cornerCeiling_continuousAt G d hdpos rate σ hg
  unfold cornerPopulationError cornerForceError cornerMatrixError cornerMatrixBound
  fun_prop

@[simp] theorem cornerPopulationError_zero (G : Generator I) (d : I → ℝ)
    (N : ℕ) (rate σ g dose Kw X : ℝ) :
    cornerPopulationError G d N rate σ g dose Kw X 0 = 0 := by
  simp [cornerPopulationError,cornerForceError,cornerMatrixError,cornerActivityError]

theorem tendsto_cornerPopulationError (G : Generator I) (d : I → ℝ)
    (hdpos : ∀ i, 0 < d i) (N : ℕ) (rate σ dose Kw X : ℝ) {g : ℝ} (hg : g < 1) :
    Tendsto (cornerPopulationError G d N rate σ g dose Kw X) (𝓝 (0 : ℝ)) (𝓝 0) := by
  simpa only [cornerPopulationError_zero] using
    (cornerPopulationError_continuousAt G d hdpos N rate σ dose Kw X hg).tendsto

end
end MindFormal.A617Judgment.Episodes
