import MindFormal.Tools.A617Judgment.EpisodeFastResolvent
import MindFormal.Tools.A617Judgment.EpisodeRowMatrix
set_option linter.style.header false

/-! A continuous finite-parameter route to the labelled NC1 corner.
For t>0 its settings are nu=U=1/t and beta=1-t^2. The value at zero
is used only to choose strictly positive finite settings. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix
open scoped BigOperators Topology
variable {I : Type*} [Fintype I] [DecidableEq I]

def cornerAmplitude (σ g t : ℝ) : ℝ := (1+σ*t)⁻¹-g
def cornerResolvent (G : Generator I) (t : ℝ) : Matrix I I ℝ := (1-t • G.Q)⁻¹
def cornerCross (G : Generator I) (d : I → ℝ) (rate σ g t : ℝ) : Matrix I I ℝ :=
  fun i j ↦ cornerAmplitude σ g t*d i*(G.resolvent rate*cornerResolvent G t) i j
def cornerActivity (G : Generator I) (d : I → ℝ) (σ g t : ℝ) : Matrix I I ℝ :=
  fun i j ↦ (cornerAmplitude σ g t)^2/2*
    (d i*cornerResolvent G t i j+d j*cornerResolvent G t j i)
def cornerTrace (G : Generator I) (d : I → ℝ) (rate σ g t : ℝ) : Matrix I I ℝ :=
  fun i j ↦ (rate*t*cornerActivity G d σ g t i j+
    cornerAmplitude σ g t*cornerCross G d rate σ g t i j)/(rate*t+1)
def cornerMatrix (G : Generator I) (d : I → ℝ) (rate σ g t : ℝ) (i : I) : Matrix I I ℝ :=
  t^2 • cornerTrace G d rate σ g t+((1-t^2)*cornerAmplitude σ g t*d i) • 1
def cornerForce (G : Generator I) (d : I → ℝ) (rate σ g t : ℝ) (i : I) : I → ℝ :=
  fun j ↦ t*cornerCross G d rate σ g t j i+(1-t^2)*cornerTrace G d rate σ g t j i

theorem cornerAmplitude_continuousAt (σ g : ℝ) : ContinuousAt (cornerAmplitude σ g) 0 := by
  unfold cornerAmplitude
  fun_prop (disch := norm_num)

theorem cornerResolvent_continuousAt (G : Generator I) :
    ContinuousAt (cornerResolvent G) 0 := by
  have hi : ContinuousAt (Inv.inv : Matrix I I ℝ → Matrix I I ℝ) 1 := by
    apply continuousAt_matrix_inv
    simp only [Matrix.det_one,Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by norm_num)
  have ha : ContinuousAt (fun t : ℝ ↦ (1 : Matrix I I ℝ)-t • G.Q) 0 := by fun_prop
  exact hi.comp_of_eq ha (by simp) 

theorem cornerCross_continuousAt (G : Generator I) (d : I → ℝ) (rate σ g : ℝ) :
    ContinuousAt (cornerCross G d rate σ g) 0 := by
  have hA := cornerAmplitude_continuousAt σ g
  have hR := cornerResolvent_continuousAt G
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  dsimp only [cornerCross,Matrix.mul_apply]
  exact (hA.mul_const (d i)).mul
    (tendsto_finsetSum _ fun k _ ↦ continuousAt_const.mul
      (((continuous_apply j).continuousAt).comp
        (((continuous_apply k).continuousAt).comp hR)))

theorem cornerActivity_continuousAt (G : Generator I) (d : I → ℝ) (σ g : ℝ) :
    ContinuousAt (cornerActivity G d σ g) 0 := by
  have hA := cornerAmplitude_continuousAt σ g
  have hR := cornerResolvent_continuousAt G
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  dsimp only [cornerActivity]
  have hij := ((continuous_apply j).continuousAt).comp
    (((continuous_apply i).continuousAt).comp hR)
  have hji := ((continuous_apply i).continuousAt).comp
    (((continuous_apply j).continuousAt).comp hR)
  exact ((hA.pow 2).div_const 2).mul ((hij.const_mul (d i)).add (hji.const_mul (d j)))

theorem cornerTrace_continuousAt (G : Generator I) (d : I → ℝ) (rate σ g : ℝ) :
    ContinuousAt (cornerTrace G d rate σ g) 0 := by
  have hA := cornerAmplitude_continuousAt σ g
  have hK := cornerCross_continuousAt G d rate σ g
  have hV := cornerActivity_continuousAt G d σ g
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have hKij := ((continuous_apply j).continuousAt).comp
    (((continuous_apply i).continuousAt).comp hK)
  have hVij := ((continuous_apply j).continuousAt).comp
    (((continuous_apply i).continuousAt).comp hV)
  dsimp only [cornerTrace]
  exact (((continuousAt_id.const_mul rate).mul hVij).add (hA.mul hKij)).div
    ((continuousAt_id.const_mul rate).add_const 1) (by norm_num)

theorem cornerMatrix_continuousAt (G : Generator I) (d : I → ℝ) (rate σ g : ℝ) (i : I) :
    ContinuousAt (fun t ↦ cornerMatrix G d rate σ g t i) 0 := by
  have hA := cornerAmplitude_continuousAt σ g
  have hH := cornerTrace_continuousAt G d rate σ g
  unfold cornerMatrix
  fun_prop

theorem cornerForce_continuousAt (G : Generator I) (d : I → ℝ) (rate σ g : ℝ) (i : I) :
    ContinuousAt (fun t ↦ cornerForce G d rate σ g t i) 0 := by
  have hK := cornerCross_continuousAt G d rate σ g
  have hH := cornerTrace_continuousAt G d rate σ g
  apply continuousAt_pi.mpr
  intro j
  have hKji := ((continuous_apply i).continuousAt).comp
    (((continuous_apply j).continuousAt).comp hK)
  have hHji := ((continuous_apply i).continuousAt).comp
    (((continuous_apply j).continuousAt).comp hH)
  exact continuousAt_id.mul hKji |>.add
    ((continuousAt_const.sub (continuousAt_id.pow 2)).mul hHji)

@[simp] theorem cornerAmplitude_zero (σ g : ℝ) : cornerAmplitude σ g 0 = 1-g := by
  simp [cornerAmplitude]
@[simp] theorem cornerResolvent_zero (G : Generator I) : cornerResolvent G 0 = 1 := by
  simp [cornerResolvent]
@[simp] theorem cornerCross_zero (G : Generator I) (d : I → ℝ) (rate σ g : ℝ) (i j : I) :
    cornerCross G d rate σ g 0 i j = (1-g)*d i*G.resolvent rate i j := by
  simp [cornerCross]
@[simp] theorem cornerTrace_zero (G : Generator I) (d : I → ℝ) (rate σ g : ℝ) (i j : I) :
    cornerTrace G d rate σ g 0 i j = (1-g)^2*d i*G.resolvent rate i j := by
  simp [cornerTrace]
  ring
@[simp] theorem cornerMatrix_zero (G : Generator I) (d : I → ℝ) (rate σ g : ℝ) (i : I) :
    cornerMatrix G d rate σ g 0 i = ((1-g)*d i) • 1 := by simp [cornerMatrix]
@[simp] theorem cornerForce_zero (G : Generator I) (d : I → ℝ) (rate σ g : ℝ) (i j : I) :
    cornerForce G d rate σ g 0 i j = (1-g)^2*d j*G.resolvent rate j i := by
  simp [cornerForce]

end
end MindFormal.A617Judgment.Episodes
