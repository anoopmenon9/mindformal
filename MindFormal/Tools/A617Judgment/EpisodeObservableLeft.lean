import MindFormal.Tools.A617Judgment.EpisodeObservables
import MindFormal.Tools.A617Judgment.EpisodeGridSample
set_option linter.style.header false

/-! Left limits of the actual marked polynomial increment. Uniform grid
samples select the pre-jump state at every positive clock atom. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace Quadratic
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]

theorem continuous_eval (p : Quadratic I) :
    Continuous (fun z : I × (I → ℝ) × (I → ℝ) ↦ p.eval z.1 z.2.1 z.2.2) := by
  have hc : ∀ c : I → ℝ, Continuous
      (fun z : I × (I → ℝ) × (I → ℝ) ↦ c z.1) :=
    fun _ ↦ continuous_of_discreteTopology.comp continuous_fst
  unfold eval
  fun_prop

theorem tendsto_eval {J : Type*} {l : Filter J} (p : Quadratic I)
    {world : J → I} {x r : I → J → ℝ} {s : I} {a b : I → ℝ}
    (hw : Tendsto world l (𝓝 s))
    (hx : ∀ i, Tendsto (x i) l (𝓝 (a i))) (hr : ∀ i, Tendsto (r i) l (𝓝 (b i))) :
    Tendsto (fun t ↦ p.eval (world t) (fun i ↦ x i t) (fun i ↦ r i t)) l
      (𝓝 (p.eval s a b)) :=
  (p.continuous_eval.tendsto _).comp
    (hw.prodMk_nhds ((tendsto_pi_nhds.mpr hx).prodMk_nhds (tendsto_pi_nhds.mpr hr)))
end Quadratic

namespace Clock
universe u
variable {I : Type u}

open Classical in
def leftWorld (K : ℕ) (H : ℝ) (initial : I) (t : ℝ) (ω : Space (I → I)) : I :=
  if Simple ω then FiniteJumps.before initial
    ((schedule ω K).filter fun e ↦ decide (e.1 ≤ H)) t else initial

theorem stoppedWorld_ae_leftWorld (K : ℕ) (H : ℝ) (initial : I) (ω : Space (I → I)) :
    (fun t ↦ stoppedWorld K H initial t ω) =ᵐ[volume]
      (fun t ↦ leftWorld K H initial t ω) := by
  classical
  by_cases hω : Simple ω
  · simpa only [stoppedWorld,leftWorld,ite_eq_left hω] using
      FiniteJumps.through_ae_eq_before initial
        ((schedule ω K).filter fun e ↦ decide (e.1 ≤ H))
  · exact Filter.Eventually.of_forall (fun t ↦ by
      simp only [stoppedWorld,leftWorld,ite_eq_right hω])

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [TopologicalSpace I] [DiscreteTopology I]

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [DiscreteTopology I] in
theorem stoppedWorld_tendsto_left (K : ℕ) (H : ℝ) (initial : I)
    (ω : Space (I → I)) (t : ℝ) :
    Tendsto (fun s ↦ stoppedWorld K H initial s ω) (𝓝[<] t)
      (𝓝 (leftWorld K H initial t ω)) := by
  classical
  by_cases hω : Simple ω
  · simp only [stoppedWorld,leftWorld,ite_eq_left hω]
    apply tendsto_const_nhds.congr'
    exact (FiniteJumps.left_decisions
      ((schedule ω K).filter fun e ↦ decide (e.1 ≤ H)) t).mono
        (fun s hs ↦ (FiniteJumps.through_eq_before initial _ hs).symm)
  · simpa only [stoppedWorld,leftWorld,ite_eq_right hω] using tendsto_const_nhds

def leftObservable (p : Quadratic I) (ν rate A : ℝ) (K : ℕ) (H : ℝ)
    (initial : I) (mark : I → I) (ω : Space (I → I)) (t : ℝ) : ℝ :=
  p.eval (mark (leftWorld K H initial t ω))
    (fun i ↦ filterX ν A K H initial i ω t)
    (fun i ↦ filterR ν rate A K H initial i ω t)

def leftJumpObservable (p : Quadratic I) (ν rate A : ℝ) (K : ℕ) (H : ℝ)
    (initial : I) (mark : I → I) (ω : Space (I → I)) (t : ℝ) : ℝ :=
  leftObservable p ν rate A K H initial mark ω t-
    leftObservable p ν rate A K H initial id ω t

theorem observable_tendsto_left (p : Quadratic I) (ν rate A : ℝ) (K : ℕ) (H : ℝ)
    (initial : I) (mark : I → I) (ω : Space (I → I)) (t : ℝ) :
    Tendsto (observable p ν rate A K H initial mark ω) (𝓝[<] t)
      (𝓝 (leftObservable p ν rate A K H initial mark ω t)) := by
  apply Quadratic.tendsto_eval
  · exact (continuous_of_discreteTopology.tendsto _).comp
      (stoppedWorld_tendsto_left K H initial ω t)
  · intro i
    exact (filterX_continuous ν A K H initial i ω).continuousAt.continuousWithinAt
  · intro i
    exact (filterR_continuous ν rate A K H initial i ω).continuousAt.continuousWithinAt

theorem jumpObservable_tendsto_left (p : Quadratic I) (ν rate A : ℝ)
    (K : ℕ) (H : ℝ) (initial : I) (mark : I → I) (ω : Space (I → I)) (t : ℝ) :
    Tendsto (jumpObservable p ν rate A K H initial mark ω) (𝓝[<] t)
      (𝓝 (leftJumpObservable p ν rate A K H initial mark ω t)) :=
  (observable_tendsto_left p ν rate A K H initial mark ω t).sub
    (observable_tendsto_left p ν rate A K H initial id ω t)

theorem timeStep_jump_tendsto (p : Quadratic I) (ν rate A : ℝ)
    (K : ℕ) {H t : ℝ} (hH : 0 < H) (ht : t ∈ Ioc 0 H)
    (initial : I) (mark : I → I) (ω : Space (I → I)) :
    Tendsto (fun n : ℕ ↦ timeStep (jumpObservable p ν rate A K H initial mark ω) H (n+1) t)
      atTop (𝓝 (leftJumpObservable p ν rate A K H initial mark ω t)) := by
  have hh := (jumpObservable_tendsto_left p ν rate A K H initial mark ω t).comp
    (leftSample_tendsto_left ht)
  apply hh.congr'
  exact Filter.Eventually.of_forall fun n ↦
    (timeStep_eq_sample _ hH (Nat.succ_pos n) ht).symm

omit [MeasurableSpace I] [MeasurableSingletonClass I]
  [TopologicalSpace I] [DiscreteTopology I] in
theorem jumpObservable_ae_leftJumpObservable (p : Quadratic I) (ν rate A : ℝ)
    (K : ℕ) (H : ℝ) (initial : I) (mark : I → I) (ω : Space (I → I)) :
    jumpObservable p ν rate A K H initial mark ω =ᵐ[volume]
      leftJumpObservable p ν rate A K H initial mark ω := by
  filter_upwards [stoppedWorld_ae_leftWorld K H initial ω] with t ht
  simp only [jumpObservable,leftJumpObservable,observable,leftObservable,ht]

end Clock
end
end MindFormal.A617Judgment.Episodes
