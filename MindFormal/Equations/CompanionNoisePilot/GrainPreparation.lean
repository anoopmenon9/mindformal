import MindFormal.Equations.CompanionNoisePilot.GrainMaps
import MindFormal.Tools.Skorokhod
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set
open scoped NNReal

/-- The source preparation x=r>0, with arbitrary signed learned relation
and two fine value levels. Coarse values store (z0,-z1). -/
def grainPrepared (x w : ℝ) (z : Fin 2 → ℝ) : CoarseGrain := fun c ↦ match c with
  | .inl _ => 2 * w
  | .inr (.inl _) => 2 * x
  | .inr (.inr (.inr _)) => 2 * x
  | .inr (.inr (.inl (_,h,_))) => if h = 0 then z 0 else -z 1

theorem grainPrepared_physical {x : ℝ} (hx : 0 ≤ x) (w z) :
    PhysicalMindState (grainPrepared x w z) := by
  constructor <;> intros <;> change 0 ≤ 2 * x <;> positivity

/-- A proposed full state, used only to construct original-source controls.
Activities and D4 traces stay equal; one chosen fine value rises to score 2. -/
def grainProposal (x w : ℝ) (z : Fin 2 → ℝ) (i : Fin 2) :
    C(HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ), CoarseGrain) :=
  ⟨fun t ↦ grainPrepared x w (fun j ↦ z j +
      if j = i then (2 - x - z j) * (t : ℝ) else 0),by
    apply continuous_pi
    intro c
    rcases c with ij | (j | (⟨j,h,a⟩ | il))
    · change Continuous (fun _ : HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) ↦ 2 * w); fun_prop
    · change Continuous (fun _ : HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) ↦ 2 * x); fun_prop
    · fin_cases h <;> fin_cases i <;> norm_num [grainPrepared] <;> fun_prop
    · change Continuous (fun _ : HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) ↦ 2 * x); fun_prop⟩

theorem grainProposal_physical {x : ℝ} (hx : 0 ≤ x) (w z i t) :
    PhysicalMindState (grainProposal x w z i t) := by
  exact grainPrepared_physical hx w
    (fun j ↦ z j + if j = i then (2 - x - z j) * (t : ℝ) else 0)

theorem grainProposal_zero (x w z i) :
    grainProposal x w z i ⟨0,by norm_num,by norm_num⟩ = grainPrepared x w z := by
  simp [grainProposal]

def grainLiftScore (s : CoarseGrain) (i : Fin 2) : ℝ :=
  mindActivity s 0 / 2 + if i = 0 then mindValue s 0 0 () else -mindValue s 0 1 ()

theorem grainPrepared_score (x w z i) :
    grainLiftScore (grainPrepared x w z) i = x + z i := by
  fin_cases i <;> simp [grainLiftScore,grainPrepared,mindActivity,mindValue]

theorem grainProposal_score (x w z i j t) :
    grainLiftScore (grainProposal x w z i t) j =
      x + z j + if j = i then (2 - x - z j) * (t : ℝ) else 0 := by
  rw [show grainProposal x w z i t = grainPrepared x w
    (fun j ↦ z j + if j = i then (2 - x - z j) * (t : ℝ) else 0) from rfl,
    grainPrepared_score]
  ring

theorem grainLiftScore_close (s t : CoarseGrain) (i : Fin 2) :
    |grainLiftScore s i - grainLiftScore t i| ≤ 2 * ‖s-t‖ := by
  have hx := norm_le_pi_norm (s-t) (.inr (.inl 0))
  have hv (h : Fin 2) := norm_le_pi_norm (s-t) (.inr (.inr (.inl (0,h,()))))
  simp only [Pi.sub_apply,Real.norm_eq_abs] at hx hv
  rw [abs_le] at hx
  rw [abs_le]
  have h0 := abs_le.mp (hv 0)
  have h1 := abs_le.mp (hv 1)
  simp only [grainLiftScore,mindActivity,mindValue]
  split_ifs <;> constructor <;> linarith [norm_nonneg (s-t)]

end
end MindFormal.CompanionNoisePilot
