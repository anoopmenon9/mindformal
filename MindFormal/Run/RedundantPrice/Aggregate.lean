import MindFormal.Run.RedundantPrice.Convolution
import MindFormal.Run.ContractCompletion.ReflectedError

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Complete coefficient certificates on an actual aggregate original driver.
There is no original-source index here, and hence no finite-source or independence
restriction. The driver event is an innovation premise, never a successful-state premise. -/
namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

structure AggregateBox (R : PhysicalGlobalData N n T Λ) (H : ℝ) where
  inputs : Set (Fin N → ℝ)
  (X Xr ρW ρv KW Kv dx dW dv lam : ℝ)
  trace_cap : X ≤ Xr
  trace_start : ∀ i l,mindTrace (R.state 0) i l ≤ Xr
  rate_cap : ∀ l,R.data.rate l ≤ lam
  KW_nonneg : 0 ≤ KW
  Kv_nonneg : 0 ≤ Kv
  world_mem : ∀ h,ChronologicalHistory h → ∀ t ∈ Icc (0:ℝ) H,
    R.read t (actionPast t h) ∈ inputs
  relation_cap : ∀ s,InCorridorBox (R.state 0) X Xr ρW ρv s →
    ∀ u q,0 ≤ u → u ∈ inputs → (∀ i,q i ∈ ({0,1}:Set ℝ)) →
    ∀ i j,|assembledDrift R.data u q s (.inl (i,j))| ≤ KW
  value_cap : ∀ s,InCorridorBox (R.state 0) X Xr ρW ρv s →
    ∀ u q,0 ≤ u → u ∈ inputs → (∀ i,q i ∈ ({0,1}:Set ℝ)) →
    ∀ i b a,|assembledDrift R.data u q s (.inr (.inr (.inl (i,b,a))))| ≤ Kv
  close_W : KW*H+dW < ρW
  close_v : Kv*H+dv < ρv
  close_x : ∀ i,max (mindActivity (R.state 0) i) (1-R.data.activity.g)+2*dx ≤ X

namespace AggregateBox
variable {R : PhysicalGlobalData N n T Λ} {H : ℝ} (B : AggregateBox R H)

def Innovations : Prop :=
  (∀ t ∈ Icc (0:ℝ) H,∀ i,|R.driver t.toNNReal (.inr (.inl i))| ≤ B.dx) ∧
  (∀ t ∈ Icc (0:ℝ) H,∀ i j,|R.driver t.toNNReal (.inl (i,j))| ≤ B.dW) ∧
  ∀ t ∈ Icc (0:ℝ) H,∀ i b a,|R.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))| ≤ B.dv

theorem input_mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) : R.input t ∈ B.inputs := by
  rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht.1,Real.le_coe_toNNReal t⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  exact B.world_mem _ ((R.toFinite t.toNNReal).coupledHistory false).property t ht

/-- Strict artificial-face clearance and the removal of the stop are conclusions. -/
theorem closes (hn : B.Innovations) :
    ∀ t ∈ Icc (0:ℝ) H,
      InCorridorBox (R.state 0) B.X B.Xr B.ρW B.ρv (R.state t) ∧
      (∀ i j,|mindRelation (R.state t) i j-mindRelation (R.state 0) i j| ≤ B.KW*t+B.dW) ∧
      (∀ i b a,|mindValue (R.state t) i b a-mindValue (R.state 0) i b a| ≤ B.Kv*t+B.dv) := by
  have hh := R.box_closure (H := H) (t1 := H) le_rfl B.trace_cap B.trace_start B.rate_cap
    B.KW_nonneg B.Kv_nonneg B.input_mem B.relation_cap B.value_cap
    hn.1 hn.2.1 hn.2.2 B.close_W B.close_v B.close_x
  exact fun t ht ↦ ⟨(hh t ht).1,(hh t ht).2.2.1,(hh t ht).2.2.2.1⟩

/-- Restrict the primitive coefficient certificate, without another stochastic event. -/
def restrict {t : ℝ} (ht : t ≤ H) : AggregateBox R t :=
  { B with
    world_mem := fun h hh s hs ↦ B.world_mem h hh s ⟨hs.1,hs.2.trans ht⟩
    close_W := by nlinarith [B.close_W,B.KW_nonneg]
    close_v := by nlinarith [B.close_v,B.Kv_nonneg] }

theorem innovations_restrict (hn : B.Innovations) {t : ℝ} (ht : t ≤ H) :
    (B.restrict ht).Innovations :=
  ⟨fun s hs ↦ hn.1 s ⟨hs.1,hs.2.trans ht⟩,
    fun s hs ↦ hn.2.1 s ⟨hs.1,hs.2.trans ht⟩,
    fun s hs ↦ hn.2.2 s ⟨hs.1,hs.2.trans ht⟩⟩

end AggregateBox

/-- Primitive full-pool comparison against an independently verified target. Its bound
ranges over every box state, every allowable input and every binary focus mode. -/
structure AggregateComparison (R : PhysicalGlobalData N n T Λ) (H : ℝ)
    (B : AggregateBox R H) where
  target : Fin N → ℝ → ℝ
  start : Fin N → ℝ
  (initialError targetError : ℝ)
  initialError_nonneg : 0 ≤ initialError
  targetError_nonneg : 0 ≤ targetError
  initial : ∀ i,|mindActivity (R.state 0) i-start i| ≤ initialError
  integrable : ∀ i,IntervalIntegrable (target i) volume 0 H
  comparison : ∀ t ∈ Icc (0:ℝ) H,∀ s,
    InCorridorBox (R.state 0) B.X B.Xr B.ρW B.ρv s →
    ∀ u q,0 ≤ u → u ∈ B.inputs → (∀ i,q i ∈ ({0,1}:Set ℝ)) → ∀ i,
    |normalizedTarget R.data.activity.σ R.data.activity.g (assembledInputs R.data u q s) i-
      target i t| ≤ targetError

namespace AggregateComparison
variable {R : PhysicalGlobalData N n T Λ} {H : ℝ} {B : AggregateBox R H}
  (C : AggregateComparison R H B)

def reference (i : Fin N) (t : ℝ) : ℝ := expConv R.data.activity.ν (C.start i) (C.target i) t

def activityError : ℝ := C.initialError+C.targetError+2*B.dx

/-- Complete target, aggregate innovation and initial uncertainty imply the activity bill. -/
theorem activity_error (hH : 0 ≤ H) (hn : B.Innovations) (i : Fin N) :
    |mindActivity (R.state H) i-C.reference i H| ≤ C.activityError := by
  have hh := B.closes hn
  have ht : ∀ t ∈ Icc (0:ℝ) H,|R.target i t-C.target i t| ≤ C.targetError := by
    intro t ht
    exact C.comparison t ht _ (hh t ht).1 _ _ (R.input_nonneg t)
      (B.input_mem t ht) (R.pulse_mem t) i
  have hi := (R.target_integrable i hH).sub (C.integrable i)
  have he := expConv_sub_le R.data.activity.ν_pos hH (R.target_integrable i hH)
    (C.integrable i) (C.initial i)
  have hb := (expConv_bounds (ν := R.data.activity.ν) (x₀ := 0)
    R.data.activity.ν_pos hH (by rfl) hi.abs (fun _ _ ↦ abs_nonneg _)
    ht).2
  rw [expConv_eq] at hb
  simp only [mul_zero,zero_add,max_eq_right C.targetError_nonneg] at hb
  have hx := R.activity_near_targetConv i (fun t ht ↦ hn.1 t ht i) H ⟨hH,le_rfl⟩
  have hs := (abs_sub_le (mindActivity (R.state H) i) (R.targetConv i H)
    (C.reference i H)).trans (add_le_add hx he)
  dsimp only [activityError]
  linarith

/-- The verified full-pool target is restricted together with its coefficient box. -/
def restrict {t : ℝ} (ht : t ∈ Icc (0:ℝ) H) :
    AggregateComparison R t (B.restrict ht.2) :=
  { C with
    integrable := fun i ↦ (C.integrable i).mono_set (by
      rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
      exact Icc_subset_Icc le_rfl ht.2)
    comparison := fun s hs ↦ C.comparison s ⟨hs.1,hs.2.trans ht.2⟩ }

theorem activity_error_at (hn : B.Innovations) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) H) (i : Fin N) :
    |mindActivity (R.state t) i-C.reference i t| ≤ C.activityError :=
  (C.restrict ht).activity_error ht.1 (B.innovations_restrict hn ht.2) i

/-- A separate cue error is paid against its own awareness gap. -/
theorem cue_awareness (hH : 0 ≤ H) (hn : B.Innovations) (cue : Fin N) (α : ℝ) :
    (α+C.activityError ≤ C.reference cue H → α ≤ mindActivity (R.state H) cue) ∧
    (C.reference cue H+C.activityError < α → mindActivity (R.state H) cue < α) :=
  awareness_transfer (C.activity_error hH hn cue)

/-- Affine endpoint values remain actual moving banks. The full contrast residual
is paid separately; no actual activity or score error is assumed. -/
theorem contrast_error (hH : 0 ≤ H) (hn : B.Innovations) (accept refuse : Fin N)
    (va vr V Ev : ℝ) (hv : |(va-vr)-V| ≤ Ev) :
    |((mindActivity (R.state H) accept+va)-(mindActivity (R.state H) refuse+vr))-
      ((C.reference accept H-C.reference refuse H)+V)| ≤ 2*C.activityError+Ev :=
  ContractCompletion.contrast_error _ _ _ _ _ _ _ _ _
    (C.activity_error hH hn accept) (C.activity_error hH hn refuse) hv

end AggregateComparison
end
end MindFormal.RedundantPrice
