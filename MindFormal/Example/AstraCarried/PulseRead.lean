import MindFormal.Example.AstraCarried.NativeLaunch
import MindFormal.Example.AstraCarried.ReferenceStability

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

def cueActivity (S : Finset (Fin N)) (seed : ℝ) : Fin N → ℝ :=
  fun i ↦ if i ∈ S then seed else 0

theorem cueActivity_nonnegative (S : Finset (Fin N)) {seed : ℝ} (hs : 0 ≤ seed) :
    ∀ i, 0 ≤ cueActivity S seed i := by
  intro i
  simp only [cueActivity]
  split_ifs
  · exact hs
  · exact le_rfl

/-- A finite physical launch followed by the fixed read approximates
the ideal activity read uniformly in the carried trace and in a small
bank neighborhood. The full read comparison starts at the actual trace;
its finite error bound is independent of the launch amplitude. -/
theorem pulse_read_close (P : Parameters) (S : Finset (Fin N)) (hS : 0 < S.card)
    {seed : ℝ} (hs : 0 < seed) (hs1 : seed ≤ 1)
    (hsL : seed < 1 / (S.card : ℝ) - 1 / 10)
    (V : Fin N → ℝ) (hV : ∀ i, 0 ≤ V i)
    (K₀ : ℝ) (hK₀ : 0 ≤ K₀) {X R : ℝ} (hX : 0 ≤ X) (hR : 0 < R) (H : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (U : ℝ) (hU : 0 < U),
      ∀ (W₀ : RelationBank N), ‖W₀‖ ≤ K₀ →
      ∀ (W : RelationBank N), ‖W-W₀‖ ≤ δ →
      ∀ (r : Fin N → ℝ) (hr : ∀ i, r i ∈ Icc 0 X),
      let τ := launchDuration P.ν (1 / (S.card : ℝ) - 1 / 10) seed
      let C := Calendar.pulseThen (cueActivity S U) V (cueActivity_nonnegative S hU.le) hV τ
      let z : PhysicalState N 1 Unit Unit :=
        ⟨blankState W r,blankState_physical W r (fun i ↦ (hr i).1)⟩
      let b : PhysicalState N 1 Unit Unit :=
        ⟨seedState W₀ (cueActivity S seed) 0,
          seedState_physical _ _ _ (cueActivity_nonnegative S hs.le) (fun _ ↦ le_rfl)⟩
      (∀ t ∈ Icc 0 τ, ∀ i ∉ S, mindActivity ((C.reference P z).state t) i = 0) ∧
      (∀ t ∈ Icc 0 (H : ℝ), ∀ i,
        |mindActivity ((C.reference P z).state (τ+t)) i -
          mindActivity (((Calendar.constant V hV).reference P b).state t) i| < R) := by
  let τ := launchDuration P.ν (1 / (S.card : ℝ) - 1 / 10) seed
  have hτ : 0 < τ := (launchDuration_properties
    (by exact_mod_cast P.ν_pos) hs hsL).1
  let D := Calendar.constant V hV
  let B := K₀ + X + (P.rate : ℝ)*(τ+H) + 1
  let K := fullBoxLipschitz (gainComparison (coefficients N P 1) 1)
    (gainComparison_regular _ (coefficientRegular N P) 1) D.bound (B+R)
  let E := Real.exp (2*(K : ℝ)*H)
  have hE : 0 < E := Real.exp_pos _
  let δ := min 1 (R/(4*E))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδR : 2*δ*E < R := by
    have := (le_div_iff₀ (show 0 < 4*E by positivity)).mp (min_le_right 1 (R/(4*E)))
    nlinarith
  obtain ⟨U,hU,hlaunch⟩ := native_launch P S hS
    (show 0 ≤ K₀+1 by positivity) hs hsL hδ
  refine ⟨δ,hδ,U,hU,?_⟩
  intro W₀ hW₀ W hW r hr τ' C z b
  have hWb (j k : Fin N) : |W (j,k)| ≤ K₀+1 := by
    have hcoord := norm_le_pi_norm W (j,k)
    have hh := norm_le_norm_sub_add W W₀
    exact hcoord.trans (by linarith)
  have hp := hlaunch V hV W hWb r (fun i ↦ (hr i).1)
  let A := C.reference P z
  have hp' : (∀ i ∈ S, |mindActivity (A.state τ) i-seed| < δ) ∧
      (∀ t ∈ Icc 0 τ, ∀ i ∉ S, mindActivity (A.state t) i = 0) := hp
  refine ⟨hp'.2,?_⟩
  intro t ht i
  have hrate : 0 ≤ (P.rate : ℝ) := by exact_mod_cast P.rate_pos.le
  let a : PhysicalState N 1 Unit Unit :=
    ⟨A.state τ,(physicalGlobal_coordinate_fields A).2 τ hτ.le⟩
  let r₁ := fun i ↦ mindTrace a.val i ()
  have hr₁ : ∀ i, 0 ≤ r₁ i := fun i ↦ a.property.2 i ()
  have hr₁B (j : Fin N) : r₁ j ≤ X+(P.rate : ℝ)*τ := by
    have hh := physical_trace_window A j () (a := 0) (X := 1) le_rfl hτ.le
      (fun s hs ↦ reference_activity_le_one C P z (by intro i; norm_num [z,blankState,
        mindActivity]) hs.1 j)
    rw [physicalGlobal_state_zero,sub_zero,mul_one] at hh
    have hh' : mindTrace (A.state τ) j () ≤ r j+(P.rate : ℝ)*τ := hh.2
    change mindTrace (A.state τ) j () ≤ X+(P.rate : ℝ)*τ
    linarith [(hr j).2]
  let b₁ : PhysicalState N 1 Unit Unit :=
    ⟨seedState W₀ (cueActivity S seed) r₁,
      seedState_physical _ _ _ (cueActivity_nonnegative S hs.le) hr₁⟩
  have hstart : ‖a.val-b₁.val‖ ≤ δ := by
    apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
    intro j
    rcases j with jk | (j | (⟨j,k,u⟩ | ⟨j,l⟩))
    · change |mindRelation (A.state τ) jk.1 jk.2-W₀ jk| ≤ δ
      rw [reference_bank C P z hτ.le]
      exact (norm_le_pi_norm (W-W₀) jk).trans hW
    · change |mindActivity (A.state τ) j-cueActivity S seed j| ≤ δ
      by_cases hj : j ∈ S
      · simpa only [cueActivity,ite_eq_left hj] using (hp'.1 j hj).le
      · rw [hp'.2 τ ⟨hτ.le,le_rfl⟩ j hj]
        simpa only [cueActivity,ite_eq_right hj,sub_zero,abs_zero] using hδ.le
    · change |mindValue (A.state τ) j k u-0| ≤ δ
      rw [reference_value_zero_global C P z (by intro i b a; rfl) hτ.le,sub_zero,abs_zero]
      exact hδ.le
    · cases l
      change |r₁ j-r₁ j| ≤ δ
      simpa using hδ.le
  have hyB : ∀ t, ‖referencePath D P b₁ H t‖ ≤ B := by
    apply reference_bound (K := ‖W₀‖) (X := X+(P.rate : ℝ)*τ)
    · dsimp [B]; linarith [mul_nonneg hrate (add_nonneg hτ.le H.coe_nonneg)]
    · dsimp [B]; linarith [mul_nonneg hrate (add_nonneg hτ.le H.coe_nonneg)]
    · dsimp [B]; nlinarith
    · intro j k; exact norm_le_pi_norm W₀ (j,k)
    · intro j; change cueActivity S seed j ≤ 1
      simp only [cueActivity]
      split_ifs
      · exact hs1
      · norm_num
    · intro j k u; rfl
    · intro j l; exact hr₁B j
  have hc := reference_stability D P a b₁ H hR.le hδ.le hyB hstart hδR
  have hst := (norm_le_pi_norm
    (referencePath D P a H ⟨t,ht⟩-referencePath D P b₁ H ⟨t,ht⟩) (.inr (.inl i))).trans_lt
      (hc ⟨t,ht⟩)
  let Hfull : ℝ≥0 := ⟨τ+(H : ℝ),by positivity⟩
  let cut : HorizonTime (Hfull : ℝ) := ⟨τ,hτ.le,by change τ ≤ τ+(H : ℝ); linarith [H.coe_nonneg]⟩
  let t' : HorizonTime ((Hfull : ℝ)-cut) := ⟨t,ht.1,by
    change t ≤ τ+(H : ℝ)-τ
    linarith [ht.2]⟩
  have he := reference_continuation C P z Hfull cut t'
  change A.state (τ+t) = ((C.shift τ).reference P a).state t at he
  have hd := referencePath_input_congr (C.shift τ) D P a H
    (fun s hs ↦ Calendar.pulseThen_after _ _ _ _ hτ.le hs.1)
  have hde := congrArg (fun f ↦ f ⟨t,ht⟩) hd
  simp only [referencePath_eval] at hde
  change |mindActivity (referencePath D P a H ⟨t,ht⟩) i-
    mindActivity (referencePath D P b₁ H ⟨t,ht⟩) i| < R at hst
  rw [referencePath_eval,referencePath_eval,
    reference_activity_trace_global P W₀ V hV (cueActivity S seed)
      (cueActivity_nonnegative S hs.le) r₁ hr₁ ht.1] at hst
  rw [he,hde]
  exact hst

end
end MindFormal.AstraCarried
