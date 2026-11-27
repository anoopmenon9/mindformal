import MindFormal.Equations.A881AcquiredRoutes.Formation
import MindFormal.Run.AccessibleOutcome.Reference
import MindFormal.Equations.NativeComparison
set_option linter.style.header false

/-! Normal-reflection closure followed by native consistency. Strict
activity-only race clearance proves both empty records and hence q=0.
Neither an actual quiet calendar nor actual state closeness is assumed. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set AccessibleOutcome
open scoped NNReal

variable {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem quiet_records_from_response (D : PhysicalCouplingData H N n T Λ)
    (hquiet : ∀ c (t : HorizonTime H) i,
      D.guard c (D.physicalPath (emptyClocks N) t) i < 0) :
    D.coupledHistory = emptyClocks N := by
  have he (c : Bool) (k : ℕ) :
      ((D.flow.schedule (emptyClocks N) c).search k).event = none := by
    have hzero : ((D.flow.schedule (emptyClocks N) c).search 0).event = none := by
      apply (native_none_iff _).mpr
      intro t ht i
      rw [(D.flow.schedule (emptyClocks N) c).initial_release] at ht
      change D.guard c ((D.physicalPath (emptyClocks N)).IccExtend H.coe_nonneg t) i < 0
      rw [show (D.physicalPath (emptyClocks N)).IccExtend H.coe_nonneg t =
        D.physicalPath (emptyClocks N) ⟨t, ht⟩ from
          Set.IccExtend_val H.coe_nonneg (D.physicalPath (emptyClocks N)) ⟨t, ht⟩]
      exact hquiet c _ i
    exact native_terminal_after _ 0 k (Nat.zero_le _) hzero
  apply (coupled_history_unique D.flow (emptyClocks N) D.coupledHistory _
    (physical_coupled_history_spec D)).symm
  intro c
  apply Subtype.ext
  funext k
  simp only [nativeActionHistory, he, emptyClocks, emptyHistory]

/-- The full I--III/D4 error is the printed 2b exp(2 L H). The two
endogenous records are empty because every state in the resulting
corridor is strictly below both race bars. Reflection may start at zero. -/
theorem native_formation_corridor (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = D.start.val)
    {U B C b : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hC : 0 < C) (hb : 0 ≤ b)
    (hinput : ∀ s ∈ Icc 0 (H : ℝ), ‖D.world.input (emptyHistory (Fin N)) s‖ ≤ U)
    (hbound : ∀ t, ‖y t‖ ≤ B)
    (hdriver : ∀ t, ‖D.driver t - referenceInnovation D y hy t‖ ≤ b)
    (hclose : 2 * b * Real.exp
      (2 * (fullBoxLipschitz D.data D.regular U (B + C) : ℝ) * H) < C)
    (hraces : ∀ c t (z : PhysicalState N n T Λ), ‖z.val - y t‖ < C →
      ∀ i, D.guard c z i < 0) :
    D.coupledHistory = emptyClocks N ∧
    (∀ t, ‖(D.coupledPath t).val - y t‖ ≤
      2 * b * Real.exp (2 * (fullBoxLipschitz D.data D.regular U (B + C) : ℝ) * H)) ∧
    (∀ t i, historyPulse (D.pause true) (D.coupledHistory true).val t i = 0) := by
  have hc := quiet_corridor D y hy hy₀ hU hB hC hb hinput hbound hdriver hclose
  have he := quiet_records_from_response D (fun c t => hraces c t _ (hc t).2)
  refine ⟨he, ?_, ?_⟩
  · intro t
    change ‖D.response D.coupledHistory t - y t‖ ≤ _
    rw [he]
    exact (hc t).1
  · intro t i
    rw [he]
    exact congrFun (empty_pulse (D.pause true) t) i

/-- Activity-only Y=O=x turns the source cap into both race margins.
The proof uses the full-state norm and does not require α>0. -/
theorem activity_race_clearance (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (α ι ω C A : ℝ) (outputs : Fin N → Bool)
    (hread : ∀ c (z : PhysicalState N n T Λ) i, D.guard c z i =
      if c then min (mindActivity z.val i - α) (mindActivity z.val i - ι)
        else if outputs i then mindActivity z.val i - ω else -1)
    (hcap : ∀ t i, mindActivity (y t) i ≤ A)
    (hι : A + C < ι) (hω : A + C < ω) :
    ∀ c t (z : PhysicalState N n T Λ), ‖z.val - y t‖ < C →
      ∀ i, D.guard c z i < 0 := by
  intro c t z hz i
  have hh := (norm_le_pi_norm (z.val - y t) (.inr (.inl i))).trans_lt hz
  change |mindActivity z.val i - mindActivity (y t) i| < C at hh
  have hx : mindActivity z.val i < A + C := by linarith [(le_abs_self _).trans_lt hh, hcap t i]
  rw [hread]
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    split_ifs <;> linarith
  · simp only [ite_true]
    exact (min_le_right _ _).trans_lt (by linarith)

end
end MindFormal.A881AcquiredRoutes
