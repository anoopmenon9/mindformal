import MindFormal.Run.A876HistoryRepair.ClockMatch
import MindFormal.Run.GroupRestartKernel

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- No private innovation is added to the three original sources. -/
theorem clock_sourceLaw (G : EquationGround Ω (Fin 3)) :
    BrownianFiltration G.μ G.filtration
      (Sum.elim G.brownian (fun e : Empty ↦ nomatch e)) := by
  let e : Fin 3 ⊕ Empty ≃ Fin 3 := Equiv.sumEmpty (Fin 3) Empty
  refine ⟨?_,?_,?_,?_⟩
  · intro j; cases j with
    | inl j => exact G.isBrownian j
    | inr j => exact j.elim
  · intro j; cases j with
    | inl j => exact G.adapted j
    | inr j => exact j.elim
  · convert G.joint_independent.precomp e.injective using 1
    funext j ω t
    cases j with
    | inl j => rfl
    | inr j => exact j.elim
  · intro s
    let f : (Fin 3 × ℝ≥0 → ℝ) → ((Fin 3 ⊕ Empty) × ℝ≥0 → ℝ) :=
      fun w p ↦ w (e p.1,p.2)
    have hf : Measurable f := Measurable.of_eval fun p ↦ measurable_pi_apply _
    have he : (fun ω ↦ fun p : (Fin 3 ⊕ Empty) × ℝ≥0 ↦
        Sum.elim G.brownian (fun x : Empty ↦ nomatch x) p.1 (s+p.2) ω -
          Sum.elim G.brownian (fun x : Empty ↦ nomatch x) p.1 s ω) =
        f ∘ (fun ω ↦ fun p : Fin 3 × ℝ≥0 ↦
          G.brownian p.1 (s+p.2) ω - G.brownian p.1 s ω) := by
      funext ω p
      rcases p with ⟨j,t⟩
      cases j with
      | inl j => rfl
      | inr j => exact j.elim
    rw [he,← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_right (G.future_independent s)
      (MeasurableSpace.comap_mono hf.comap_le)

set_option maxHeartbeats 800000 in
-- The full joint emitter includes the source and chronological-history products.
/-- The same primitive causal program as the native single-mind witness.
Its memory is an initial preparation bit, not a supplied successful record. -/
def clockGroupWorld (G : EquationGround Ω (Fin 3)) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    GroupEquationWorld (fun _ : Unit ↦ clockMind) G where
  Memory := Bool
  memorySpace := inferInstance
  Private := Empty
  privateFinite := inferInstance
  privateSource := fun e ↦ nomatch e
  sourceLaw := clock_sourceLaw G
  initial := bit
  initial_measurable := hm
  emit := fun t h m _ _ ↦ clockWorldRead m t (h ())
  emit_joint := by
    intro a
    exact clockWorldRead_measurable.comp
      ((measurable_fst.fst.fst.prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp measurable_fst.snd))).prodMk
          (measurable_coe_nnreal_real.comp measurable_snd))
  bound := fun m _ h _ _ ↦ ⟨31,by norm_num,fun t _ ↦
    (clockWorldRead_bounds m t _).2⟩
  positive := fun m _ _ _ t ↦ (clockWorldRead_bounds m t _).1
  supported := by
    intro m w h a t i hi
    exact False.elim (hi (Finset.mem_univ i))

def clockGroup (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (bit : Ω → Bool) (hm : Measurable[G.filtration 0] bit) :
    AdmittedGroup Ω Unit (fun _ ↦ 2) (fun _ ↦ 2)
      (fun _ ↦ Unit) (fun _ ↦ Unit) (Fin 3) where
  mind := fun _ ↦ clockMind
  admission := fun _ ↦ clockMind_admission
  constant := fun _ ↦ clockConstant
  ground := G
  completed := hG
  world := clockGroupWorld G bit hm
  start := fun _ ↦ ⟨fun _ ↦ ⟨clockStartValue,clockStart_physical⟩,measurable_const⟩

/-- Native uniqueness identifies the restart-kernel experiment with the
constructed matched pair, including both records at every horizon. -/
theorem clock_group_identification (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ, ∀ H,
      (fun c ↦ (((clockGroup G hG bit hm).data.globalData ω).toFinite H).history ((),c)) =
        ((clockRun G hG bit hm ω).toFinite H).coupledHistory ∧
      (((clockGroup G hG bit hm).data.globalData ω).toFinite H).path () =
        ((clockRun G hG bit hm ω).toFinite H).coupledPath := by
  filter_upwards [physicalGroup_source_identification (clockGroup G hG bit hm).data,
    clock_run_fields G hG bit hm] with ω hg hs H
  let D := (((clockGroup G hG bit hm).data.globalData ω).toFinite H)
  let R := ((clockRun G hG bit hm ω).toFinite H)
  let h : ClockHistories 2 := fun c ↦ D.history ((),c)
  have hx := physical_group_solution D ()
  apply physical_coupled_unique R (D.path ()) h
  refine ⟨?_,hx.2⟩
  have hi : EqOn ((D.single D.history ()).world.input (h false).val)
      (R.world.input (h false).val) (Ico 0 (H:ℝ)) := by
    intro t ht
    rw [physical_group_input]
    change ((clockGroup G hG bit hm).data.globalData ω).read (max t 0) _ () = _
    rw [hg.2]
    simp only [PhysicalWorld.input,R,PhysicalGlobalData.toFinite,max_eq_left ht.1]
    rw [hs.2]
    change clockWorldRead (bit ω) (t.toNNReal:ℝ) _ = _
    rw [Real.coe_toNNReal t ht.1]
  have hd : (D.member ()).driver = R.driver := by
    ext t : 1
    exact (hg.1 () ⟨t,t.property.1⟩).trans (hs.1 ⟨t,t.property.1⟩).symm
  have he := physicalSolution_data_before_transfer H.property clockMind.drift
    ((D.single D.history ()).world.input (h false).val)
    (historyPulse (clockMind.pause true) (h true).val)
    (R.world.input (h false).val) (historyPulse (clockMind.pause true) (h true).val)
    hi (fun _ _ ↦ rfl) clockStartValue (D.member ()).driver
    (physicalPathValue (D.path ())) hx.1
  rw [hd] at he
  exact he

theorem clock_group_path (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ, ∀ t,
      ((clockGroup G hG bit hm).data.globalData ω).path () t =
        (clockRun G hG bit hm ω).path t := by
  filter_upwards [clock_group_identification G hG bit hm] with ω hω t
  rw [physicalGroupGlobal_path_eq _ t t le_rfl (),physicalGlobal_path_eq _ t t le_rfl,
    (hω t).2]

end
end MindFormal.A876HistoryRepair
