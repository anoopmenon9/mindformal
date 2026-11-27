import MindFormal.Example.ReceiptTiming.NativeMargins
import MindFormal.Example.ReceiptTiming.ActualPreparation

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

def Preparation.index (P : Preparation) : ℕ := P.nb+P.nw+P.na

theorem Preparation.index_time (P : Preparation) : (10:ℝ)*P.index=P.S := by
  unfold Preparation.index Preparation.S Preparation.Hb Preparation.Hw Preparation.Ha
  push_cast
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Qualification at every retained preparation release is read from the
actual state bound. The final a event is selected by the native maximal-score
and priority rules, then identified with the actual causal record slot. -/
theorem native_acquisition {e δ : ℝ} (A : AcquiredPreparation e)
    (heδ : e+δ < 1/100) (heδ' : e+3*δ ≤ 1)
    (arm : Arm) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω)
    (hclose : ∀ t ∈ Icc 0 A.P.S,
      ‖((experiment A.P arm hε hγ G hG).supportHistory ω).state t-
        preparationState A.P.Hb A.P.Hw A.v t‖ < δ) :
    let E := experiment A.P arm hε hγ G hG
    let S := (E.supportHistory ω).native A.P.H false
    (∀ k ≤ A.P.index,S.release k=10*k ∧
      ∃ i,(S.search k).event=some ((10:ℝ)*k,i)) ∧
    ((actualFinite A.P arm hε hγ G hG ω).coupledHistory false).val.val A.P.index=
      (A.P.S,Sum.inl a) := by
  let E := experiment A.P arm hε hγ G hG
  let D := E.supportHistory ω
  let S := D.native A.P.H false
  have hSH : A.P.S ≤ A.P.H := by unfold Preparation.H; linarith
  have hq : ∀ k ≤ A.P.index,∃ i,0 ≤ D.reads.guards false (D.realPath (10*k)) i := by
    intro k hk
    have hkt : (10:ℝ)*k ∈ Icc 0 A.P.S := by
      refine ⟨by positivity,?_⟩
      rw [← A.P.index_time]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by norm_num)
    have hc := hclose (10*k) hkt
    have ho := abs_le.mp (nativeO_error (D.state (10*k))
      (preparationState A.P.Hb A.P.Hw A.v (10*k)) b)
    have hb := A.b_score (10*k) hkt
    refine ⟨b,?_⟩
    change 0 ≤ (mind ε).reads.guards false (D.realPath (10*k)) b
    rw [action_guard]
    norm_num only [b,show (0:Content)<2 from by decide,ite_true]
    change 0 ≤ nativeO (D.state (10*k)) b+1
    change -e ≤ nativeO (preparationState A.P.Hb A.P.Hw A.v (10*k)) b at hb
    linarith
  have hgrid := action_grid_prefix S A.P.index (by rw [A.P.index_time]; exact hSH) hq
  refine ⟨hgrid,?_⟩
  have henter : ‖D.state A.P.S-enteringState‖ < 1/100 := by
    calc
      _ ≤ ‖D.state A.P.S-preparationState A.P.Hb A.P.Hw A.v A.P.S‖+
          ‖preparationState A.P.Hb A.P.Hw A.v A.P.S-enteringState‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le
          (D.state A.P.S-preparationState A.P.Hb A.P.Hw A.v A.P.S)
          (preparationState A.P.Hb A.P.Hw A.v A.P.S-enteringState)
      _ < δ+e := add_lt_add (hclose A.P.S ⟨A.P.S_positive.le,le_rfl⟩) A.endpoint
      _ < _ := by linarith
  obtain ⟨hba,hqa⟩ := entering_winner henter
  have hr : S.release A.P.index=A.P.S := (hgrid A.P.index le_rfl).1.trans A.P.index_time
  have hw := a_read_winner ε (D.realPath A.P.S) hba hqa
  have hreads : D.reads=(mind ε).reads := rfl
  have he := qualified_release_priority (S.search A.P.index) (by rw [hr]; exact hSH) a
    (by simpa only [hreads,hr] using hw.1)
    (by simpa only [hreads,hr] using hw.2.1)
    (by simpa only [hreads,hr] using hw.2.2)
  have he' : (S.search A.P.index).event=some (A.P.S,a) := by simpa only [hr] using he
  exact (E.support_record_event_iff ⟨A.P.H,A.P.horizon_positive.le⟩ false A.P.index ω A.P.S a).mpr
    he'

end
end MindFormal.ReceiptTiming
