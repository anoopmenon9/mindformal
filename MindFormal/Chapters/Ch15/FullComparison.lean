import MindFormal.Chapters.Ch15.StoppedComparison
import MindFormal.Tools.ForcedCorridor
import MindFormal.Run.SupportRecords
import MindFormal.Run.CoupledEquations
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- TX1.10's full comparison error, including the held-comparison defect. -/
def transactionError (H L entering innovation mode comparison : ℝ) : ℝ :=
  2 * (entering + innovation + mode + comparison) * Real.exp (2 * L * H)

set_option maxHeartbeats 1000000 in
-- Elaborating the reflected full-state forcing needs additional reduction steps.
/-- A verified reference may integrate a held forcing. Its complete discrepancy
is kept in its reference driver, rather than deleting writers from the actual
mind. The local Lipschitz estimate and the mode budget are precisely the
source's finite-box conditions. This is a pathwise lemma, with no probability
or native certificate premise. -/
theorem complete_comparison_path (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (g : ℝ → MindState (Fin N) n T Λ) (hg : IntervalIntegrable g volume 0 H)
    (v : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : reflectedForcing H.coe_nonneg mindFloor g hg
      (y ⟨0, le_rfl, H.coe_nonneg⟩) v = y)
    {L entering innovation mode comparison clearance : ℝ}
    (hL : 0 ≤ L) (he : 0 ≤ entering) (hi : 0 ≤ innovation)
    (hm : 0 ≤ mode) (hc : 0 ≤ comparison)
    (hstart : ‖G.start.val - y ⟨0, le_rfl, H.coe_nonneg⟩‖ ≤ entering)
    (hdriver : ∀ r : HorizonTime H,
      (∀ s, s ≤ r → ‖G.state s - y s‖ < clearance) →
      ∀ s, s ≤ r → ‖(G.toFinite H).driver s - v s‖ ≤ innovation + comparison)
    (hmodes : IntervalIntegrable (fun s ↦
      ‖assembledDrift G.data ((G.toFinite H).coupledInput s)
        ((G.toFinite H).coupledMode s) (y.IccExtend H.coe_nonneg s) - g s‖) volume 0 H)
    (hmode : ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ),
      ‖assembledDrift G.data ((G.toFinite H).coupledInput s)
        ((G.toFinite H).coupledMode s) (y.IccExtend H.coe_nonneg s) - g s‖) ≤ mode)
    (hlip : ∀ t : HorizonTime H, ∀ x : MindState (Fin N) n T Λ,
      PhysicalMindState x → ‖x - y t‖ ≤ clearance →
      ‖assembledDrift G.data ((G.toFinite H).coupledInput t)
        ((G.toFinite H).coupledMode t) x -
        assembledDrift G.data ((G.toFinite H).coupledInput t)
          ((G.toFinite H).coupledMode t) (y t)‖ ≤ L * ‖x - y t‖)
    (hclose : transactionError H L entering innovation mode comparison < clearance) :
    ∀ t : HorizonTime H, ‖G.state t - y t‖ ≤
      transactionError H L entering innovation mode comparison ∧
      ‖G.state t - y t‖ < clearance := by
  let D := G.toFinite H
  let x := D.response D.coupledHistory
  let f := fun s ↦ assembledDrift D.data (D.coupledInput s) (D.coupledMode s)
    (x.IccExtend H.coe_nonneg s)
  let m := fun s ↦ ‖assembledDrift D.data (D.coupledInput s) (D.coupledMode s)
    (y.IccExtend H.coe_nonneg s) - g s‖
  obtain ⟨hx0,hphys,hf,hx⟩ := physical_response_spec D D.coupledHistory
  change IntervalIntegrable f volume 0 (H : ℝ) at hf
  change reflectedForcing H.coe_nonneg mindFloor f hf D.start.val D.driver = x at hx
  have hs (t : HorizonTime H) : G.state t = x t := by
    rw [physicalGlobal_state_eq G H t t.property]
    exact Set.IccExtend_val H.coe_nonneg x t
  let r := (transactionError H L entering innovation mode comparison + clearance) / 2
  have hr : r < clearance := by dsimp [r]; linarith
  have her : transactionError H L entering innovation mode comparison < r := by
    dsimp [r]; linarith
  have hlocal (t : HorizonTime H) (ht : ‖x t - y t‖ ≤ r) :
      ‖f t - g t‖ ≤ L * ‖x t - y t‖ + m t := by
    have h := hlip t (x t) (hphys t) (ht.trans hr.le)
    dsimp only [f, m]
    rw [show x.IccExtend H.coe_nonneg t = x t from Set.IccExtend_val H.coe_nonneg x t,
      show y.IccExtend H.coe_nonneg t = y t from Set.IccExtend_val H.coe_nonneg y t]
    let A := assembledDrift D.data (D.coupledInput t) (D.coupledMode t) (x t)
    let B := assembledDrift D.data (D.coupledInput t) (D.coupledMode t) (y t)
    change ‖A - g t‖ ≤ L * ‖x t - y t‖ + ‖B - g t‖
    change ‖A - B‖ ≤ L * ‖x t - y t‖ at h
    exact (norm_sub_le_norm_sub_add_norm_sub A B (g t)).trans (add_le_add h le_rfl)
  have h0 : ‖x ⟨0, le_rfl, H.coe_nonneg⟩ - y ⟨0, le_rfl, H.coe_nonneg⟩‖ <
      r := by
    rw [hx0]
    have hex : 1 ≤ Real.exp (2 * L * (H : ℝ)) := Real.one_le_exp (by positivity)
    have hb : entering ≤ transactionError H L entering innovation mode comparison := by
      unfold transactionError
      have hp := mul_le_mul_of_nonneg_left hex
        (show 0 ≤ 2 * (entering + innovation + mode + comparison) by positivity)
      nlinarith
    exact hstart.trans_lt (hb.trans_lt her)
  have h := reflectedForcing_corridor_closed H.coe_nonneg mindFloor f g hf hg
    D.start.val (y ⟨0, le_rfl, H.coe_nonneg⟩) D.driver v x y hx hy he (add_nonneg hi hc)
    hL hm hstart (by
      intro t ht s hst
      exact hdriver t (fun u hu ↦ by rw [hs u]; exact (ht u hu).trans_lt hr) s hst)
    m hmodes hmode hlocal h0
    (by simpa only [transactionError, add_assoc, add_left_comm, add_comm] using her)
  intro t
  rw [hs t]
  refine ⟨?_, (h t).2.trans hr⟩
  simpa only [transactionError, add_assoc, add_left_comm, add_comm] using (h t).1

end
end MindFormal.Transactions
