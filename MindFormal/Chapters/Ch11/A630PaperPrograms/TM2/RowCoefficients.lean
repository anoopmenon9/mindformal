import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.RowOperator

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Identification of CR0.4's pointwise coefficients on the admitted
native family. In particular the gain and drive are evaluated on the
whole current value bank, and the presence comes from the actual traces.
The joint stopped integral comparison remains an ordinary residual. -/
namespace MindFormal.A630TM2
open Logic.L82.Paper
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {N : ℕ}

theorem actual_computational_gain (P : Parameters N)
    (G : PhysicalGlobalData N 2 Unit Unit) (hdata : G.data=P.mind.drift) (t : ℝ) :
    1 ≤ actualGain G t ∧ actualGain G t<2 := by
  unfold actualGain
  rw [hdata]
  exact computational_gain_bounds P _ (fun _ _ ↦ abs_nonneg _)

theorem actual_computational_presence (P : Parameters N)
    (G : PhysicalGlobalData N 2 Unit Unit) (hdata : G.data=P.mind.drift)
    (t : ℝ) (j : Fin N) :
    0 ≤ actualPresence G j t ∧ actualPresence G j t<P.c := by
  unfold actualPresence
  rw [hdata]
  exact computational_presence_bounds P.c_pos _ ((G.realPath t).property.2 j)

/-- A bounded sensory coordinate and the actual Boolean focus are
sufficient; there is no hypothesis bounding any learned value. -/
theorem actual_computational_drive (P : Parameters N)
    (G : PhysicalGlobalData N 2 Unit Unit) (hdata : G.data=P.mind.drift)
    (hχ : P.χ ≤ 1/(1024*(N:ℝ))) (t : ℝ)
    (hu : ∀ i,G.input t i∈Icc (0:ℝ) 1) (i : Fin N) :
    G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i)∈
      Icc (0:ℝ) (5*N) := by
  have hN : (4:ℝ) ≤ N := by exact_mod_cast P.size
  have hn0 : (0:ℝ)<N := by linarith
  have hc := (le_div_iff₀ (by positivity : (0:ℝ)<1024*N)).mp hχ
  have hχb : P.χ ≤ 1/4096 := by nlinarith [P.χ_pos]
  have h := computational_drive_bounds N P.χ_pos.le (hu i).1
    (G.pulse_mem t i) (mindValue (G.state t) i)
  have hbase : sensoryGain N*G.input t i ≤ sensoryGain N := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu i).2
      (sensory_gain_positive N).le
  rw [hdata]
  change computationalDrive N P.χ _ _ _∈Icc (0:ℝ) (5*N)
  refine ⟨computational_drive_nonnegative N P.χ_pos.le (hu i).1 (G.pulse_mem t i) _,?_⟩
  unfold sensoryGain at hbase h
  linarith [h.2]

/-- These are all three pointwise hypotheses in the source's
whole-row comparison, on its actual provisional activity box. The row
itself is not replaced by an independent scalar writer. -/
theorem actual_row_coefficients (P : Parameters N)
    (G : PhysicalGlobalData N 2 Unit Unit) (hdata : G.data=P.mind.drift)
    (hχ : P.χ ≤ 1/(1024*(N:ℝ))) (hc : P.c ≤ activityRoom N/(16*N))
    (t : ℝ) (hu : ∀ i,G.input t i∈Icc (0:ℝ) 1)
    (hx : ∀ i,G.x t i∈Icc (activityRoom N) 2) (i j : Fin N) :
    |rowSource (actualGain G t) (G.x t i)
      (G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i))
      (fun k ↦ actualPresence G k t) j| ≤ 6*P.c*N ∧
    (∑ k,|rowEntry (actualGain G t) (G.x t i)
      (fun k ↦ actualPresence G k t) (G.x t) j k|)<3 ∧
    rowDecayRoom N<rowEntry (actualGain G t) (G.x t i)
      (fun k ↦ actualPresence G k t) (G.x t) j j-
      ∑ k∈Finset.univ.erase j,|rowEntry (actualGain G t) (G.x t i)
        (fun k ↦ actualPresence G k t) (G.x t) j k| := by
  have hN : (4:ℝ) ≤ N := by exact_mod_cast P.size
  have hm := (room_bounds hN).1.le
  have hM := actual_computational_gain P G hdata t
  have hM0 : 0 ≤ actualGain G t := by linarith [hM.1]
  have hp (k : Fin N) : actualPresence G k t∈Icc (0:ℝ) P.c :=
    ⟨(actual_computational_presence P G hdata t k).1,
      (actual_computational_presence P G hdata t k).2.le⟩
  have hx' (k : Fin N) : G.x t k∈Icc (0:ℝ) 2 :=
    ⟨hm.trans (hx k).1,(hx k).2⟩
  refine ⟨row_forcing_bound hN hM0 hM.2.le (hx' i)
    (actual_computational_drive P G hdata hχ t hu i) P.c_pos.le _ hp j,?_,?_⟩
  · exact row_absolute_sum_bound hN hM0 hM.2 (hx' i) P.c_pos.le hc _ _ hp hx' j
  · exact row_diagonal_clearance hN hM.1 (hx i).1 P.c_pos.le hc _ _ hp hx' j

end
end MindFormal.A630TM2
