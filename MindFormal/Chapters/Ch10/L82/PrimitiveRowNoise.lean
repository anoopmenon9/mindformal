import MindFormal.Chapters.Ch10.L82.PrimitiveNoiseEvent

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The exact source row equation after subtracting cumulative noise.
The complete operator acts on every column of that same actual row.
Its noise forcing is charged with the operator bound, before any
differential maximum comparison. Closing that comparison and the joint
activity/row stop remains necessary for the repeating native program. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {N : ℕ}

def compensatedRow (G : PhysicalGlobalData N 2 Unit Unit)
    (i : Fin N) (t : ℝ) (j : Fin N) : ℝ :=
  G.W t i j-G.driver t.toNNReal (.inl (i,j))

def rowNoiseForcing (G : PhysicalGlobalData N 2 Unit Unit)
    (i : Fin N) (t : ℝ) (j : Fin N) : ℝ :=
  ∑ k,rowEntry (actualGain G t) (G.x t i)
    (fun k ↦ actualPresence G k t) (G.x t) j k*G.driver t.toNNReal (.inl (i,k))

/-- The actual signed-coordinate equation is subtracted on the same
continuing interval. This is not a restarted stochastic differential
equation or an asserted future-dependent stochastic-integral kernel. -/
theorem compensated_row_increment (P : ComputationalParameters N)
    (G : PhysicalGlobalData N 2 Unit Unit) (hdata : G.data=P.mind.drift)
    (i j : Fin N) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    compensatedRow G i t j-compensatedRow G i a j=
      ∫ s in a..t,
        rowSource (actualGain G s) (G.x s i)
          (G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i))
          (fun k ↦ actualPresence G k s) j-
        (∑ k,rowEntry (actualGain G s) (G.x s i)
          (fun k ↦ actualPresence G k s) (G.x s) j k*compensatedRow G i s k)-
        rowNoiseForcing G i s j := by
  have he := physicalGlobal_increment G (.inl (i,j)) rfl ha hat
  change G.W t i j-G.W a i j=_ at he
  have hi : (∫ s in a..t,assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
      (.inl (i,j)))=
      ∫ s in a..t,
        rowSource (actualGain G s) (G.x s i)
          (G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i))
          (fun k ↦ actualPresence G k s) j-
        (∑ k,rowEntry (actualGain G s) (G.x s i)
          (fun k ↦ actualPresence G k s) (G.x s) j k*compensatedRow G i s k)-
        rowNoiseForcing G i s j := by
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [actual_full_row_operator P G hdata]
    simp only [compensatedRow,rowNoiseForcing,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [hi] at he
  dsimp only [compensatedRow] at he ⊢
  linarith

/-- A bound on the cumulative innovation becomes a forcing bill for
the full operator. The diagonal is included in the charged row sum. -/
theorem row_noise_forcing_bound (G : PhysicalGlobalData N 2 Unit Unit)
    (i j : Fin N) (t : ℝ) {b : ℝ} (hb : 0<b)
    (hrow : (∑ k,|rowEntry (actualGain G t) (G.x t i)
      (fun k ↦ actualPresence G k t) (G.x t) j k|)<3)
    (hnoise : ∀ k,|G.driver t.toNNReal (.inl (i,k))| ≤ b) :
    |rowNoiseForcing G i t j|<3*b := by
  unfold rowNoiseForcing
  calc
    _ ≤ ∑ k,|rowEntry (actualGain G t) (G.x t i)
        (fun k ↦ actualPresence G k t) (G.x t) j k*
          G.driver t.toNNReal (.inl (i,k))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k,|rowEntry (actualGain G t) (G.x t i)
        (fun k ↦ actualPresence G k t) (G.x t) j k| * b := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hnoise k) (abs_nonneg _)
    _ = (∑ k,|rowEntry (actualGain G t) (G.x t i)
        (fun k ↦ actualPresence G k t) (G.x t) j k|) * b := (Finset.sum_mul _ _ _).symm
    _ < 3*b := mul_lt_mul_of_pos_right hrow hb

/-- Source forcing and the complete cumulative-noise correction have
exactly the combined bill used by the row-envelope arithmetic. This
pointwise result leaves the integral comparison explicit as unfinished. -/
theorem compensated_forcing_bill (G : PhysicalGlobalData N 2 Unit Unit)
    (i j : Fin N) (t source c b : ℝ) (hb : 0<b)
    (hsource : |source| ≤ 6*c*N)
    (hrow : (∑ k,|rowEntry (actualGain G t) (G.x t i)
      (fun k ↦ actualPresence G k t) (G.x t) j k|)<3)
    (hnoise : ∀ k,|G.driver t.toNNReal (.inl (i,k))| ≤ b) :
    |source-rowNoiseForcing G i t j|<6*c*N+3*b := by
  have h := row_noise_forcing_bound G i j t hb hrow hnoise
  exact (abs_sub _ _).trans_lt (add_lt_add_of_le_of_lt hsource h)

end
end MindFormal.Logic.L82.Paper
