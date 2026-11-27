import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.RowArithmetic
import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.Preparation
import MindFormal.Run.NativeWriterKernel

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The particular complete CR0 incoming-row operator. Its forcing,
absolute row sum and diagonal clearance are calculated from the actual
moving gain, presence and drive. These are the pointwise estimates for
the source's continuing-row comparison; a full stopped comparison and
joint enclosure are not asserted by the pointwise bounds. -/
namespace MindFormal.A630TM2
open Logic.L82.Paper
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {N : ℕ}

def rowEntry (M receiver : ℝ) (p x : Fin N → ℝ) (j k : Fin N) : ℝ :=
  M*((if j=k then receiver/2 else 0)+p j*x k/2)

def rowSource (M receiver input : ℝ) (p : Fin N → ℝ) (j : Fin N) : ℝ :=
  M*p j*(input/2+receiver/2)

theorem row_entry_nonnegative {M receiver : ℝ} (hM : 0 ≤ M)
    (hr : 0 ≤ receiver) (p x : Fin N → ℝ)
    (hp : ∀ j,0 ≤ p j) (hx : ∀ k,0 ≤ x k) (j k : Fin N) :
    0 ≤ rowEntry M receiver p x j k := by
  unfold rowEntry
  apply mul_nonneg hM
  apply add_nonneg
  · split_ifs
    · exact div_nonneg hr (by norm_num)
    · exact le_rfl
  · exact div_nonneg (mul_nonneg (hp j) (hx k)) (by norm_num)

theorem row_entry_sum (M receiver : ℝ) (p x : Fin N → ℝ) (j : Fin N) :
    (∑ k,rowEntry M receiver p x j k)=M*(receiver/2+p j*(∑ k,x k)/2) := by
  have he (k : Fin N) : rowEntry M receiver p x j k=
      (if j=k then M*receiver/2 else 0)+(M*p j/2)*x k := by
    unfold rowEntry
    split_ifs <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← Finset.mul_sum]
  ring

theorem full_row_drift_algebra (M receiver input : ℝ)
    (p x w : Fin N → ℝ) (j : Fin N) :
    M*writerFactor (1/2) (p j) receiver (input-∑ k,w k*x k) (w j)=
      rowSource M receiver input p j-∑ k,rowEntry M receiver p x j k*w k := by
  have he (k : Fin N) : rowEntry M receiver p x j k*w k=
      (if j=k then M*receiver/2*w j else 0)+M*p j/2*(w k*x k) := by
    unfold rowEntry
    split_ifs with h
    · subst k
      ring
    · ring
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← Finset.mul_sum]
  unfold rowSource writerFactor
  ring

theorem bounded_activity_sum (x : Fin N → ℝ) (hx : ∀ k,x k ≤ 2) :
    (∑ k,x k) ≤ 2*(N:ℝ) := by
  calc
    _ ≤ ∑ _k : Fin N,(2:ℝ) := Finset.sum_le_sum fun k _ ↦ hx k
    _ = _ := by simp; ring

/-- The complete source operator is below three in the maximum norm.
The sum includes its diagonal and every prediction column. -/
theorem row_absolute_sum_bound {M receiver c : ℝ} (hN : (4:ℝ) ≤ N)
    (hM : 0 ≤ M) (hMu : M<2) (hr : receiver∈Icc (0:ℝ) 2)
    (hc : 0 ≤ c) (hcu : c ≤ activityRoom N/(16*N))
    (p x : Fin N → ℝ) (hp : ∀ j,p j∈Icc (0:ℝ) c)
    (hx : ∀ k,x k∈Icc (0:ℝ) 2) (j : Fin N) :
    (∑ k,|rowEntry M receiver p x j k|)<3 := by
  have hm := room_bounds hN
  have hn0 : (0:ℝ)<N := by linarith
  have hcN : c*N ≤ activityRoom N/16 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<16*N)).mp hcu
    linarith
  have hs := bounded_activity_sum x (fun k ↦ (hx k).2)
  have hs0 : 0 ≤ ∑ k,x k := Finset.sum_nonneg fun k _ ↦ (hx k).1
  have hprod := mul_le_mul (hp j).2 hs hs0 hc
  have hsum : receiver/2+p j*(∑ k,x k)/2<3/2 := by
    nlinarith [hr.2,hm.2]
  have hsum0 : 0 ≤ receiver/2+p j*(∑ k,x k)/2 :=
    add_nonneg (div_nonneg hr.1 (by norm_num))
      (div_nonneg (mul_nonneg (hp j).1 hs0) (by norm_num))
  have habs : (∑ k,|rowEntry M receiver p x j k|)=
      M*(receiver/2+p j*(∑ k,x k)/2) := by
    simp_rw [abs_of_nonneg (row_entry_nonnegative hM hr.1 p x
      (fun k ↦ (hp k).1) (fun k ↦ (hx k).1) j _)]
    exact row_entry_sum M receiver p x j
  rw [habs]
  nlinarith [mul_nonneg (sub_nonneg.mpr hMu.le) hsum0]

theorem row_forcing_bound {M receiver input c : ℝ} (hN : (4:ℝ) ≤ N)
    (hM : 0 ≤ M) (hMu : M ≤ 2) (hr : receiver∈Icc (0:ℝ) 2)
    (he : input∈Icc (0:ℝ) (5*N)) (hc : 0 ≤ c)
    (p : Fin N → ℝ) (hp : ∀ j,p j∈Icc (0:ℝ) c) (j : Fin N) :
    |rowSource M receiver input p j| ≤ 6*c*N := by
  have hp0 := (hp j).1
  have hpc := (hp j).2
  have hbody : 0 ≤ input/2+receiver/2 := by linarith [he.1,hr.1]
  have hbodyu : input/2+receiver/2 ≤ 3*N := by linarith [he.2,hr.2]
  have hMp : M*p j ≤ 2*c := mul_le_mul hMu hpc hp0 (by norm_num)
  have h := mul_le_mul hMp hbodyu hbody (by positivity : 0 ≤ 2*c)
  unfold rowSource
  rw [abs_of_nonneg (by positivity)]
  nlinarith

/-- The diagonal clearance keeps the live gain. Dropping its positive
factor is justified only after the complete coupling budget is paid. -/
theorem row_diagonal_clearance {M receiver c : ℝ} (hN : (4:ℝ) ≤ N)
    (hM : 1 ≤ M) (hr : activityRoom N ≤ receiver)
    (hc : 0 ≤ c) (hcu : c ≤ activityRoom N/(16*N))
    (p x : Fin N → ℝ) (hp : ∀ j,p j∈Icc (0:ℝ) c)
    (hx : ∀ k,x k∈Icc (0:ℝ) 2) (j : Fin N) :
    rowDecayRoom N<rowEntry M receiver p x j j-
      ∑ k∈Finset.univ.erase j,|rowEntry M receiver p x j k| := by
  have hM0 : 0 ≤ M := by linarith
  have hgap := moving_gain_diagonal_margin hN hcu hr hM
  have hs : (∑ k∈Finset.univ.erase j,x k) ≤ 2*N := by
    calc
      _ ≤ ∑ k : Fin N,x k := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun k _ _ ↦ (hx k).1)
      _ ≤ _ := bounded_activity_sum x (fun k ↦ (hx k).2)
  have hs0 : 0 ≤ ∑ k∈Finset.univ.erase j,x k :=
    Finset.sum_nonneg fun k _ ↦ (hx k).1
  have hprod := mul_le_mul (hp j).2 hs hs0 hc
  have he : (∑ k∈Finset.univ.erase j,|rowEntry M receiver p x j k|)=
      M*p j/2*(∑ k∈Finset.univ.erase j,x k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hne : j≠k := (Finset.ne_of_mem_erase hk).symm
    unfold rowEntry
    rw [ite_eq_right hne,zero_add,abs_of_nonneg
      (mul_nonneg hM0 (div_nonneg (mul_nonneg (hp j).1 (hx k).1) (by norm_num)))]
    ring
  rw [he]
  have hcouple : M*p j/2*(∑ k∈Finset.univ.erase j,x k) ≤ M*c*N := by
    nlinarith [mul_le_mul_of_nonneg_left hprod hM0]
  have hdiag : M*(receiver/2) ≤ rowEntry M receiver p x j j := by
    simp only [rowEntry,ite_true]
    nlinarith [mul_nonneg hM0 (mul_nonneg (hp j).1 (hx j).1)]
  nlinarith

/-- Identification with the existing actual full drift. There is no
held drive, value, focus or gain in the arrays evaluated here. -/
theorem actual_full_row_operator (P : Parameters N)
    (G : PhysicalGlobalData N 2 Unit Unit) (hdata : G.data=P.mind.drift)
    (i j : Fin N) (t : ℝ) :
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))=
      rowSource (actualGain G t) (G.x t i)
        (G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i))
        (fun k ↦ actualPresence G k t) j-
      ∑ k,rowEntry (actualGain G t) (G.x t i)
        (fun k ↦ actualPresence G k t) (G.x t) j k*G.W t i k := by
  rw [actual_writer_drift]
  have hb : G.data.β=1/2 := by rw [hdata]; rfl
  rw [hb]
  simpa only [actualError,PhysicalGlobalData.x,PhysicalGlobalData.W] using
    full_row_drift_algebra (actualGain G t) (G.x t i)
      (G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i))
      (fun k ↦ actualPresence G k t) (G.x t) (G.W t i) j

end
end MindFormal.A630TM2
