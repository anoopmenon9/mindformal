import MindFormal.Chapters.Ch07.FinitePracticePower
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Group median of already-scored data from the two central individuals'
finite-component calibrations. Odd groups repeat their single central rank. -/
namespace MindFormal.PracticeMedian
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def central (K : ℕ) (hK : 0 < K) (q : Fin 2) : Fin K :=
  ⟨if q=0 then (K-1)/2 else K/2,by
    split_ifs
    · exact (Nat.div_le_self _ _).trans_lt (by omega)
    · exact Nat.div_lt_self hK (by norm_num)⟩

def median {K : ℕ} (hK : 0 < K) (score : Fin K → ℝ) : ℝ :=
  (score (central K hK 0)+score (central K hK 1))/2

theorem power {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {K : ℕ} (hK : 0 < K) (value : Fin K → ℝ → ℝ) (F : ℝ → ℝ) (branch : Set ℝ)
    (cell : Fin 2 → ℝ → L) (hcell : ∀ q, Measurable (cell q)) (rate : Fin 2 → L → ℝ)
    {p b h R nu A wmax base Lip : ℝ} (hp : 0 < p) (hb : 0 < b) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hn : 0 < nu) (hA : 0 < A) (hLip : 0 ≤ Lip)
    (score : ∀ x ∈ branch, ∀ y ∈ branch, |F x-F y| ≤ Lip*|x-y|)
    (in_branch : ∀ q N, N ∈ Icc (6:ℝ) 60 → value (central K hK q) N ∈ branch)
    (curve_branch : ∀ N ∈ Icc (6:ℝ) 60, base+A*(b/(b+N))^p ∈ branch)
    (hrate : ∀ q j, 0 ≤ rate q j)
    (midpoint : ∀ q r, 0 < r → r < R → |rate q (cell q r)-r| ≤ h/2)
    (tail : ∀ q r, R ≤ r → rate q (cell q r)=R)
    (hmax : ∀ q j, FinitePracticePower.binWeight p b (cell q) j ≤ wmax) (hamp : nu*A*wmax < 1)
    (calibrate : ∀ q N, N ∈ Icc (6:ℝ) 60 → value (central K hK q) N=
      base+FinitePracticePower.deficit nu A (FinitePracticePower.binWeight p b (cell q)) (rate q) N)
    (ordered : ∀ N ∈ Icc (6:ℝ) 60, Monotone (fun j ↦ F (value j N))) :
    ∀ N ∈ Icc (6:ℝ) 60, Monotone (fun j ↦ F (value j N)) ∧
      |median hK (fun j ↦ F (value j N))-F (base+A*(b/(b+N))^p)| ≤
        Lip*(A*(30*h+Real.exp (-6*R))+
          max (FinitePracticePower.logBill nu A wmax (FinitePracticePower.binWeight p b (cell 0)))
              (FinitePracticePower.logBill nu A wmax (FinitePracticePower.binWeight p b (cell 1)))) := by
  intro N hN
  have band q := ((FinitePracticePower.power (cell q) (hcell q) (rate q) hp hb hh hR hn hA
    (hrate q) (midpoint q) (tail q) (hmax q) hamp).2.2 N hN)
  have both q : |value (central K hK q) N-(base+A*(b/(b+N))^p)| ≤
      A*(30*h+Real.exp (-6*R))+
        max (FinitePracticePower.logBill nu A wmax (FinitePracticePower.binWeight p b (cell 0)))
            (FinitePracticePower.logBill nu A wmax (FinitePracticePower.binWeight p b (cell 1))) := by
    rw [calibrate q N hN]
    rw [show base+FinitePracticePower.deficit nu A (FinitePracticePower.binWeight p b (cell q)) (rate q) N-
        (base+A*(b/(b+N))^p)=
        FinitePracticePower.deficit nu A (FinitePracticePower.binWeight p b (cell q)) (rate q) N-
          A*(b/(b+N))^p by ring]
    apply (band q).trans
    apply add_le_add_right
    fin_cases q
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact ⟨ordered N hN,FinitePracticePower.central_scores (fun j ↦ value j N)
    (central K hK 0) (central K hK 1) F branch hLip score
    (in_branch 0 N hN) (in_branch 1 N hN) (curve_branch N hN) (both 0) (both 1)⟩

end
end MindFormal.PracticeMedian
