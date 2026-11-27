import MindFormal.Chapters.Ch07.A595Carried.CT1NoLoss
import MindFormal.Chapters.Ch07.A595Carried.CT1Subthreshold

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set
open scoped BigOperators

variable {N M K : ℕ}

def liftStart (E : Fin N ≃ Fin M ⊕ Fin K) (z : Fin M → ℝ) : Fin N → ℝ :=
  fun i ↦ match E i with | .inl j => z j | .inr _ => 0

/-- Recruitment and every outside rejection hold on the same reference
path and on its whole retained tail. All receivers share one full pool. -/
theorem recruiting_probe (E : Fin N ≃ Fin M ⊕ Fin K) {w : ℝ} (hw : 0 ≤ w)
    (V : Bank K) (z : Fin M → ℝ) (hz : ∀ i,z i ∈ Icc 0 1)
    (hrec : Embedded.Recruitment w z) :
    ∃ x : Fin N → ℝ → ℝ,FrozenSolution (blockBank E w V) x ∧
      (∀ i,x i 0=liftStart E z i) ∧
      (∀ i t,0 ≤ t → x i t ∈ Icc 0 1) ∧
      (∀ i j,E i=.inr j → ∀ t,x i t=0) ∧
      ∃ δ : ℝ,0 < δ ∧ ∃ T : ℝ,1 ≤ T ∧
        ∀ t : ℝ,T ≤ t → ∀ i j,E i=.inl j → 1/50+δ < x i t := by
  obtain ⟨x,hx,hx₀,δ,hδ,T,hT,hhold⟩ := hrec
  let y := liftGroup E x
  have hy := liftGroup_solution E hw V hx (fun j ↦ (hx₀ j).symm ▸ (hz j).1)
  have hy₀ (i : Fin N) : y i 0=liftStart E z i := by
    cases hi : E i <;> simp only [y,liftGroup,liftStart,hi,hx₀]
  have hunit (i : Fin N) : y i 0 ≤ 1 := by
    rw [hy₀]
    cases hi : E i
    · simpa only [liftStart,hi] using (hz _).2
    · simp only [liftStart,hi]; exact zero_le_one
  refine ⟨y,hy,hy₀,fun i t ht ↦ hy.unit hunit i ht,?_,δ,hδ,T,hT,?_⟩
  · intro i j hi t
    simp only [y,liftGroup,hi]
  · intro t ht i j hi
    simpa only [y,liftGroup,hi] using hhold t ht j

/-- A probe without a required positive verdict is still a fully solved
normalized activity comparison, not a freely chosen constant path. -/
theorem group_probe (E : Fin N ≃ Fin M ⊕ Fin K) {w : ℝ} (hM : 0 < M) (hw : 0 ≤ w)
    (V : Bank K) (z : Fin M → ℝ) (hz : ∀ i,z i ∈ Icc 0 1) :
    ∃ x : Fin N → ℝ → ℝ,FrozenSolution (blockBank E w V) x ∧
      (∀ i,x i 0=liftStart E z i) ∧
      (∀ i t,0 ≤ t → x i t ∈ Icc 0 1) ∧
      (∀ i j,E i=.inr j → ∀ t,x i t=0) := by
  obtain ⟨x,hx,hx₀⟩ := sym_system_exists (ν := 1) (I := 0) (Hx := 17/1000)
    (g := 1/10) (by norm_num) hM (by norm_num) hw (by norm_num) z (fun i ↦ (hz i).1)
  let y := liftGroup E x
  have hy := liftGroup_solution E hw V hx (fun j ↦ (hx₀ j).symm ▸ (hz j).1)
  have hy₀ (i : Fin N) : y i 0=liftStart E z i := by
    cases hi : E i <;> simp only [y,liftGroup,liftStart,hi,hx₀]
  have hunit (i : Fin N) : y i 0 ≤ 1 := by
    rw [hy₀]
    cases hi : E i
    · simpa only [liftStart,hi] using (hz _).2
    · simp only [liftStart,hi]; exact zero_le_one
  refine ⟨y,hy,hy₀,fun i t ht ↦ hy.unit hunit i ht,?_⟩
  intro i j hi t
  simp only [y,liftGroup,hi]

end
end MindFormal.A595Carried.CT1
