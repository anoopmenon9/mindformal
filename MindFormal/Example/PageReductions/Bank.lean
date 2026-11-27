import MindFormal.Example.PageReductions.FlatRun
import MindFormal.Example.PageBank
set_option linter.style.header false

/-! PAGE2 B1: the original scalar M=.01 family, with its original .2 pauses
and quiet native focus bar 2. All fifteen nontrace innovations remain positive. -/
namespace MindFormal.PageReductions.Bank
noncomputable section
open Set MeasureTheory PageBank
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}

def parameters (s : ℝ) (hs : 0 < s) : Flat.Parameters 3 where
  activity := ⟨100, 1, 1/10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  β := 99/100
  focus := 1/1000
  residue := 1/1000
  gain := 1/100
  rate := 1
  saturated := true
  κ := Flat.sumDelivery
  awareness := 1/5
  attention := 2
  action := 3/10
  outputs := fun _ ↦ true
  pause := fun _ ↦ 1/5
  noise := fun _ ↦ s
  source := id
  β_pos := by norm_num
  β_lt_one := by norm_num
  focus_pos := by norm_num
  gain_pos := by norm_num
  rate_pos := by norm_num
  awareness_nonneg := by norm_num
  pause_pos := by intro c; norm_num
  noise_pos := fun _ ↦ hs
  κ_nonnegative := Flat.sumDelivery_nonnegative

theorem admission (s : ℝ) (hs : 0 < s) : InstanceAdmission (Flat.mind (parameters s hs)) :=
  Flat.admission _

/-- The very same finite operand, copying and addressing program feeds this
old-corner mind; the world computes no Boolean gate. -/
def world (P : Program M n) (s : ℝ) (hs : 0 < s)
    (G : EquationGround Ω (Flat.Coord 3)) : ConstructedWorld (Flat.mind (parameters s hs)) G :=
  Flat.world (parameters s hs) G
    (menu ∘ (Fintype.equivFin (Mode n)).symm)
    (fun _ ↦ menu_nonnegative _) (select P) (select_measurable P)

def experimentWorld (_P : Program M n) (s : ℝ) (hs : 0 < s)
    (G : EquationGround Ω (Flat.Coord 3)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (W : ConstructedWorld (Flat.mind (parameters s hs)) G) :=
  Flat.experimentWorld (parameters s hs) G hG H W

def experiment (P : Program M n) (s : ℝ) (hs : 0 < s)
    (G : EquationGround Ω (Flat.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0) :=
  experimentWorld P s hs G hG H (world P s hs G)

end
end MindFormal.PageReductions.Bank
