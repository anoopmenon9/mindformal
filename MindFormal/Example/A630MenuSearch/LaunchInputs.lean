import MindFormal.Example.A630MenuSearch.LaunchBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630MenuSearch.Launch
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def newInput (S : ℝ) := 1 / 100+(5 / 2)*S
def oldInput (R : ℝ) := 131 / 350+(1 / 10)*R
def nominal (s : State) (i : Fin 7) : ℝ :=
  if i.val < 5 then newInput (newTotal s) else oldInput (oldTotal s)
def denominator (S R : ℝ) := 1 / 10+5*newInput S+2*oldInput R

theorem nominal_row (s : State) (i : Fin 7) :
    input i + ∑ j, links i j * mindActivity s j = nominal s i := by
  fin_cases i <;> norm_num [input, links, nominal, newInput, oldInput, newTotal,
    oldTotal, Fin.sum_univ_succ] <;> ring

theorem nominal_pool (s : State) : pool (1 / 10) (nominal s) =
    denominator (newTotal s) (oldTotal s) := by
  norm_num [pool, nominal, denominator, Fin.sum_univ_succ]
  ring

theorem nominal_nonneg (s : State) (hx : ∀ i, 0 ≤ mindActivity s i) (i : Fin 7) :
    0 ≤ nominal s i := by
  have hS : 0 ≤ newTotal s := Finset.sum_nonneg fun _ _ ↦ hx _
  have hR : 0 ≤ oldTotal s := add_nonneg (hx 5) (hx 6)
  unfold nominal newInput oldInput
  split_ifs <;> positivity

variable {noise : ℝ} {two : Bool} (P : Path noise two)

theorem Path.input_error {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8) (i : Fin 7) :
    |P.G.J t i-nominal (P.G.state t) i| ≤ 1 / 10000000 := by
  have hs : |∑ j, (mindRelation (P.G.state t) i j-links i j)*
      mindActivity (P.G.state t) j| ≤ 7 / 100000000 := by
    calc
      _ ≤ ∑ j, |(mindRelation (P.G.state t) i j-links i j)*
          mindActivity (P.G.state t) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 7, (1 / 100000000 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (P.activity_bound ht j).1]
        exact (mul_le_mul_of_nonneg_right (P.relation_error ht i j)
          (P.activity_bound ht j).1).trans
          (mul_le_of_le_one_right (by norm_num) (P.activity_bound ht j).2)
      _ = _ := by norm_num
  have hp : |pulseSize*P.G.pulse t i| ≤ pulseSize := by
    rcases P.G.pulse_mem t i with h | h <;> norm_num at h <;>
      rw [h] <;> norm_num [pulseSize]
  have he : input i+pulseSize*P.G.pulse t i+
      ∑ j, mindRelation (P.G.state t) i j*mindActivity (P.G.state t) j-
        nominal (P.G.state t) i = pulseSize*P.G.pulse t i+
          ∑ j, (mindRelation (P.G.state t) i j-links i j)*mindActivity (P.G.state t) j := by
    rw [← nominal_row]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hraw := (abs_add_le _ _).trans (add_le_add hp hs)
  rw [← he] at hraw
  have hnon := nominal_nonneg (P.G.state t) (fun j ↦ (P.activity_bound ht j).1) i
  have hclip := abs_max_sub_max_le_abs
    (input i+pulseSize*P.G.pulse t i+
      ∑ j, mindRelation (P.G.state t) i j*mindActivity (P.G.state t) j)
    (nominal (P.G.state t) i) 0
  rw [max_eq_left hnon] at hclip
  have hJ : P.G.J t i = max (input i+pulseSize*P.G.pulse t i+
      ∑ j, mindRelation (P.G.state t) i j*mindActivity (P.G.state t) j) 0 := by
    unfold PhysicalGlobalData.J assembledInputs
    rw [P.data_eq, P.input_eq t ht]
    norm_num [mind, EquationInstance.drift, RationalMind.toInstance, data, pulseSize,
      rawInput, mindRelation, mindActivity, positivePartTransform, oneContentDriftData]
  rw [hJ]
  exact hclip.trans (hraw.trans (by norm_num [pulseSize]))

theorem Path.target_error {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8) (i : Fin 7) :
    |P.G.target i t-normalizedTarget (1 / 10) (1 / 20) (nominal (P.G.state t)) i| ≤
      1 / 100000 := by
  have h := normalizedTarget_lipschitz (σ := 1 / 10) (g := 1 / 20) (by norm_num)
    (P.G.J t) (nominal (P.G.state t)) (fun j ↦ P.G.data.transform.nonneg _)
    (nominal_nonneg (P.G.state t) (fun j ↦ (P.activity_bound ht j).1)) i
  have hs : ∑ j, |P.G.J t j-nominal (P.G.state t) j| ≤ 7 / 10000000 := by
    exact (Finset.sum_le_sum (fun j _ ↦ P.input_error ht j)).trans_eq (by norm_num)
  have hσ : P.G.data.activity.σ = 1 / 10 := by rw [P.data_eq]; exact (parameters noise).2.1
  have hg : P.G.data.activity.g = 1 / 20 := by rw [P.data_eq]; exact (parameters noise).2.2
  change |normalizedTarget P.G.data.activity.σ P.G.data.activity.g (P.G.J t) i - _| ≤ _
  rw [hσ, hg]
  norm_num at h
  linarith

end
end MindFormal.A630MenuSearch.Launch
