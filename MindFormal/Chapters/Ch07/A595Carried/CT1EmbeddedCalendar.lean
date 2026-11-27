import MindFormal.Chapters.Ch07.A595Carried.CT1FiniteEmbedding
import MindFormal.Chapters.Ch07.A595Carried.CT1PreparedBank

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1.Embedded
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def block (S : Finset (Fin 6)) (hS : S.Nonempty) (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1)
    (d : ℝ) (hd : 0 < d) : TrainingBlock 6 :=
  ⟨level S a,level_bounded S ⟨ha.1.le,ha.2⟩,level_effective S hS ha.1,d,hd⟩

def acquisition : TrainingBlock 6 :=
  block parent (by simp [parent]) (1/5) (by norm_num) parentDose doses_positive.1

def shedding (d : ℝ) (hd : 0 < d) : TrainingBlock 6 :=
  block retained (by simp [retained]) (1/5) (by norm_num) d hd

def singleton (i : Fin 6) (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1)
    (d : ℝ) (hd : 0 < d) : TrainingBlock 6 := block {i} (by simp) a ha d hd

def childLow : TrainingBlock 6 :=
  block child (by simp [child]) (1/5) (by norm_num) lowDose doses_positive.2.1

def childIncrement : TrainingBlock 6 :=
  block child (by simp [child]) (1/5) (by norm_num) incrementDose doses_positive.2.2

/-- The lists are reverse chronological. They share the complete acquisition
and shedding prefix, and the stronger child extends the weaker child's
actual full-II history by one additional positive block. -/
def stages (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1)
    (d₀ : ℝ) (h₀ : 0 < d₀) (d₁ : ℝ) (h₁ : 0 < d₁) (d₂ : ℝ) (h₂ : 0 < d₂) :
    Fin 4 → List (TrainingBlock 6) :=
  let pa := [shedding d₀ h₀,acquisition]
  let cleared := singleton 4 a ha d₂ h₂ :: singleton 3 a ha d₁ h₁ :: pa
  ![[acquisition],pa,childLow :: cleared,childIncrement :: childLow :: cleared]

def idealStages : Fin 4 → Bank 6 := ![initial,afterShedding,low,high]

theorem stages_nonempty (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1)
    (d₀ : ℝ) (h₀ : 0 < d₀) (d₁ : ℝ) (h₁ : 0 < d₁) (d₂ : ℝ) (h₂ : 0 < d₂) (k : Fin 4) :
    stages a ha d₀ h₀ d₁ h₁ d₂ h₂ k ≠ [] := by
  fin_cases k <;> simp [stages]

theorem stages_banks (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1)
    (d₀ : ℝ) (h₀ : 0 < d₀) (d₁ : ℝ) (h₁ : 0 < d₁) (d₂ : ℝ) (h₂ : 0 < d₂) :
    (fun k ↦ idealBank (stages a ha d₀ h₀ d₁ h₁ d₂ h₂ k)) =
      ![initial,
        holdMap (level retained (1/5)) d₀ initial,
        holdMap (level child (1/5)) lowDose
          (holdMap (level {4} a) d₂ (holdMap (level {3} a) d₁
            (holdMap (level retained (1/5)) d₀ initial))),
        holdMap (level child (1/5)) incrementDose
          (holdMap (level child (1/5)) lowDose
            (holdMap (level {4} a) d₂ (holdMap (level {3} a) d₁
              (holdMap (level retained (1/5)) d₀ initial))))] := by
  rw [← parent_acquisition]
  funext k
  fin_cases k <;> rfl

/-- One finite positive singleton level and three finite positive durations
work simultaneously at every recorded stage. No limiting bank is installed
as a preparation endpoint. -/
theorem finite_stages {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ,∃ ha : a ∈ Ioc (0 : ℝ) 1,
    ∃ d₀ : ℝ,∃ h₀ : 0 < d₀,∃ d₁ : ℝ,∃ h₁ : 0 < d₁,∃ d₂ : ℝ,∃ h₂ : 0 < d₂,
      ∀ k i j,|idealBank (stages a ha d₀ h₀ d₁ h₁ d₂ h₂ k) i j-idealStages k i j| < ε := by
  obtain ⟨Z,hZ,hclose⟩ := Metric.mem_closure_iff.mp finite_word_dense ε hε
  obtain ⟨a,ha,d₀,h₀,d₁,h₁,d₂,h₂,rfl⟩ := hZ
  refine ⟨a,ha,d₀,h₀,d₁,h₁,d₂,h₂,?_⟩
  have hc (k : Fin 3) (i j : Fin 6) :
      |output (holdMap (level retained (1/5)) d₀ initial)
        (holdMap (level {4} a) d₂ (holdMap (level {3} a) d₁
          (holdMap (level retained (1/5)) d₀ initial))) k i j-
        (![afterShedding,low,high] : Fin 3 → Bank 6) k i j| < ε := by
    let Z := output (holdMap (level retained (1/5)) d₀ initial)
      (holdMap (level {4} a) d₂ (holdMap (level {3} a) d₁
        (holdMap (level retained (1/5)) d₀ initial)))
    let V : Fin 3 → Bank 6 := ![afterShedding,low,high]
    have h := (dist_le_pi_dist (Z k i) (V k i) j).trans
      ((dist_le_pi_dist (Z k) (V k) i).trans (dist_le_pi_dist Z V k))
    change |Z k i j-V k i j| < ε
    rw [← Real.dist_eq]
    exact h.trans_lt (by simpa only [dist_comm] using hclose)
  intro k i j
  have he := congrFun (stages_banks a ha d₀ h₀ d₁ h₁ d₂ h₂) k
  rw [he]
  fin_cases k
  · simpa [idealStages] using hε
  · simpa [output,idealStages] using hc 0 i j
  · simpa [output,idealStages] using hc 1 i j
  · simpa [output,idealStages] using hc 2 i j

end
end MindFormal.A595Carried.CT1.Embedded
