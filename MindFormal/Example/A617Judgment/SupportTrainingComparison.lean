import MindFormal.Example.A617Judgment.SupportSlowPath
import MindFormal.Tools.A617Judgment.SupportExpandedFilters
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory Episodes Matrix
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d]

omit [NeZero d]

theorem option_world_measurable (world : ℝ → Fin d)
    (hm : ∀ i, MeasurableSet {t | world t=i}) (i : Port d) :
    MeasurableSet {t | optionPort (world t)=i} := by
  by_cases hi : i.val < d
  · let j : Fin d := ⟨i.val,hi⟩
    have he : i=optionPort j := Fin.ext rfl
    rw [he]
    simpa only [optionPort,Fin.castAdd_inj] using hm j
  · have he : {t | optionPort (world t)=i}=(∅ : Set ℝ) := by
      ext t
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      intro h
      have hv := congrArg Fin.val h
      change (world t).val=i.val at hv
      exact hi (hv ▸ (world t).isLt)
    rw [he]
    simp

namespace Parameters
variable (P : Parameters d) (D : Curriculum P)

def acquisitionDx (K X b : ℝ) : ℝ :=
  (P.activity.σ+(d+3)*((d+3)*K*X)+2*P.dp*D.Y0*(P.ε+P.Ls))/
    (D.U*P.ε-(d+3)*K*X)+2*b

def acquisitionLip (X : ℝ) : ℝ :=
  (P.slowParameters D).lip (d := d) X (2*P.dp*D.Y0)

def acquisitionDriftError (K V X b : ℝ) : ℝ :=
  (P.slowParameters D).discrepancy (d := d) P.Ls X (1-P.activity.g) K V D.Y0
    (P.acquisitionDx D K X b) (2*P.dp*D.Y0*(P.ε+P.Ls))

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld P.mind B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (P.experimentWorld B hB H W) ω

/-- S16 on the actual native training path. The sole affine-branch
condition concerns the deterministic comparison vector. -/
theorem training_drift_distance {T K V X b : ℝ}
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hX0 : 0 ≤ X) (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X) (hbar : X < P.attention)
    (hsat : (d + 3) * K * X < D.U * P.ε)
    (world : ℝ → Fin d) (hm : ∀ i, MeasurableSet {t | world t=i})
    (hin : ∀ s ∈ Icc 0 T, (G).input s = D.level (world s))
    (hW : ∀ s ∈ Icc 0 T, ∀ i j, |mindRelation ((G).state s) i j| ≤ K)
    (hnoise : ∀ s ∈ Icc 0 T, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b)
    (t : ℝ) (ht : t ∈ Icc 0 T) (yb : Slow d → ℝ)
    (hWb : ∀ i j, |yb (.inl (i, j))| ≤ K)
    (hvb : ∀ i k, |yb (.inr (i, k))| ≤ V)
    (hbranch : ∀ i, 0 ≤ yb (.inr (i, 0)) ∧ yb (.inr (i, 0)) ≤ P.Ls) :
    ‖slowDrift (G) t-
      ((P.slowParameters D).instantaneousForce D.reward (world t)
        (fun i ↦ baselineX P.activity.ν (1-P.activity.g) world i t)
        (fun i ↦ baselineR P.activity.ν P.rate (1-P.activity.g) world i t)-
       (P.slowParameters D).instantaneousCoefficient (world t)
        (fun i ↦ baselineX P.activity.ν (1-P.activity.g) world i t)
        (fun i ↦ baselineR P.activity.ν P.rate (1-P.activity.g) world i t) *ᵥ yb)‖ ≤
      P.acquisitionLip D X*‖slowState ((G).state t)-yb‖+
        P.acquisitionDriftError D K V X b := by
  have hdp := P.dp_pos
  have hY := D.Y0_pos
  have hε := P.ε_pos
  have hLs := P.Ls_pos
  have hσ := P.activity.σ_pos
  have hA : 0 ≤ 1-P.activity.g := sub_nonneg.mpr P.activity.g_lt_one.le
  have hdx : 0 ≤ P.acquisitionDx D K X b := by
    have hden : 0 < D.U*P.ε-(d+3)*K*X := sub_pos.mpr hsat
    unfold acquisitionDx
    positivity
  have hmfull := option_world_measurable world hm
  have hcaps := P.activity_trace_caps B hB H W ω hb hX hnoise
  have hp := P.quiet_pulse B hB H W ω hb hX hbar hnoise
  have he := P.baseline_errors B hB H W ω D hK hX0 hb hX hbar hsat world hmfull
    hin hW hnoise t ht
  let xb : Port d → ℝ := expand (fun i ↦ baselineX P.activity.ν (1-P.activity.g) world i t)
  let rb : Port d → ℝ := expand (fun i ↦ baselineR P.activity.ν P.rate (1-P.activity.g) world i t)
  have hxb (i : Port d) : |xb i| ≤ 1-P.activity.g := by
    have hh := baselineX_bounds P.activity.ν_pos hA ht.1
      (fun s ↦ optionPort (world s)) hmfull i
    have heq : baselineX P.activity.ν (1-P.activity.g)
      (fun s ↦ optionPort (world s)) i t=xb i := baselineX_expand _ _ world i t
    rw [heq] at hh
    rw [abs_of_nonneg hh.1]
    exact hh.2
  have hrb (i : Port d) : |rb i| ≤ 1-P.activity.g := by
    have hh := baselineR_bounds P.activity.ν_pos P.rate_pos hA ht.1
      (fun s ↦ optionPort (world s)) hmfull i
    have heq : baselineR P.activity.ν P.rate (1-P.activity.g)
      (fun s ↦ optionPort (world s)) i t=rb i := baselineR_expand _ _ _ world i t
    rw [heq] at hh
    rw [abs_of_nonneg hh.1]
    exact hh.2
  have hxd (i : Port d) : |mindActivity ((G).state t) i-xb i| ≤ P.acquisitionDx D K X b := by
    simpa only [xb,optionPort,baselineX_expand,acquisitionDx] using (he i).1
  have hrd (i : Port d) : |mindTrace ((G).state t) i ()-rb i| ≤ P.acquisitionDx D K X b := by
    simpa only [rb,optionPort,baselineR_expand,acquisitionDx] using (he i).2
  rw [P.native_slow_writer D (G) rfl t (world t) (hin t ht) (hp t ht),
    ← (P.slowParameters D).affineWriter_identity D.reward (world t)]
  exact (P.slowParameters D).writer_distance P.β_pos.le P.β_lt_one.le P.m_pos.le P.η_pos.le
    P.rate_pos.le P.τ_pos P.ε_pos.le D.U_pos.le P.Ls_pos.le hX0 hK hV D.Y0_pos.le hdx
    (by positivity) (fun k ↦ D.reward k (world t))
    (fun k ↦ by rw [abs_of_nonneg (D.reward_nonneg k (world t))]; exact D.reward_le k (world t))
    (D.level (world t)) (fun i ↦ D.U*requested (world t) i)
    (mindActivity ((G).state t)) (fun i ↦ mindTrace ((G).state t) i ()) xb rb
    (slowState ((G).state t)) yb
    (fun i ↦ (D.level_bounds (world t) i).1)
    (fun i ↦ (D.level_bounds (world t) i).2.1)
    (fun i ↦ (D.level_bounds (world t) i).2.2)
    (fun i ↦ by rw [abs_of_nonneg (hcaps t ht i).1.1]; exact (hcaps t ht i).1.2)
    (fun i ↦ by rw [abs_of_nonneg (hcaps t ht i).2.1]; exact (hcaps t ht i).2.2)
    hxb hrb hxd hrd hWb hvb hbranch

end Parameters
end
end MindFormal.A617Judgment.SupportLearning
