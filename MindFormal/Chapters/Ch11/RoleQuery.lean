import MindFormal.Chapters.Ch11.RoleDoses
import MindFormal.Run.RestartedActivity
set_option linter.style.header false

/-! PG1.10: the query continues the same moving run, with restarted innovations. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory PageFamily Filter Topology
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)

local notation "E" => experimentWorld P B hB H W
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

/-- PG1.10's change bound also applies to a copy window beginning at a
native request time. All caps are local auxiliary bounds, discharged by
the acquisition and query closure in the read/copy certificate. -/
theorem role_query_window_change (hsat : P.saturated = false)
    {a t X Q bx bw : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hbx : 0 ≤ bx)
    (hX : 1 - P.activity.g + 2 * bx ≤ X)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) t, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hcap : ∀ s ∈ Ioc a t, ∀ i j, |mindRelation ((G).state s) i j| ≤ Q)
    (hinput : ∀ s ∈ Ioc a t, ∀ i, (G).input s i ≤ P.activity.σ + P.a)
    (hWnoise : ∀ i j, |(G).driver t.toNNReal (.inl (i, j)) -
      (G).driver a.toNNReal (.inl (i, j))| ≤ bw) :
    ∀ i j, |mindRelation ((G).state t) i j - mindRelation ((G).state a) i j| ≤
      roleQueryChange P X Q (t - a) bw := by
  have hcaps := role_activity_trace_caps P B hB H W ω hbx hX hnoise
  intro i j
  have hh := (G).coord_bound_from (.inl (i, j)) rfl ha hat
    (K := roleQueryRate P X Q) (by
      intro s hs
      have hs' : s ∈ Ioc a t := ⟨hs.1, hs.2.le⟩
      have hs0 : s ∈ Icc (0 : ℝ) t := ⟨ha.trans hs.1.le, hs.2.le⟩
      exact role_query_drift_bound P hsat ((G).state s) ((G).input s) ((G).pulse s)
        ((G).realPath s).property (fun k ↦ (hcaps s hs0 k).1.2)
        (fun k ↦ (hcaps s hs0 k).2.2) (hcap s hs')
        (fun k ↦ ⟨(G).input_nonneg s k, hinput s hs' k⟩) ((G).pulse_mem s) i j)
  exact hh.trans (add_le_add le_rfl (hWnoise i j))

/-- PG1.10's continuation lemma. Its entering relation bound is discharged
by PG1.7 in the certificate; the activity and trace caps are derived from the
original zero-start run and global activity innovations. Query and copy inputs
both satisfy the same received-input ceiling, including after native acts. -/
theorem role_query_cap (a h : ℝ≥0) (hsat : P.saturated = false)
    {X Kw Q bx bw : ℝ} (hQ : 0 ≤ Q) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hX : 1 - P.activity.g + 2 * bx ≤ X)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) (a + h : ℝ≥0), ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hWnoise : ∀ s ∈ Icc (a : ℝ) (a + h : ℝ≥0), ∀ i j,
      |(G).driver s.toNNReal (.inl (i, j)) - (G).driver a (.inl (i, j))| ≤ bw)
    (hinput : ∀ s ∈ Ioc (a : ℝ) (a + h : ℝ≥0), ∀ i, (G).input s i ≤ P.activity.σ + P.a)
    (hstart : ∀ i j, |mindRelation ((G).state a) i j| ≤ Kw)
    (hclose : Kw + roleQueryChange P X Q h bw < Q) :
    ∀ s ∈ Icc (a : ℝ) (a + h : ℝ≥0), ∀ i j,
      |mindRelation ((G).state s) i j| < Q ∧
      |mindRelation ((G).state s) i j-mindRelation ((G).state a) i j| ≤
        roleQueryChange P X Q (s-a) bw := by
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hrate := roleQueryRate_nonneg P hX0 hQ
  have hJ0 : 0 ≤ roleQueryChange P X Q h bw := by unfold roleQueryChange; positivity
  have hKwQ : Kw < Q := by linarith
  have hcaps := role_activity_trace_caps P B hB H W ω hbx hX hnoise
  have hinc {t : ℝ≥0} (ht : t ≤ h)
      (hc : ∀ r ≤ t, ∀ c : Fin N × Fin N,
        |mindRelation ((G).state (a+r : ℝ≥0)) c.1 c.2| ≤ Q) (i j : Fin N) :
      |mindRelation ((G).state (a+t : ℝ≥0)) i j-mindRelation ((G).state a) i j| ≤
        roleQueryChange P X Q t bw := by
    have hg := (G).coord_bound_from (.inl (i, j)) rfl a.coe_nonneg
      (show (a : ℝ) ≤ (a+t : ℝ≥0) by
        simp only [NNReal.coe_add]; exact le_add_of_nonneg_right t.coe_nonneg)
      (K := roleQueryRate P X Q) (fun r hr ↦ by
        have hr0 : 0 ≤ r := a.coe_nonneg.trans hr.1.le
        have hrH : r ≤ (a + h : ℝ≥0) := hr.2.le.trans (by
          exact_mod_cast (show a+t ≤ a + h from add_le_add le_rfl ht))
        have hrt : r-a ≤ t := by
          have hh : r ≤ (a : ℝ)+t := by simpa only [NNReal.coe_add] using hr.2.le
          linarith
        have hc' (k l : Fin N) : |mindRelation ((G).state r) k l| ≤ Q := by
          have hh := hc (r-a).toNNReal (Real.toNNReal_le_iff_le_coe.mpr hrt) (k, l)
          simpa only [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hr.1.le),
            add_sub_cancel] using hh
        exact role_query_drift_bound P hsat ((G).state r) ((G).input r) ((G).pulse r)
          ((G).realPath r).property (fun k ↦ (hcaps r ⟨hr0, hrH⟩ k).1.2)
          (fun k ↦ (hcaps r ⟨hr0, hrH⟩ k).2.2) hc'
          (fun k ↦ ⟨(G).input_nonneg r k, hinput r ⟨hr.1, hrH⟩ k⟩) ((G).pulse_mem r) i j)
    have hn := hWnoise (a+t : ℝ≥0)
      ⟨by simp only [NNReal.coe_add]; exact le_add_of_nonneg_right t.coe_nonneg,
        by exact_mod_cast (show a+t ≤ a + h from add_le_add le_rfl ht)⟩ i j
    simp only [Real.toNNReal_coe] at hg hn
    simpa only [mindRelation, Real.toNNReal_coe, NNReal.coe_add, add_sub_cancel_left,
      roleQueryChange] using hg.trans (add_le_add le_rfl hn)
  have hstrict : ∀ t ≤ h,
      (∀ r ≤ t, ∀ c : Fin N × Fin N,
        |mindRelation ((G).state (a+r : ℝ≥0)) c.1 c.2| ≤ Q) →
      ∀ r ≤ t, ∀ c : Fin N × Fin N,
        |mindRelation ((G).state (a+r : ℝ≥0)) c.1 c.2| < Q := by
    intro t ht hc r hr c
    have hi := hinc (hr.trans ht) (fun s hs ↦ hc s (hs.trans hr)) c.1 c.2
    have hj : roleQueryChange P X Q r bw ≤ roleQueryChange P X Q h bw := by
      unfold roleQueryChange
      gcongr
      exact_mod_cast hr.trans ht
    have he := abs_sub_le (mindRelation ((G).state (a+r : ℝ≥0)) c.1 c.2)
      (mindRelation ((G).state a) c.1 c.2) 0
    simp only [sub_zero] at he
    exact (he.trans (add_le_add (hi.trans hj) (hstart c.1 c.2))).trans_lt (by linarith)
  have hcap := continuous_prefix_barrier
    (fun t (c : Fin N × Fin N) ↦ |mindRelation ((G).state (a+t : ℝ≥0)) c.1 c.2|)
    (fun _ ↦ Q) (fun c ↦ by
      change Continuous fun t : ℝ≥0 ↦ |(G).state (a+t : ℝ≥0) (.inl (c.1, c.2))|
      fun_prop)
    (fun c ↦ by simpa only [add_zero] using (hstart c.1 c.2).trans hKwQ.le) hstrict
  intro s hs i j
  have ht : (s-a).toNNReal ≤ h := Real.toNNReal_le_iff_le_coe.mpr (by
    have hh := hs.2
    simp only [NNReal.coe_add] at hh
    linarith)
  have he : ((a+(s-a).toNNReal : ℝ≥0) : ℝ) = s := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hs.1)]
    ring
  refine ⟨by simpa only [he] using hcap (s-a).toNNReal ht (i, j), ?_⟩
  have hi := hinc ht (fun r hr c ↦ (hcap r (hr.trans ht) c).le) i j
  simpa only [he, Real.coe_toNNReal _ (sub_nonneg.mpr hs.1)] using hi

end
end MindFormal.Page
