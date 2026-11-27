import MindFormal.Example.PageOrderArithmetic
set_option linter.style.header false

/-! The reverse query retains the role's self-link as a small feedback term. -/
namespace MindFormal.PageOrder
noncomputable section
open Set PageFamily
local notation "P" => parameters

theorem reverse_target_upper (z : MindState (Fin 2) 2 Unit Unit) (u q : Fin 2 → ℝ)
    {δ Y : ℝ} (hδ : 0 ≤ δ) (hz : PhysicalMindState z)
    (hx : mindActivity z 0 ≤ 1) (hy : mindActivity z 1 ≤ Y)
    (hr : mindTrace z 1 () ≤ 1)
    (hw : |mindRelation z 1 0| ≤ δ) (hself : |mindRelation z 1 1| ≤ queryCap)
    (hu : 0 ≤ u) (hu1 : u 1 ≤ (P).a) (hq : q 1 ∈ ({0,1} : Set ℝ)) :
    normalizedTarget (P).activity.σ (P).activity.g
      (assembledInputs (canonicalPresenceData (mind P).drift) u q z) 1 ≤
        queryCap * Y + δ + 5 * (P).a := by
  have hY : 0 ≤ Y := (hz.1 1).trans hy
  have hc := mul_le_mul (abs_le.mp hw).2 hx (hz.1 0) hδ
  have hs := mul_le_mul (abs_le.mp hself).2 hy (hz.1 1)
    (by norm_num [queryCap] : 0 ≤ queryCap)
  have hd := (drive_bounds (P).a_pos.le (hu 1) hq (mindValue z 1)).2
  have ht := mul_le_mul_of_nonneg_left hr (P).a_pos.le
  have hraw : corridorRaw (canonicalPresenceData (mind P).drift) u q z 1 ≤
      queryCap * Y + δ + 5 * (P).a := by
    change drive (P).a (u 1) (q 1) (mindValue z 1) + (P).a * mindTrace z 1 () +
      (∑ j, mindRelation z 1 j * mindActivity z j) ≤ _
    rw [Fin.sum_univ_two]
    linarith
  have hA : 0 ≤ queryCap * Y + δ + 5 * (P).a := by
    have ha := (P).a_pos.le
    have hQ : 0 ≤ queryCap := by norm_num [queryCap]
    positivity
  have hh := normalizedTarget_upper
    (assembledInputs (canonicalPresenceData (mind P).drift) u q z) (1 : Fin 2) (P).activity.σ_pos
    (P).activity.g_pos.le (fun _ ↦ le_max_right _ _) (max_le hraw hA)
  change normalizedTarget (P).activity.σ (P).activity.g
    (assembledInputs (canonicalPresenceData (mind P).drift) u q z) 1 ≤
      (queryCap * Y + δ + 5 * (P).a) / 1 at hh
  simpa only [div_one] using hh

end
end MindFormal.PageOrder
