import MindFormal.Run.A881AcquiredRoutes.NativeEvents
import MindFormal.Run.A881AcquiredRoutes.QueryTracking
import MindFormal.Tools.A881AcquiredRoutes.ReadMargins
set_option linter.style.header false

/-! Native R5 margins. Each search is the actual search after its own
refractory release. An uncertain first event receives a bracket; a declared
release receives a winner only from strict eligibility and score margins. -/
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set CountableContinuationRepair

theorem native_focus_bracket {N : ℕ} {x y : ℝ → Fin N → ℝ}
    {α ι ε r H lo hi : ℝ}
    (S : NativeSearch (fun t i => min (x t i - α) (x t i - ι)) x r H)
    (he : ∀ t ∈ Icc r H, ∀ i, |x t i - y t i| ≤ ε)
    (w : Fin N) (hhi : hi ∈ Icc r H)
    (hw : max α ι + ε ≤ y hi w)
    (hbefore : ∀ t ∈ Icc r H, t < lo → ∀ i, y t i + ε < max α ι)
    (hrivals : ∀ t ∈ Icc lo hi, ∀ j, j ≠ w → y t j + ε < max α ι) :
    ∃ t ∈ Icc lo hi, S.event = some (t, w) := by
  have hqual : 0 ≤ min (x hi w - α) (x hi w - ι) := by
    have hh := (abs_le.mp (he hi hhi w)).1
    exact le_min (by linarith [le_max_left α ι]) (by linarith [le_max_right α ι])
  obtain ⟨t, j, hit, hthi⟩ := native_qualified_by S hhi w hqual
  have ha := S.attained t j hit
  have hth : t ∈ Icc r H := ⟨ha.1, ha.2.1⟩
  have hlevel : max α ι ≤ x t j := by
    simpa only [le_min_iff, sub_nonneg, max_le_iff] using ha.2.2
  have hlo : lo ≤ t := by
    by_contra hn
    have hm := hbefore t hth (lt_of_not_ge hn) j
    have hh := (abs_le.mp (he t hth j)).2
    linarith
  have hj : j = w := by
    by_contra hn
    have hm := hrivals t ⟨hlo, hthi⟩ j hn
    have hh := (abs_le.mp (he t hth j)).2
    linarith
  exact ⟨t, ⟨hlo, hthi⟩, by simpa only [hj] using hit⟩

theorem native_focus_at_release {N : ℕ} {x y : ℝ → Fin N → ℝ}
    {α ι ε r H : ℝ}
    (S : NativeSearch (fun t i => min (x t i - α) (x t i - ι)) x r H)
    (hr : r ≤ H) (he : ∀ i, |x r i - y r i| ≤ ε)
    (w : Fin N) (hw : max α ι + ε ≤ y r w)
    (hm : ∀ j, j ≠ w → y r j + 2 * ε < y r w) :
    S.event = some (r, w) := by
  apply (native_event_iff S w).mpr
  have hqual : 0 ≤ min (x r w - α) (x r w - ι) := by
    have hh := (abs_le.mp (he w)).1
    exact le_min (by linarith [le_max_left α ι]) (by linarith [le_max_right α ι])
  have hwin : ∀ j, j ≠ w → x r j < x r w := fun j hj =>
    read_winner (he w) (he j) (hm j hj)
  refine ⟨le_rfl, hr, hqual, ?_, ?_, ?_⟩
  · intro t ht htt
    exact False.elim (not_lt_of_ge ht htt)
  · intro j _
    by_cases hj : j = w
    · simp only [hj, le_refl]
    · exact (hwin j hj).le
  · intro j _ hj
    by_cases hje : j = w
    · simp only [hje, le_refl]
    · exact False.elim (ne_of_lt (hwin j hje) hj)

theorem native_focus_quiet {N : ℕ} {x y : ℝ → Fin N → ℝ}
    {α ι ε r H : ℝ}
    (S : NativeSearch (fun t i => min (x t i - α) (x t i - ι)) x r H)
    (he : ∀ t ∈ Icc r H, ∀ i, |x t i - y t i| ≤ ε)
    (hm : ∀ t ∈ Icc r H, ∀ i, y t i + ε < ι) : S.event = none := by
  apply (native_none_iff S).mpr
  intro t ht i
  have hh := (abs_le.mp (he t ht i)).2
  exact (min_le_right _ _).trans_lt (by linarith [hm t ht i])

variable {N n : ℕ} {T : Type*} [Fintype T]

theorem native_read_brackets (F : FormationPlan N n T) (P : SharpPath N n T Unit)
    (G : Fin N → Fin N → ℝ) (Q : QueryBudget F P G)
    (R : FrozenQuery F.activity G Q.H)
    (hcalendar : ∀ t ∈ Icc 0 Q.H, R.e t = fun j => P.input t j + F.d * P.pulse t j)
    (hentry : ∀ i, |mindActivity (P.state 0) i - R.y 0 i| ≤ Q.E₀) (α : ℝ) :
    ∀ i,
      (∀ τ, firstContact (fun t => mindActivity (P.state t) i - α) Q.H = some τ →
        ∃ l ≤ τ, firstContact (fun t => R.y t i - (α - Q.allowance)) Q.H = some l) ∧
      (∀ u, firstContact (fun t => R.y t i - (α + Q.allowance)) Q.H = some u →
        ∃ τ ≤ u, firstContact (fun t => mindActivity (P.state t) i - α) Q.H = some τ) := by
  intro i
  exact read_first_brackets ((continuous_apply _).comp P.state.continuous) (by fun_prop)
    (fun t ht => native_query_tracking F P G Q R hcalendar hentry t ht i)

end
end MindFormal.A881AcquiredRoutes
