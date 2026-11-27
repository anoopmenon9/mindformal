import MindFormal.Example.A705SupportPrograms.PageDisplay

set_option linter.style.header false
set_option linter.style.longLine false

/-! Row-by-row relation envelopes on the PG3.1 controller's run: every row of II drives only its
own entries through the receiver's prediction, so each row family closes its own Gronwall bound. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
  (W : ConstructedWorld (PageFamily.mind (PageBank.parameters ς hς)) G) (ω : Ω)

local notation "run" => StateExperiment.supportHistory
  (PageBank.experimentWorld noProgram ς hς G hG H W) ω

/-- A family of relation entries with drift at most `F + c·(family norm)` keeps its envelope. -/
theorem family_bound {I : Type*} [Fintype I] (rows : I → Fin 3 × Fin 3)
    {a t W0 b F c D : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htD : t - a ≤ D) (hcD : c * D < 1)
    (hW0 : 0 ≤ W0) (hb : 0 ≤ b) (hF : 0 ≤ F) (hc : 0 < c)
    (hstart : ∀ i, |mindRelation ((run).state a) (rows i).1 (rows i).2| ≤ W0)
    (hξ : ∀ r ∈ Icc a t, ∀ i, |(run).driver r.toNNReal (.inl (rows i)) -
      (run).driver a.toNNReal (.inl (rows i))| ≤ b)
    (hd : ∀ r ∈ Ioc a t, ∀ i,
      |assembledDrift (run).data ((run).input r) ((run).pulse r) ((run).state r) (.inl (rows i))| ≤
        F + c * ‖fun j ↦ (run).state r (.inl (rows j))‖) (i : I) :
    |mindRelation ((run).state t) (rows i).1 (rows i).2| ≤ (W0 + b + F * D) / (1 - c * D) := by
  have hh := (run).nonfloor_linear_from (fun j ↦ (Sum.inl (rows j) : CoordinateIndex (Fin 3) 2 Unit Unit))
    (fun _ ↦ rfl) ha hat (W := W0) (b := b) (c := c) (F := F) hW0 hb hF hc hstart hξ hd i
  exact hh.trans (gronwall_num (by linarith) hF hc (by linarith) htD hcD)

/-- A relation entry's actual increment: its complete drift integral plus its own innovation. -/
theorem entry_increment (i j : Fin 3) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    mindRelation ((run).state t) i j - mindRelation ((run).state a) i j =
      (∫ s in a..t, assembledDrift (run).data ((run).input s) ((run).pulse s) ((run).state s)
        (.inl (i, j))) + ((run).driver t.toNNReal (.inl (i, j)) - (run).driver a.toNNReal (.inl (i, j))) :=
  physicalGlobal_increment (run) (.inl (i, j)) rfl ha hat

/-- An entry moves by at most `K` per unit time plus its innovation when its drift is at most
`K` in magnitude. -/
theorem entry_move (i j : Fin 3) {a t K b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hK : ∀ s ∈ Ioo a t, |assembledDrift (run).data ((run).input s) ((run).pulse s) ((run).state s)
      (.inl (i, j))| ≤ K)
    (hξ : |(run).driver t.toNNReal (.inl (i, j)) - (run).driver a.toNNReal (.inl (i, j))| ≤ b) :
    |mindRelation ((run).state t) i j - mindRelation ((run).state a) i j| ≤ K * (t - a) + b :=
  ((run).coord_bound_from (.inl (i, j)) rfl ha hat hK).trans (add_le_add le_rfl hξ)

theorem act_nonneg (s : ℝ) (i : Fin 3) : 0 ≤ mindActivity ((run).state s) i :=
  ((run).realPath s).property.1 i

theorem trace_nonneg (s : ℝ) (i : Fin 3) : 0 ≤ mindTrace ((run).state s) i () :=
  ((run).realPath s).property.2 i ()

/-- Activity with targets between `lo` and `hi` after `a`, innovations within `2b` of their value
at `a`: the explicit two-sided envelope from the actual value at `a`. -/
theorem act_between (hn : SmallNoise (run) (3 / 2) bPrep) {a t lo hi : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (3 / 2)) (hat : a ≤ t) (ht : t ≤ 3 / 2) (i : Fin 3)
    (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hT : ∀ r ∈ Ioc a t, lo ≤ (run).target i r ∧ (run).target i r ≤ hi) :
    lo + (mindActivity ((run).state a) i - lo) * Real.exp (-100 * (t - a)) - 4 * bPrep ≤
        mindActivity ((run).state t) i ∧
      mindActivity ((run).state t) i ≤
        hi + (mindActivity ((run).state a) i - hi) * Real.exp (-100 * (t - a)) + 4 * bPrep := by
  have hb := (run).activity_from_bounds i ha.1 hat (lo := lo) (hi := hi) (b := 2 * bPrep)
    hlo (hlo.trans hlh) hlh (by linarith [bPrep_nonneg]) hT
    (fun r hr ↦ SmallNoise.act_incr hn ha r ⟨hr.1, hr.2.trans ht⟩ i)
  have hν : (run).data.activity.ν = 100 := rfl
  unfold referenceActivity at hb
  rw [hν] at hb
  constructor <;> linarith [hb.1, hb.2]

/-- A zero target after `a` lets activity only decay, up to `4𝔟`. -/
theorem act_decay (hn : SmallNoise (run) (3 / 2) bPrep) {a t : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (3 / 2)) (hat : a ≤ t) (ht : t ≤ 3 / 2) (i : Fin 3)
    (hT : ∀ r ∈ Ioc a t, (run).target i r = 0) :
    mindActivity ((run).state t) i ≤
      mindActivity ((run).state a) i * Real.exp (-100 * (t - a)) + 4 * bPrep := by
  have h := (act_between ς hς G hG H W ω hn ha hat ht i le_rfl le_rfl
    (fun r hr ↦ by rw [hT r hr]; exact ⟨le_rfl, le_rfl⟩)).2
  linarith

/-- Any activity rises by at most `90` per unit time beyond its value at `a`, up to `4𝔟`. -/
theorem act_rise (hn : SmallNoise (run) (3 / 2) bPrep) {a t : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (3 / 2)) (hat : a ≤ t) (ht : t ≤ 3 / 2) (i : Fin 3) :
    mindActivity ((run).state t) i ≤ mindActivity ((run).state a) i + 90 * (t - a) + 4 * bPrep := by
  have h := (act_between ς hς G hG H W ω hn ha hat ht i le_rfl (show (0 : ℝ) ≤ 9 / 10 by norm_num)
    (fun r _ ↦ ⟨(target_lt ς hς G hG H W ω i r).1, (target_lt ς hς G hG H W ω i r).2.le⟩)).2
  have hx0 := act_nonneg ς hς G hG H W ω a i
  have he1 : Real.exp (-100 * (t - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : 1 - 100 * (t - a) ≤ Real.exp (-100 * (t - a)) := by
    have := Real.add_one_le_exp (-100 * (t - a)); linarith
  nlinarith

/-- A trace moves by at most `X·(t - a)` when activity stays below `X`. -/
theorem trace_rise {a t X : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (i : Fin 3)
    (hx : ∀ s ∈ Icc a t, mindActivity ((run).state s) i ≤ X) :
    mindTrace ((run).state t) i () ≤ mindTrace ((run).state a) i () + X * (t - a) := by
  have hinc := trace_increment ς hς G hG H W ω i ha hat
  have hint : ∫ s in a..t, (mindActivity ((run).state s) i - mindTrace ((run).state s) i ()) ≤
      ∫ s in a..t, X := by
    apply intervalIntegral.integral_mono_on hat
    · exact ((activity_continuous ς hς G hG H W ω i).sub
        (trace_continuous ς hς G hG H W ω i)).intervalIntegrable _ _
    · exact intervalIntegrable_const
    · intro s hs
      linarith [hx s hs, trace_nonneg ς hς G hG H W ω s i]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  nlinarith

/-- A trace moves by at most `X·(t - a)` in either direction when activity and trace stay in
`[0, X]`. -/
theorem trace_move {a t X : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (i : Fin 3)
    (hx : ∀ s ∈ Icc a t, mindActivity ((run).state s) i ≤ X)
    (hr : ∀ s ∈ Icc a t, mindTrace ((run).state s) i () ≤ X) :
    |mindTrace ((run).state t) i () - mindTrace ((run).state a) i ()| ≤ X * (t - a) := by
  rw [trace_increment ς hς G hG H W ω i ha hat]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := X) (a := a) (b := t)
    (f := fun s ↦ mindActivity ((run).state s) i - mindTrace ((run).state s) i ()) (by
      intro s hs
      rw [uIoc_of_le hat] at hs
      have hs' : s ∈ Icc a t := ⟨hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx s hs', hr s hs', trace_nonneg ς hς G hG H W ω s i,
        act_nonneg ς hς G hG H W ω s i])
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t - a)] at h
  linarith

/-- Last crossing of a closed level from below: the last time at or below `c` before `t`. -/
private theorem last_below {f : ℝ → ℝ} (hf : Continuous f) {a t c : ℝ} (hat : a ≤ t)
    (ha : f a ≤ c) :
    ∃ s ∈ Icc a t, f s ≤ c ∧ ∀ r ∈ Ioc s t, c < f r := by
  let S := {u | u ∈ Icc a t ∧ f u ≤ c}
  have hS : IsClosed S := isClosed_Icc.inter (isClosed_le hf continuous_const)
  have hne : S.Nonempty := ⟨a, ⟨le_rfl, hat⟩, ha⟩
  have hbdd : BddAbove S := ⟨t, fun u hu ↦ hu.1.2⟩
  have hs := hS.csSup_mem hne hbdd
  refine ⟨sSup S, hs.1, hs.2, fun r hr ↦ ?_⟩
  by_contra hn
  have hrS : r ∈ S := ⟨⟨hs.1.1.trans hr.1.le, hr.2⟩, le_of_not_gt hn⟩
  exact absurd (le_csSup hbdd hrS) (not_le.mpr hr.1)

/-- Last crossing of a closed level from above. -/
private theorem last_above {f : ℝ → ℝ} (hf : Continuous f) {a t c : ℝ}
    (ha : ∃ u ∈ Icc a t, c ≤ f u) :
    ∃ s ∈ Icc a t, c ≤ f s ∧ ∀ r ∈ Ioc s t, f r < c := by
  let S := {u | u ∈ Icc a t ∧ c ≤ f u}
  have hS : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hf)
  obtain ⟨u, hu, hcu⟩ := ha
  have hne : S.Nonempty := ⟨u, hu, hcu⟩
  have hbdd : BddAbove S := ⟨t, fun u hu ↦ hu.1.2⟩
  have hs := hS.csSup_mem hne hbdd
  refine ⟨sSup S, hs.1, hs.2, fun r hr ↦ ?_⟩
  by_contra hn
  have hrS : r ∈ S := ⟨⟨hs.1.1.trans hr.1.le, hr.2⟩, le_of_not_gt hn⟩
  exact absurd (le_csSup hbdd hrS) (not_le.mpr hr.1)

/-- Upper barrier: where activity above `c` forces its target to at most `c`, activity started at
or below `c` never exceeds `c` by more than `4𝔟`. -/
theorem act_barrier_upper (hn : SmallNoise (run) (3 / 2) bPrep) {a T c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (3 / 2)) (hT : T ≤ 3 / 2) (i : Fin 3) (hc : 0 ≤ c)
    (hstart : mindActivity ((run).state a) i ≤ c)
    (hcap : ∀ r ∈ Ioc a T, c < mindActivity ((run).state r) i → (run).target i r ≤ c) :
    ∀ t ∈ Icc a T, mindActivity ((run).state t) i ≤ c + 4 * bPrep := by
  intro t ht
  obtain ⟨s, hs, hsc, hgt⟩ := last_below (activity_continuous ς hς G hG H W ω i) ht.1 hstart
  have hs' : s ∈ Icc (0 : ℝ) (3 / 2) := ⟨ha.1.trans hs.1, hs.2.trans (ht.2.trans hT)⟩
  have hb := (act_between ς hς G hG H W ω hn hs' hs.2 (ht.2.trans hT) i le_rfl hc
    (fun r hr ↦ ⟨(target_lt ς hς G hG H W ω i r).1,
      hcap r ⟨hs.1.trans_lt hr.1, hr.2.trans ht.2⟩ (hgt r hr)⟩)).2
  have he := Real.exp_pos (-100 * (t - s))
  nlinarith

/-- Lower barrier: where activity below `c` forces its target to at least `lo ≥ c`, activity that
has reached `c` never falls more than `4𝔟` below it. -/
theorem act_barrier_lower (hn : SmallNoise (run) (3 / 2) bPrep) {a T c lo : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (3 / 2)) (hT : T ≤ 3 / 2) (i : Fin 3) (hc : 0 ≤ c) (hc9 : c ≤ 9 / 10)
    (hclo : c ≤ lo)
    (hfloor : ∀ r ∈ Ioc a T, mindActivity ((run).state r) i < c → lo ≤ (run).target i r) :
    ∀ t ∈ Icc a T, (∃ u ∈ Icc a t, c ≤ mindActivity ((run).state u) i) →
      c - 4 * bPrep ≤ mindActivity ((run).state t) i := by
  intro t ht hu
  obtain ⟨s, hs, hsc, hlt⟩ := last_above (activity_continuous ς hς G hG H W ω i) hu
  have hs' : s ∈ Icc (0 : ℝ) (3 / 2) := ⟨ha.1.trans hs.1, hs.2.trans (ht.2.trans hT)⟩
  have hb := (act_between ς hς G hG H W ω hn hs' hs.2 (ht.2.trans hT) i hc hc9
    (fun r hr ↦ ⟨hclo.trans (hfloor r ⟨hs.1.trans_lt hr.1, hr.2.trans ht.2⟩ (hlt r hr)),
      (target_lt ς hς G hG H W ω i r).2.le⟩)).1
  have he := Real.exp_pos (-100 * (t - s))
  nlinarith

end
end MindFormal.A705SupportPrograms.Page
