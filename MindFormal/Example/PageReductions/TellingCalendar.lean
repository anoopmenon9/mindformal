import MindFormal.Example.PageReductions.FlatRun
import MindFormal.Tools.StepConvolution
set_option linter.style.header false

/-! TR1's finite prescribed telling calendar. The world does not read acts;
its absence of returns is one of this earlier corner's printed holds. -/
namespace MindFormal.PageReductions.Telling
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- An endpoint convention differing only at the finite display cuts. -/
def select {K : ℕ} : List (ℝ × ℝ × Fin K) → ℝ → Option (Fin K)
  | [], _ => none
  | a :: rest, t => if a.1 < t ∧ t ≤ a.2.1 then some a.2.2 else select rest t

theorem select_measurable {K : ℕ} (L : List (ℝ × ℝ × Fin K)) : Measurable (select L) := by
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    exact Measurable.ite (measurableSet_Ioc (a := a.1) (b := a.2.1)) measurable_const ih

/-- A finite calendar selects the unique displayed label. -/
theorem select_of_unique {K : ℕ} (L : List (ℝ × ℝ × Fin K))
    {a : ℝ × ℝ × Fin K} {t : ℝ} (ha : a ∈ L) (ht : a.1 < t ∧ t ≤ a.2.1)
    (huniq : ∀ b ∈ L, b.1 < t ∧ t ≤ b.2.1 → b.2.2 = a.2.2) :
    select L t = some a.2.2 := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    by_cases hb : b.1 < t ∧ t ≤ b.2.1
    · simp only [select, hb]
      exact congrArg some (huniq b (by simp) hb)
    · simp only [select, hb, ite_false]
      have ha' : a ∈ L := by
        rcases List.mem_cons.mp ha with hab | ha'
        · subst b; exact (hb ht).elim
        · exact ha'
      exact ih ha' (fun c hc ↦ huniq c (by simp [hc]))

def cycle (d b : ℝ) := 4*d+b

def slot (d b : ℝ) (k : ℕ) (r : Fin 4) : ℝ := k*cycle d b+r.val*d

def slots (n : ℕ) (d b : ℝ) : List (ℝ × ℝ × Fin 4) :=
  (Finset.univ : Finset (Fin n × Fin 4)).toList.map
    (fun kr ↦ (slot d b kr.1 kr.2, slot d b kr.1 kr.2+d, kr.2))

/-- Disjoint original word slots, including every paid inter-telling blank. -/
theorem slot_unique {d b t : ℝ} (hd : 0 < d) (hb : 0 ≤ b)
    {k l : ℕ} {r s : Fin 4}
    (hr : t ∈ Ioc (slot d b k r) (slot d b k r + d))
    (hs : t ∈ Ioc (slot d b l s) (slot d b l s + d)) : k = l ∧ r = s := by
  rcases hr with ⟨hr₁, hr₂⟩
  rcases hs with ⟨hs₁, hs₂⟩
  have hC : 0 < cycle d b := by dsimp [cycle]; linarith
  have hr0 : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s.val := Nat.cast_nonneg _
  have hr3 : (r.val : ℝ) ≤ 3 := by exact_mod_cast (show r.val ≤ 3 from by omega)
  have hs3 : (s.val : ℝ) ≤ 3 := by exact_mod_cast (show s.val ≤ 3 from by omega)
  have hkl : k = l := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have hk : (k : ℝ)+1 ≤ l := by exact_mod_cast h
      have hc := mul_le_mul_of_nonneg_right hk hC.le
      dsimp [slot, cycle] at hr₁ hr₂ hs₁ hs₂ hc
      nlinarith
    · have hl : (l : ℝ)+1 ≤ k := by exact_mod_cast h
      have hc := mul_le_mul_of_nonneg_right hl hC.le
      dsimp [slot, cycle] at hr₁ hr₂ hs₁ hs₂ hc
      nlinarith
  subst l
  refine ⟨rfl, Fin.ext ?_⟩
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have hh : (r.val : ℝ)+1 ≤ s.val := by exact_mod_cast h
    have hh' := mul_le_mul_of_nonneg_right hh hd.le
    dsimp [slot] at hr₁ hr₂ hs₁ hs₂
    nlinarith
  · have hh : (s.val : ℝ)+1 ≤ r.val := by exact_mod_cast h
    have hh' := mul_le_mul_of_nonneg_right hh hd.le
    dsimp [slot] at hr₁ hr₂ hs₁ hs₂
    nlinarith

theorem telling_slot {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (n : ℕ)
    (k : Fin n) (r : Fin 4) {t : ℝ} (ht : t ∈ Ioc (slot d b k r) (slot d b k r + d)) :
    select (slots n d b) t = some r := by
  refine select_of_unique (slots n d b)
    (a := (slot d b k r, slot d b k r + d, r)) ?_ ht ?_
  · simp only [slots, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨(k,r), rfl⟩
  · intro a ha hta
    obtain ⟨⟨l,s⟩, _, rfl⟩ := List.mem_map.mp ha
    exact (slot_unique hd hb hta ht).2

/-- The source's homogeneous neutral-delivery scalar mind. Every positive
primitive is retained; correlation remains an explicit source map for TR3. -/
def parameters {N : ℕ} (activity : ActivityParameters) (β focus gain rate α : ℝ)
    (hβ : 0 < β) (hβ1 : β < 1) (hf : 0 < focus) (hg : 0 < gain)
    (hr : 0 < rate) (hα : 0 ≤ α) (noise : Flat.Coord N → ℝ)
    (hn : ∀ c, 0 < noise c) (source : Flat.Coord N → Flat.Coord N) : Flat.Parameters N where
  activity := activity
  β := β
  focus := focus
  residue := 0
  gain := gain
  rate := rate
  saturated := false
  κ := 0
  awareness := α
  attention := 2
  action := 3
  outputs := fun _ ↦ true
  pause := fun _ ↦ 1
  noise := noise
  source := source
  β_pos := hβ
  β_lt_one := hβ1
  focus_pos := hf
  gain_pos := hg
  rate_pos := hr
  awareness_nonneg := hα
  pause_pos := fun _ ↦ by norm_num
  noise_pos := hn
  κ_nonnegative := fun _ _ _ ↦ le_rfl

def menu {N : ℕ} (names : Fin 4 ↪ Fin N) (U : ℝ) : Option (Fin 4) → Fin N → ℝ
  | none => 0
  | some r => fun i ↦ if i = names r then U else 0

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Original causal finite-menu world, with every f,p,t,q exposure constructed. -/
def world (P : Flat.Parameters N) (G : EquationGround Ω (Flat.Coord N))
    (names : Fin 4 ↪ Fin N) (U : ℝ) (hU : 0 ≤ U) (n : ℕ) (d b : ℝ) :
    ConstructedWorld (Flat.mind P) G :=
  Flat.world P G (menu names U ∘ (Fintype.equivFin (Option (Fin 4))).symm)
    (fun k i ↦ by
      cases h : (Fintype.equivFin (Option (Fin 4))).symm k with
      | none => simp [h, menu]
      | some r =>
          change (0 : ℝ) ≤ menu names U ((Fintype.equivFin (Option (Fin 4))).symm k) i
          simpa only [h, menu] using
            (ite_nonneg hU (le_refl (0 : ℝ)) : 0 ≤ if i = names r then U else 0))
    (fun t _ ↦ Fintype.equivFin (Option (Fin 4)) (select (slots n d b) t))
    ((measurable_of_finite _).comp ((select_measurable _).comp measurable_fst))

theorem received_slot (P : Flat.Parameters N) (G : EquationGround Ω (Flat.Coord N))
    (names : Fin 4 ↪ Fin N) (U : ℝ) (hU : 0 ≤ U) (n : ℕ) {d b : ℝ}
    (hd : 0 < d) (hb : 0 ≤ b) (k : Fin n) (r : Fin 4) {t : ℝ}
    (ht : t ∈ Ioc (slot d b k r) (slot d b k r + d))
    (hist : FiniteActionHistory (Fin N)) (ω : Ω) :
    (world P G names U hU n d b).world t hist ω = menu names U (some r) := by
  change menu names U ((Fintype.equivFin (Option (Fin 4))).symm
    (Fintype.equivFin (Option (Fin 4)) (select (slots n d b) t))) = _
  rw [Equiv.symm_apply_apply, telling_slot hd hb n k r ht]

end
end MindFormal.PageReductions.Telling
