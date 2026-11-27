import MindFormal.Example.A617Judgment.SequentialRead
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {different boost : Bool} {r : Native different boost hB} {L : r.Regulator} {ω : Ω}

/-- All fields are obtained together from F1's single original-noise event. -/
structure PathCertificate (L : r.Regulator) (ω : Ω) where
  certified : (comparison L).Certified ω
  realization : SharpRealization (complete L) () ω
  noise : ∀ c (t : ℝ≥0), t ≤ 11 / 5 →
    |realization.path.driver t c| ≤ 1 / 1000000000
  centered : ∀ t ∈ Icc 0 (11 / 5 : ℝ),
    (∀ i j, |mindRelation ((complete L).observed.path () t.toNNReal ω) i j -
      mindRelation ((complete L).observed.path () 0 ω) i j| ≤
        1 / 100000000 * t + 1 / 1000000000) ∧
    (∀ i b a, |mindValue ((complete L).observed.path () t.toNNReal ω) i b a -
      mindValue ((complete L).observed.path () 0 ω) i b a| ≤
        1 / 100000000 * t + 1 / 1000000000)

namespace PathCertificate

variable (C : PathCertificate L ω)

abbrev path := C.realization.path

theorem path_data : C.path.data = mind.drift := C.realization.data

theorem nu : C.path.data.activity.ν = 1 := by
  rw [C.path_data]
  norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data,FiveContent.data]

theorem initial : C.path.state 0 = start := by
  rw [C.realization.state]
  have hi : (complete L).observed.path () 0 ω = start := C.certified.stream
  simpa only [Real.toNNReal_zero] using hi

theorem box {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    InCorridorBox 0 (101 / 100) (101 / 100) (401 / 100) (1 / 100) (C.path.state t) := by
  rw [C.realization.state]
  exact C.certified.box _ (Real.toNNReal_le_iff_le_coe.mpr ht.2)

theorem banks {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    (∀ i j, |mindRelation (C.path.state t) i j - (links i j : ℝ)| ≤ 1 / 10000000) ∧
    (∀ i b, |mindValue (C.path.state t) i b ()| ≤ 1 / 10000000) := by
  have hi : (complete L).observed.path () 0 ω = start := C.certified.stream
  constructor
  · intro i j
    have hh := (C.centered t ht).1 i j
    rw [hi,← C.realization.state t] at hh
    change |mindRelation (C.path.state t) i j - (links i j : ℝ)| ≤ _ at hh
    exact hh.trans (by nlinarith [ht.2])
  · intro i b
    have hh := (C.centered t ht).2 i b ()
    rw [hi,← C.realization.state t] at hh
    change |mindValue (C.path.state t) i b () - 0| ≤ _ at hh
    simpa only [sub_zero] using hh.trans (by nlinarith [ht.2])

theorem inputs {t : ℝ} (ht : 0 ≤ t) (i : Fin 5) :
    (levels different boost (stage t) i : ℝ) ≤ C.path.input t i ∧
    C.path.input t i ≤ (levels different boost (stage t) i : ℝ) + ReadWitness.slow := by
  rw [← input_levels]
  rw [C.realization.input]
  change input different boost t i ≤ returned different boost t.toNNReal _ i ∧
    returned different boost t.toNNReal _ i ≤ input different boost t i + ReadWitness.slow
  rw [Real.coe_toNNReal t ht]
  exact returned_bounds different boost t _ i

theorem mem_point {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ))
    {lo hi : Fin 5 → ℚ}
    (hx : ∀ i, (lo i : ℝ) ≤ mindActivity (C.path.state t) i ∧
      mindActivity (C.path.state t) i ≤ (hi i : ℝ)) :
    RExpr.InBox (pointBox different boost (stage t) lo hi)
      (Sum.elim (C.path.state t) (Sum.elim (C.path.input t) (C.path.pulse t))) :=
  point_mem (C.box ht) (C.banks ht).1 (C.banks ht).2 hx _ _ (C.inputs ht.1)
    (C.path.pulse_mem t)

theorem target_eq (i : Fin 5) (t : ℝ) :
    C.path.target i t = normalizedTarget 1 (1 / 10000)
      (assembledInputs mind.drift (C.path.input t) (C.path.pulse t) (C.path.state t)) i := by
  unfold SharpPath.target
  rw [C.path_data]
  norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data,FiveContent.data]

theorem broad_target {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) {i : Fin 5} {a b : ℚ}
    (hc : targetCheck (broadBox different boost (stage t)) i a b) :
    (a : ℝ) ≤ C.path.target i t ∧ C.path.target i t ≤ (b : ℝ) := by
  rw [C.target_eq]
  exact target_checked hc (C.mem_point ht (fun i ↦ by simpa using (C.box ht).1 i))

theorem slot2_target {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    C.path.target 2 t ≤ (slot2Cap different boost (stage t) : ℝ) :=
  (C.broad_target ht (broad_checked different boost (stage t)).1).2

theorem slot3_target {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    C.path.target 3 t ≤ (slot3Cap boost (stage t) : ℝ) :=
  (C.broad_target ht (broad_checked different boost (stage t)).2.1).2

theorem zero_start_upper (i : Fin 5) (hi : i ≠ 4) {cap t : ℝ}
    (ht : t ∈ Icc 0 (11 / 5 : ℝ)) (hcap : 0 ≤ cap)
    (hc : ∀ s ∈ Icc 0 t, C.path.target i s ≤ cap) :
    mindActivity (C.path.state t) i ≤ cap + 2 / 1000000000 := by
  have hb := sharp_activity_bounds C.path i ht.1
    (fun s hs ↦ C.noise _ _ (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2)))
    (a:=0) (b:=cap) (fun s hs ↦ ⟨(C.path.target_bounds i s).1,hc s hs⟩)
  rw [C.nu,C.initial] at hb
  norm_num [RedundantPrice.held,mindActivity,start,hi] at hb
  change _ ∧ mindActivity (C.path.state t) i ≤ _ at hb
  have he := (Real.exp_pos (-t)).le
  nlinarith [hb.2]

theorem slot_bounds {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    mindActivity (C.path.state t) 2 ≤
      (if boost then 3 / 2000 else if different then 3 / 20 else 47 / 10000) + 2 / 1000000000 ∧
    mindActivity (C.path.state t) 3 ≤
      (if boost then 1 / 10 else 1 / 200) + 2 / 1000000000 := by
  constructor
  · apply C.zero_start_upper 2 (by decide) ht (by cases boost <;> cases different <;> norm_num)
    intro s hs
    have hh := C.slot2_target ⟨hs.1,hs.2.trans ht.2⟩
    cases boost <;> cases different <;> norm_num [slot2Cap] at hh ⊢ <;>
      split_ifs at hh <;> norm_num at hh <;> linarith
  · apply C.zero_start_upper 3 (by decide) ht (by cases boost <;> norm_num)
    intro s hs
    have hh := C.slot3_target ⟨hs.1,hs.2.trans ht.2⟩
    cases boost <;> norm_num [slot3Cap] at hh ⊢ <;>
      split_ifs at hh <;> norm_num at hh <;> linarith

theorem fine_mem {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    RExpr.InBox (fineBox different boost (stage t))
      (Sum.elim (C.path.state t) (Sum.elim (C.path.input t) (C.path.pulse t))) := by
  apply C.mem_point ht
  intro i
  have hb := (C.box ht).1 i
  have hx := C.slot_bounds ht
  refine ⟨by simpa using hb.1,?_⟩
  by_cases h2 : i = 2
  · subst i
    cases boost <;> cases different <;> norm_num [fineHi] at hx ⊢ <;> linarith [hx.1]
  · by_cases h3 : i = 3
    · subst i
      cases boost <;> norm_num [fineHi] at hx ⊢ <;> linarith [hx.2]
    · simpa [fineHi,h2,h3] using hb.2

theorem fine_target {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) {i : Fin 5} {a b : ℚ}
    (hc : targetCheck (fineBox different boost (stage t)) i a b) :
    (a : ℝ) ≤ C.path.target i t ∧ C.path.target i t ≤ (b : ℝ) := by
  rw [C.target_eq]
  exact target_checked hc (C.fine_mem ht)

theorem output_positive {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) (i : Fin 5)
    (hi : i = 0 ∨ i = 1) : 1 / 10000 ≤ C.path.target i t := by
  simpa using (C.fine_target ht (fine_checked.2.2 different boost (stage t) i hi)).1

end PathCertificate

end
end MindFormal.A617Judgment.Sequential
