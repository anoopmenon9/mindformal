import MindFormal.Tools.MarketComparisonMath.Support
set_option linter.style.header false

/-! W3's given post-experience whole-bundle comparisons. State and receipt are
arbitrary actual states/histories; their response law is a source hypothesis. -/

namespace MindFormal.MarketComparisonMath
noncomputable section
open Set

/-- The same price indexes financing, receipts and the resulting actual read.
The affine law covers every affordable bundle, not a tested menu. -/
structure Redistribution (State : Fin 2 → Type*) where
  m1 : ℝ
  m2 : ℝ
  d : ℝ
  initial_cash1 : 0 ≤ m1
  initial_cash2 : 0 ≤ m2
  target_cash1 : 0 ≤ m1 + d
  target_cash2 : 0 ≤ m2 - d
  receipt : (i : Fin 2) → ℝ → State i
  read : (i : Fin 2) → State i → Bool → ℝ → ℝ
  slope : Fin 2 → ℝ → ℝ
  cutoff : Fin 2 → ℝ → ℝ
  offset : Fin 2 → ℝ → ℝ
  positive : ∀ i p, p ∈ Icc 0 (m1 + d) → 0 < slope i p
  whole_budget : ∀ i p, p ∈ Icc 0 (m1 + d) → ∀ h c,
    Affordable p (if i = 0 then m1 + d else p + (m2 - d)) h c →
    read i (receipt i p) h c = slope i p * (cutoff i p * holding h + c) + offset i p

variable {State : Fin 2 → Type*}

def Redistribution.admissible (F : Redistribution State) : Set ℝ := Icc 0 (F.m1 + F.d)

def Redistribution.finances (F : Redistribution State) (p t1 t2 : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ F.m1 + t1 ∧ 0 ≤ F.m2 + t2 ∧
    p + F.m1 + t1 = F.m1 + F.d ∧ F.m2 + t2 = p + (F.m2 - F.d)

def Redistribution.budgetSupports (F : Redistribution State) (p : ℝ) : Prop :=
  p ∈ F.admissible ∧
  BudgetMaximum (F.read 0 (F.receipt 0 p)) p (F.m1 + F.d) false (F.m1 + F.d) ∧
  BudgetMaximum (F.read 1 (F.receipt 1 p)) p (p + (F.m2 - F.d)) true (F.m2 - F.d)

def Redistribution.supports (F : Redistribution State) (p t1 t2 : ℝ) : Prop :=
  F.finances p t1 t2 ∧ F.budgetSupports p

/-- Strict unit decisions compare the actual post-experience reads at the
largest cash balance for each holding. This does not schedule or execute a trade. -/
def Redistribution.strictUnitSupport (F : Redistribution State) (p : ℝ) : Prop :=
  F.read 0 (F.receipt 0 p) true (F.m1 + F.d - p) <
      F.read 0 (F.receipt 0 p) false (F.m1 + F.d) ∧
    F.read 1 (F.receipt 1 p) false (p + (F.m2 - F.d)) <
      F.read 1 (F.receipt 1 p) true (F.m2 - F.d)

theorem strict_unit_support (F : Redistribution State) (p : ℝ)
    (hp : p ∈ F.admissible) (h1 : F.cutoff 0 p < p) (h2 : p < F.cutoff 1 p) :
    F.strictUnitSupport p := by
  have h00 : Affordable p (F.m1 + F.d) false (F.m1 + F.d) := by
    simp [Affordable,holding,F.target_cash1]
  have h01 : Affordable p (F.m1 + F.d) true (F.m1 + F.d - p) := by
    constructor
    · linarith [hp.2]
    · simp [holding]
  have h10 : Affordable p (p + (F.m2 - F.d)) false (p + (F.m2 - F.d)) := by
    constructor
    · linarith [hp.1,F.target_cash2]
    · simp [holding]
  have h11 : Affordable p (p + (F.m2 - F.d)) true (F.m2 - F.d) := by
    exact ⟨F.target_cash2,by simp [holding]⟩
  have e00 := F.whole_budget 0 p hp false _ (by simpa using h00)
  have e01 := F.whole_budget 0 p hp true _ (by simpa using h01)
  have e10 := F.whole_budget 1 p hp false _ (by simpa using h10)
  have e11 := F.whole_budget 1 p hp true _ (by simpa using h11)
  simp only [Redistribution.strictUnitSupport,e00,e01,e10,e11,holding,
    Bool.false_eq_true,↓reduceIte,mul_zero,mul_one,zero_add]
  constructor
  · nlinarith [F.positive 0 p hp]
  · nlinarith [F.positive 1 p hp]

theorem financing_iff (F : Redistribution State) (p t1 t2 : ℝ) :
    F.finances p t1 t2 ↔ p ∈ F.admissible ∧ t1 = F.d - p ∧ t2 = p - F.d := by
  constructor
  · rintro ⟨hp,h1,h2,hf1,hf2⟩
    exact ⟨⟨hp,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨hp,rfl,rfl⟩
    refine ⟨hp.1,?_,?_,by ring,by ring⟩
    · linarith [hp.2]
    · linarith [F.target_cash2,hp.1]

theorem budget_support_iff (F : Redistribution State) (p : ℝ) :
    F.budgetSupports p ↔ p ∈ F.admissible ∧ F.cutoff 0 p ≤ p ∧ p ≤ F.cutoff 1 p := by
  have sell (hp : p ∈ F.admissible) := selling_maximum_iff
    (F.read 0 (F.receipt 0 p)) p (F.m1 + F.d) (F.cutoff 0 p)
    (F.slope 0 p) (F.offset 0 p) hp.1 hp.2 (F.positive 0 p hp)
    (fun h c hc ↦ F.whole_budget 0 p hp h c (by simpa using hc))
  have buy (hp : p ∈ F.admissible) := buying_maximum_iff
    (F.read 1 (F.receipt 1 p)) p (p + (F.m2 - F.d)) (F.cutoff 1 p)
    (F.slope 1 p) (F.offset 1 p) hp.1 (by linarith [F.target_cash2])
    (F.positive 1 p hp) (fun h c hc ↦ F.whole_budget 1 p hp h c (by simpa using hc))
  have hcash : p + (F.m2 - F.d) - p = F.m2 - F.d := by ring
  constructor
  · rintro ⟨hp,hs,hb⟩
    exact ⟨hp,(sell hp).mp hs,(buy hp).mp (by simpa only [hcash] using hb)⟩
  · rintro ⟨hp,hs,hb⟩
    exact ⟨hp,(sell hp).mpr hs,by simpa only [hcash] using (buy hp).mpr hb⟩

theorem redistribution_support_iff (F : Redistribution State) (p t1 t2 : ℝ) :
    F.supports p t1 t2 ↔ p ∈ F.admissible ∧ t1 = F.d - p ∧ t2 = p - F.d ∧
      F.cutoff 0 p ≤ p ∧ p ≤ F.cutoff 1 p := by
  rw [Redistribution.supports,financing_iff,budget_support_iff]
  tauto

def ResponseBands (F : Redistribution State) (base chi err : Fin 2 → ℝ) : Prop :=
  ∀ i, UniformBand F.admissible (F.cutoff i) (base i) (chi i) F.d (err i)

def RawOuter (F : Redistribution State) (base chi err : Fin 2 → ℝ) (p : ℝ) : Prop :=
  p ∈ F.admissible ∧ base 0 + chi 0 * F.d - err 0 ≤ (1 + chi 0) * p ∧
    (1 + chi 1) * p ≤ base 1 + chi 1 * F.d + err 1

def RawInner (F : Redistribution State) (base chi err : Fin 2 → ℝ) (p : ℝ) : Prop :=
  p ∈ F.admissible ∧ base 0 + chi 0 * F.d + err 0 ≤ (1 + chi 0) * p ∧
    (1 + chi 1) * p ≤ base 1 + chi 1 * F.d - err 1

def Outer (F : Redistribution State) (base chi err : Fin 2 → ℝ) (p : ℝ) : Prop :=
  p ∈ F.admissible ∩ Icc ((base 0 + chi 0 * F.d - err 0) / (1 + chi 0))
    ((base 1 + chi 1 * F.d + err 1) / (1 + chi 1))

def Inner (F : Redistribution State) (base chi err : Fin 2 → ℝ) (p : ℝ) : Prop :=
  p ∈ F.admissible ∩ Icc ((base 0 + chi 0 * F.d + err 0) / (1 + chi 0))
    ((base 1 + chi 1 * F.d - err 1) / (1 + chi 1))

theorem outer_raw (F : Redistribution State) (base chi err : Fin 2 → ℝ)
    (h : ResponseBands F base chi err) (p : ℝ) (hs : F.budgetSupports p) :
    RawOuter F base chi err p := by
  obtain ⟨hp,h1,h2⟩ := (budget_support_iff F p).mp hs
  exact ⟨hp,(band_tests (h 0) hp).1 h1,(band_tests (h 1) hp).2.1 h2⟩

theorem outer_divided (F : Redistribution State) (base chi err : Fin 2 → ℝ)
    (hpos : ∀ i, 0 < 1 + chi i) (p : ℝ) :
    RawOuter F base chi err p ↔ Outer F base chi err p := by
  simp only [RawOuter,Outer,mem_inter_iff,mem_Icc]
  rw [div_le_iff₀ (hpos 0),le_div_iff₀ (hpos 1)]
  simp only [mul_comm]

theorem inner_raw (F : Redistribution State) (base chi err : Fin 2 → ℝ)
    (h : ResponseBands F base chi err) (p : ℝ) (hp : RawInner F base chi err p) :
    F.budgetSupports p := by
  apply (budget_support_iff F p).mpr
  exact ⟨hp.1,(band_tests (h 0) hp.1).2.2.1 hp.2.1,
    (band_tests (h 1) hp.1).2.2.2.1 hp.2.2⟩

theorem inner_divided (F : Redistribution State) (base chi err : Fin 2 → ℝ)
    (hpos : ∀ i, 0 < 1 + chi i) (p : ℝ) :
    RawInner F base chi err p ↔ Inner F base chi err p := by
  simp only [RawInner,Inner,mem_inter_iff,mem_Icc]
  rw [div_le_iff₀ (hpos 0),le_div_iff₀ (hpos 1)]
  simp only [mul_comm]

theorem inner_strict (F : Redistribution State) (base chi err : Fin 2 → ℝ)
    (h : ResponseBands F base chi err) (p : ℝ) (hp : p ∈ F.admissible)
    (h1 : base 0 + chi 0 * F.d + err 0 < (1 + chi 0) * p)
    (h2 : (1 + chi 1) * p < base 1 + chi 1 * F.d - err 1) :
    F.cutoff 0 p < p ∧ p < F.cutoff 1 p :=
  ⟨(band_tests (h 0) hp).2.2.2.2.1 h1,(band_tests (h 1) hp).2.2.2.2.2 h2⟩

theorem zero_band_exact (F : Redistribution State) (base chi : Fin 2 → ℝ)
    (h : ResponseBands F base chi 0) (hpos : ∀ i, 0 < 1 + chi i) (p : ℝ) :
    F.budgetSupports p ↔ Outer F base chi 0 p := by
  constructor
  · exact fun hs ↦ (outer_divided F base chi 0 hpos p).mp (outer_raw F base chi 0 h p hs)
  · intro hp
    apply inner_raw F base chi 0 h p
    have hr := (outer_divided F base chi 0 hpos p).mpr hp
    simpa only [RawOuter,RawInner,Pi.zero_apply,add_zero,sub_zero] using hr

theorem continuous_support (F : Redistribution State) (lo hi delta : ℝ)
    (hlohi : lo ≤ hi) (hsub : Icc lo hi ⊆ F.admissible) (hdelta : 0 < delta)
    (h1 : ContinuousOn (F.cutoff 0) (Icc lo hi))
    (h2 : ContinuousOn (F.cutoff 1) (Icc lo hi))
    (hgap : ∀ p ∈ Icc lo hi, 2 * delta ≤ F.cutoff 1 p - F.cutoff 0 p)
    (hlo : lo ≤ (F.cutoff 0 lo + F.cutoff 1 lo) / 2)
    (hhi : (F.cutoff 0 hi + F.cutoff 1 hi) / 2 ≤ hi) :
    ∃ p ∈ Icc lo hi, F.supports p (F.d - p) (p - F.d) ∧
      p = (F.cutoff 0 p + F.cutoff 1 p) / 2 ∧
      F.cutoff 0 p ≤ p - delta ∧ p + delta ≤ F.cutoff 1 p ∧
      F.cutoff 0 p < p ∧ p < F.cutoff 1 p := by
  obtain ⟨p,hp,hm,hleft,hright,hs,ht⟩ := midpoint_support hlohi hdelta h1 h2 hgap hlo hhi
  refine ⟨p,hp,?_,hm,hleft,hright,hs,ht⟩
  exact (redistribution_support_iff F p _ _).mpr ⟨hsub hp,rfl,rfl,hs.le,ht.le⟩

end
end MindFormal.MarketComparisonMath
