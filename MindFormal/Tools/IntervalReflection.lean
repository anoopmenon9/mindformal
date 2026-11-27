import MindFormal.Tools.ReflectedProcess
set_option linter.style.header false

/-!
Reflection at declared floors and caps. A coordinate may have a floor `a`, a cap `b`, both, or
neither. The floor map at `a` is the zero-floor map of `Skorokhod` translated by `a`; the cap map
at `b` alone is its mirror image. For both, the path is first reflected at the floor and then at
the cap by the explicit map of Kruk, Lehoczky, Ramanan and Shreve (2007) on `[0, c]`,
`Λ(g)(t) = g(t) - sup_{s ≤ t} min((g(s) - c)₊, inf_{s ≤ r ≤ t} g(r))`; translated, this is the
minimal two-sided map on `[a, b]`. Each one-sided map is two-Lipschitz and causal in the sup norm,
the cap map `Λ` is two-Lipschitz, so the two-sided map is four-Lipschitz; a coordinate with a floor
stays at or above it, one with a cap at or below it; and when every floor is at most `0` and every
cap at least `0`, the zero path is fixed. So the product over coordinates is a reflection of paths
(`PathReflection`), and the reflected equation of `ReflectedProcess`, with coefficients Lipschitz
on bounded sets and of linear growth, has with it a unique solution that keeps every coordinate
within its declared floor and cap at all times.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {H : ℝ}

/-! ### The cap map on `[0, c]` -/

/-- The running minimum of `g` over `[s ∧ t, t]`. -/
def runMin (g : C(HorizonTime H, ℝ)) (s t : HorizonTime H) : ℝ :=
  sInf ((fun r : HorizonTime H ↦ g (max (min s t) (min r t))) '' univ)

theorem bddBelow_runMin (g : C(HorizonTime H, ℝ)) (s t : HorizonTime H) :
    BddBelow ((fun r : HorizonTime H ↦ g (max (min s t) (min r t))) '' univ) :=
  isCompact_univ.bddBelow_image (by fun_prop)

theorem runMin_le (g : C(HorizonTime H, ℝ)) (s t r : HorizonTime H) :
    runMin g s t ≤ g (max (min s t) (min r t)) :=
  csInf_le (bddBelow_runMin g s t) ⟨r, mem_univ _, rfl⟩

theorem le_runMin (g : C(HorizonTime H, ℝ)) (s t : HorizonTime H) {A : ℝ}
    (h : ∀ r, A ≤ g (max (min s t) (min r t))) : A ≤ runMin g s t :=
  le_csInf ⟨_, t, mem_univ _, rfl⟩ (by rintro _ ⟨r, -, rfl⟩; exact h r)

theorem continuous_runMin (g : C(HorizonTime H, ℝ)) :
    Continuous fun p : HorizonTime H × HorizonTime H ↦ runMin g p.1 p.2 :=
  isCompact_univ.continuous_sInf (f := fun (p : HorizonTime H × HorizonTime H) r ↦
    g (max (min p.1 p.2) (min r p.2))) (by fun_prop)

theorem runMin_self (g : C(HorizonTime H, ℝ)) (t : HorizonTime H) : runMin g t t = g t := by
  refine le_antisymm ((runMin_le g t t t).trans_eq ?_) (le_runMin g t t fun r ↦ le_of_eq ?_)
  · simp
  · rw [min_self, max_eq_left (min_le_right r t)]

/-- The cap regulator `sup_{s ≤ t} min((g(s) - c)₊, inf_{s ≤ r ≤ t} g(r))`. -/
def capRegulator (c : ℝ) (g : C(HorizonTime H, ℝ)) (t : HorizonTime H) : ℝ :=
  sSup ((fun s : HorizonTime H ↦ min (max (g (min s t) - c) 0) (runMin g s t)) '' univ)

theorem bddAbove_capRegulator (c : ℝ) (g : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    BddAbove ((fun s : HorizonTime H ↦ min (max (g (min s t) - c) 0) (runMin g s t)) '' univ) :=
  isCompact_univ.bddAbove_image (Continuous.continuousOn (by
    have h : Continuous fun s : HorizonTime H ↦ runMin g s t :=
      (continuous_runMin g).comp (Continuous.prodMk continuous_id continuous_const)
    exact (((g.continuous.comp (continuous_id.min continuous_const)).sub
      continuous_const).max continuous_const).min h))

theorem capRegulator_ge (c : ℝ) (g : C(HorizonTime H, ℝ)) (s t : HorizonTime H) :
    min (max (g (min s t) - c) 0) (runMin g s t) ≤ capRegulator c g t :=
  le_csSup (bddAbove_capRegulator c g t) ⟨s, mem_univ _, rfl⟩

theorem capRegulator_le (c : ℝ) (g : C(HorizonTime H, ℝ)) (t : HorizonTime H) {A : ℝ}
    (h : ∀ s, min (max (g (min s t) - c) 0) (runMin g s t) ≤ A) : capRegulator c g t ≤ A :=
  csSup_le ⟨_, t, mem_univ _, rfl⟩ (by rintro _ ⟨s, -, rfl⟩; exact h s)

theorem continuous_capRegulator (c : ℝ) (g : C(HorizonTime H, ℝ)) :
    Continuous (capRegulator c g) := by
  have h := (continuous_runMin g).comp (continuous_snd.prodMk continuous_fst
    (f := fun p : HorizonTime H × HorizonTime H ↦ p.2) (g := fun p ↦ p.1))
  exact isCompact_univ.continuous_sSup (f := fun (t s : HorizonTime H) ↦
    min (max (g (min s t) - c) 0) (runMin g s t))
    ((((g.continuous.comp (continuous_snd.min continuous_fst)).sub continuous_const).max
      continuous_const).min h)

/-- **The cap map on `[0, c]`**: `Λ(g) = g` minus its cap regulator. -/
def capMap (c : ℝ) (g : C(HorizonTime H, ℝ)) : C(HorizonTime H, ℝ) :=
  g - ⟨capRegulator c g, continuous_capRegulator c g⟩

theorem capMap_apply (c : ℝ) (g : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    capMap c g t = g t - capRegulator c g t := rfl

/-- **The cap regulator is one-Lipschitz and causal.** -/
theorem capRegulator_error (c : ℝ) (g g' : C(HorizonTime H, ℝ)) (t : HorizonTime H) {δ : ℝ}
    (hδ : ∀ s, s ≤ t → |g s - g' s| ≤ δ) : |capRegulator c g t - capRegulator c g' t| ≤ δ := by
  have bound : ∀ g g' : C(HorizonTime H, ℝ), (∀ s, s ≤ t → |g s - g' s| ≤ δ) →
      capRegulator c g t ≤ capRegulator c g' t + δ := by
    intro g g' hgg
    refine capRegulator_le c g t fun s ↦ ?_
    have h1 : max (g (min s t) - c) 0 ≤ max (g' (min s t) - c) 0 + δ := by
      have := (abs_le.mp (hgg _ (min_le_right s t))).2
      have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hgg t le_rfl)
      rcases le_total (g' (min s t) - c) 0 with h | h
      · rw [max_eq_right h]
        exact max_le (by linarith) (by linarith)
      · rw [max_eq_left h]
        exact max_le (by linarith) (by linarith)
    have h2 : runMin g s t ≤ runMin g' s t + δ := by
      have : runMin g s t - δ ≤ runMin g' s t := le_runMin g' s t fun r ↦ by
        have h3 := runMin_le g s t r
        have h4 := (abs_le.mp (hgg _ (max_le (min_le_right s t) (min_le_right r t)))).2
        linarith
      linarith
    calc min (max (g (min s t) - c) 0) (runMin g s t)
        ≤ min (max (g' (min s t) - c) 0 + δ) (runMin g' s t + δ) := min_le_min h1 h2
      _ = min (max (g' (min s t) - c) 0) (runMin g' s t) + δ := min_add_add_right _ _ _
      _ ≤ capRegulator c g' t + δ := by gcongr; exact capRegulator_ge c g' s t
  have h1 := bound g g' hδ
  have h2 := bound g' g (fun s hs ↦ by rw [abs_sub_comm]; exact hδ s hs)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The cap map is two-Lipschitz and causal.** -/
theorem capMap_error (c : ℝ) (g g' : C(HorizonTime H, ℝ)) (t : HorizonTime H) {δ : ℝ}
    (hδ : ∀ s, s ≤ t → |g s - g' s| ≤ δ) : |capMap c g t - capMap c g' t| ≤ 2 * δ := by
  rw [capMap_apply, capMap_apply,
    show g t - capRegulator c g t - (g' t - capRegulator c g' t)
      = (g t - g' t) - (capRegulator c g t - capRegulator c g' t) by ring]
  refine (abs_sub _ _).trans ?_
  linarith [hδ t le_rfl, capRegulator_error c g g' t hδ]

/-- The cap map on `[0, c]` lands in `[0, c]`. -/
theorem capMap_mem {c : ℝ} (hc : 0 ≤ c) (g : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    0 ≤ capMap c g t ∧ capMap c g t ≤ c := by
  rw [capMap_apply]
  refine ⟨sub_nonneg.mpr (capRegulator_le c g t fun s ↦ ?_), ?_⟩
  · refine (min_le_right _ _).trans ((runMin_le g s t t).trans_eq ?_)
    rw [min_self, max_eq_right (min_le_right s t)]
  · have h := capRegulator_ge c g t t
    rw [min_self, runMin_self] at h
    have : g t - c ≤ min (max (g t - c) 0) (g t) := le_min (le_max_left _ _) (by linarith)
    linarith

/-- The cap map fixes a constant path in `[0, c]`. -/
theorem capMap_const {c k : ℝ} (hk0 : 0 ≤ k) (hkc : k ≤ c) :
    capMap c (ContinuousMap.const (HorizonTime H) k) = ContinuousMap.const (HorizonTime H) k := by
  ext t
  rw [capMap_apply]
  have h0 : capRegulator c (ContinuousMap.const (HorizonTime H) k) t = 0 := by
    refine le_antisymm (capRegulator_le _ _ t fun s ↦ ?_) ((le_min (le_max_right _ _)
      (le_runMin _ _ _ fun r ↦ hk0)).trans (capRegulator_ge _ _ t t))
    simp only [ContinuousMap.const_apply]
    exact (min_le_left _ _).trans (by rw [max_eq_right (by linarith)])
  simp [h0]

/-! ### One coordinate: floor, cap, both or neither -/

/-- **The reflection of one coordinate** at an optional floor `lo` and an optional cap `hi`. -/
def intervalReflection : Option ℝ → Option ℝ → C(HorizonTime H, ℝ) → C(HorizonTime H, ℝ)
  | none, none, f => f
  | some a, none, f => ContinuousMap.const _ a + floorReflection (f - ContinuousMap.const _ a)
  | none, some b, f => ContinuousMap.const _ b - floorReflection (ContinuousMap.const _ b - f)
  | some a, some b, f => ContinuousMap.const _ a
      + capMap (b - a) (floorReflection (f - ContinuousMap.const _ a))

/-- Each coordinate's reflection is four-Lipschitz and causal; two-Lipschitz unless it has both a
floor and a cap. -/
theorem intervalReflection_error (lo hi : Option ℝ) (f g : C(HorizonTime H, ℝ))
    (t : HorizonTime H) {δ : ℝ} (hd : 0 ≤ δ) (hfg : ∀ s, s ≤ t → |f s - g s| ≤ δ) :
    |intervalReflection lo hi f t - intervalReflection lo hi g t|
      ≤ (if lo.isSome ∧ hi.isSome then 4 else 2) * δ := by
  have hfl : ∀ a : ℝ, ∀ s, s ≤ t → |floorReflection (f - ContinuousMap.const _ a) s
      - floorReflection (g - ContinuousMap.const _ a) s| ≤ 2 * δ := fun a s hs ↦
    floorReflection_error _ _ s hd fun r hr ↦ by
      simpa using hfg r (hr.trans hs)
  rcases lo with _ | a <;> rcases hi with _ | b
  · simpa [intervalReflection] using (hfg t le_rfl).trans (by linarith)
  · have h := floorReflection_error (ContinuousMap.const _ b - f) (ContinuousMap.const _ b - g) t hd
      fun s hs ↦ by simpa [abs_sub_comm] using hfg s hs
    simp only [intervalReflection, ContinuousMap.sub_apply, ContinuousMap.const_apply]
    simpa [abs_sub_comm] using h
  · have h := hfl a t le_rfl
    simp only [intervalReflection, ContinuousMap.add_apply, ContinuousMap.const_apply]
    simpa using h
  · have h := capMap_error (b - a) _ _ t (hfl a)
    simp only [intervalReflection, ContinuousMap.add_apply, ContinuousMap.const_apply,
      Option.isSome_some, and_self, ite_true]
    rw [add_sub_add_left_eq_sub]
    linarith

/-- A coordinate with a floor stays at or above it, one with a cap at or below it. -/
theorem intervalReflection_mem (lo hi : Option ℝ) (hlh : ∀ a b, lo = some a → hi = some b → a ≤ b)
    (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    (∀ a, lo = some a → a ≤ intervalReflection lo hi f t) ∧
      (∀ b, hi = some b → intervalReflection lo hi f t ≤ b) := by
  rcases lo with _ | a <;> rcases hi with _ | b
  · simp
  · refine ⟨by simp, fun b' hb ↦ ?_⟩
    cases Option.some.inj hb
    simp only [intervalReflection, ContinuousMap.sub_apply, ContinuousMap.const_apply]
    linarith [(floorReflection_nonnegative (ContinuousMap.const _ b - f) t).2]
  · refine ⟨fun a' ha ↦ ?_, by simp⟩
    cases Option.some.inj ha
    simp only [intervalReflection, ContinuousMap.add_apply, ContinuousMap.const_apply]
    linarith [(floorReflection_nonnegative (f - ContinuousMap.const _ a) t).2]
  · have hab := hlh a b rfl rfl
    have hm := capMap_mem (sub_nonneg.mpr hab) (floorReflection (f - ContinuousMap.const _ a)) t
    refine ⟨fun a' ha ↦ ?_, fun b' hb ↦ ?_⟩
    · cases Option.some.inj ha
      simp only [intervalReflection, ContinuousMap.add_apply, ContinuousMap.const_apply]
      linarith [hm.1]
    · cases Option.some.inj hb
      simp only [intervalReflection, ContinuousMap.add_apply, ContinuousMap.const_apply]
      linarith [hm.2]

/-- A floor at most `0` and a cap at least `0` fix the zero path. -/
theorem intervalReflection_zero (lo hi : Option ℝ) (hlo : ∀ a, lo = some a → a ≤ 0)
    (hhi : ∀ b, hi = some b → 0 ≤ b) :
    intervalReflection lo hi (0 : C(HorizonTime H, ℝ)) = 0 := by
  have hfloor : ∀ k : ℝ, 0 ≤ k → floorReflection (ContinuousMap.const (HorizonTime H) k)
      = ContinuousMap.const (HorizonTime H) k := by
    intro k hk
    ext t
    have hz : floorRegulator (ContinuousMap.const (HorizonTime H) k) t = 0 :=
      le_antisymm (floorRegulator_le _ t le_rfl fun s _ ↦ by simpa using hk)
        (floorReflection_nonnegative _ t).1
    change k + floorRegulator _ t = k
    rw [hz, add_zero]
  rcases lo with _ | a <;> rcases hi with _ | b
  · rfl
  · have h := hfloor b (hhi b rfl)
    simp only [intervalReflection, sub_zero, h, sub_self]
  · have h := hfloor (-a) (by linarith [hlo a rfl])
    have e : (0 : C(HorizonTime H, ℝ)) - ContinuousMap.const _ a = ContinuousMap.const _ (-a) := by
      ext; simp
    simp only [intervalReflection, e, h]
    ext; simp
  · have ha := hlo a rfl
    have hb := hhi b rfl
    have h := hfloor (-a) (by linarith)
    have e : (0 : C(HorizonTime H, ℝ)) - ContinuousMap.const _ a = ContinuousMap.const _ (-a) := by
      ext; simp
    simp only [intervalReflection, e, h, capMap_const (c := b - a) (k := -a) (by linarith)
      (by linarith)]
    ext; simp

/-! ### The product over coordinates -/

/-- **The declared boundaries of each coordinate**: an optional floor and an optional cap, a floor
at most `0`, a cap at least `0`, so the zero state is inside every range. -/
structure Boundary (I : Type*) where
  lower : I → Option ℝ
  upper : I → Option ℝ
  lower_nonpos : ∀ i a, lower i = some a → a ≤ 0
  upper_nonneg : ∀ i b, upper i = some b → 0 ≤ b

namespace Boundary

variable {I : Type*}

open Classical in
/-- The Lipschitz constant of the product reflection: four if some coordinate has both a floor
and a cap, two otherwise. -/
def lip (bd : Boundary I) : ℝ≥0 :=
  if ∃ i, (bd.lower i).isSome ∧ (bd.upper i).isSome then 4 else 2

/-- The product reflection: each coordinate at its own floor and cap. -/
def reflection (bd : Boundary I) (f : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, I → ℝ) :=
  ContinuousMap.pi fun i ↦ intervalReflection (bd.lower i) (bd.upper i) (pathCoordinate f i)

/-- **The product reflection is `lip`-Lipschitz and causal** in the sup norm. -/
theorem reflection_error [Fintype I] (bd : Boundary I) (f g : C(HorizonTime H, I → ℝ))
    (t : HorizonTime H) {δ : ℝ} (hd : 0 ≤ δ) (hfg : ∀ s, s ≤ t → ‖f s - g s‖ ≤ δ) :
    ‖bd.reflection f t - bd.reflection g t‖ ≤ bd.lip * δ := by
  classical
  have hlip : 0 ≤ (bd.lip : ℝ) := bd.lip.coe_nonneg
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hlip hd)).mpr fun i ↦ ?_
  have h := intervalReflection_error (bd.lower i) (bd.upper i) (pathCoordinate f i)
    (pathCoordinate g i) t hd fun s hs ↦ by
      simpa [pathCoordinate, Real.norm_eq_abs] using
        (norm_le_pi_norm (f s - g s) i).trans (hfg s hs)
  rw [Real.norm_eq_abs]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hd)
  by_cases hi : (bd.lower i).isSome ∧ (bd.upper i).isSome
  · simp only [hi, and_self, ite_true, lip, show ∃ i, (bd.lower i).isSome ∧ (bd.upper i).isSome
      from ⟨i, hi⟩]
    norm_num
  · simp only [hi, ite_false, lip]
    split_ifs <;> norm_num

/-- The product reflection fixes the zero path. -/
theorem reflection_zero (bd : Boundary I) :
    bd.reflection (0 : C(HorizonTime H, I → ℝ)) = 0 := by
  ext t i
  have hc : pathCoordinate (0 : C(HorizonTime H, I → ℝ)) i = 0 := by ext; rfl
  simp only [reflection, ContinuousMap.pi_eval, hc,
    intervalReflection_zero _ _ (bd.lower_nonpos i) (bd.upper_nonneg i)]
  rfl

/-- Every coordinate of the product reflection keeps to its declared range, when each floor is at
most the cap. -/
theorem reflection_mem (bd : Boundary I) (hbd : ∀ i a b, bd.lower i = some a → bd.upper i = some b →
    a ≤ b) (f : C(HorizonTime H, I → ℝ)) (t : HorizonTime H) (i : I) :
    (∀ a, bd.lower i = some a → a ≤ bd.reflection f t i) ∧
      (∀ b, bd.upper i = some b → bd.reflection f t i ≤ b) :=
  intervalReflection_mem (bd.lower i) (bd.upper i) (hbd i) (pathCoordinate f i) t

variable [Fintype I]

/-- **Reflection at declared floors and caps**, as a reflection of paths. -/
def pathReflection (bd : Boundary I) : PathReflection I where
  map := bd.reflection
  lip := bd.lip
  error f g t _ hd h := bd.reflection_error f g t hd h
  map_zero := bd.reflection_zero

/-- A reflected path keeps each coordinate within its declared floor and cap. -/
theorem reflectPath_mem (bd : Boundary I)
    (hbd : ∀ i a b, bd.lower i = some a → bd.upper i = some b → a ≤ b) (T : ℝ≥0)
    (p : ℝ≥0 → I → ℝ) (t : ℝ≥0) (i : I) :
    (∀ a, bd.lower i = some a → a ≤ reflectPath bd.pathReflection T p t i) ∧
      (∀ b, bd.upper i = some b → reflectPath bd.pathReflection T p t i ≤ b) := by
  by_cases hp : Continuous p
  · rw [reflectPath_of_continuous _ T hp]
    exact bd.reflection_mem hbd _ _ i
  · simp only [reflectPath, hp, ↓reduceDIte, Pi.zero_apply]
    exact ⟨fun a ha ↦ bd.lower_nonpos i a ha, fun b hb ↦ bd.upper_nonneg i b hb⟩

end Boundary

namespace ItoFiltration.LocalCoeff

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} [Fintype I] [Fintype J] [IsProbabilityMeasure μ]

/-- **The reflected equation at declared floors and caps.** For coefficients Lipschitz on bounded
sets and of linear growth (C1), each coordinate reflected at its declared floor and cap (floors at
most `0`, caps at least `0`, each floor at most its cap), every null set known at time `0` and a
start known at time `0` and in `L²`: the equation has a solution on `[0,T]`, every solution is
almost surely equal to it at all times, its squared running maximum has mean at most the moment
constant of the reflection's constant, and at every time every coordinate lies within its declared
floor and cap. -/
theorem exists_unique_solution_boundary (c : LocalCoeff ℱ I J) {T : ℝ≥0}
    (hB : BrownianFiltration μ ℱ B) (bd : Boundary I)
    (hbd : ∀ i a b, bd.lower i = some a → bd.upper i = some b → a ≤ b)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) {x₀ : Ω → I → ℝ}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) :
    ∃ X : ℝ≥0 → Ω → I → ℝ, c.IsSolution (μ := μ) (T := T) B bd.pathReflection x₀ X ∧
      (∀ X', c.IsSolution (μ := μ) (T := T) B bd.pathReflection x₀ X' →
        ∀ᵐ ω ∂μ, ∀ t, X' t ω = X t ω) ∧
      ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ 2 ∂μ ≤ c.momentConst bd.pathReflection μ T x₀ ∧
      ∀ᵐ ω ∂μ, ∀ t i, (∀ a, bd.lower i = some a → a ≤ X t ω i) ∧
        (∀ b, bd.upper i = some b → X t ω i ≤ b) := by
  obtain ⟨X, hX, huniq, hmom⟩ := c.exists_unique_solution (T := T) hB bd.pathReflection hnull hx₀
    hx₀2
  refine ⟨X, hX, huniq, hmom, ?_⟩
  obtain ⟨-, -, hm, heq⟩ := hX
  filter_upwards [heq] with ω hω t i
  rw [hω t]
  exact bd.reflectPath_mem hbd T _ t i

end ItoFiltration.LocalCoeff

end
end MindFormal
