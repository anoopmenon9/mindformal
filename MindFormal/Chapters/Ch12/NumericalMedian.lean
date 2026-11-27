import MindFormal.Chapters.Ch12.NumericalPopulation
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Judgment
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω Prep : Type*} [MeasurableSpace Ω] [MeasurableSpace Prep]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- AN10 over complete preparation distributions. Every individual probability
bound is derived from the primitive pending-score hypotheses. Uncertified
preparations and original native deferrals remain in the report denominator. -/
theorem pending_numerical_medians
    (certified : Set Prep)
    (E : (p : Prep) → StateExperiment Ω N n T Λ J)
    (H : (p : Prep) → ℝ≥0)
    (hH : (p : Prep) → p ∈ certified → (H p) ≤ (E p).horizon)
    (numbers : (p : Prep) → Set (Fin N))
    (after : (p : Prep) → ℝ)
    (stream : (p : Prep) → Set Ω)
    (hstream : (p : Prep) → p ∈ certified → MeasurableSet (stream p))
    (failure : (p : Prep) → ℝ)
    (hmass : (p : Prep) → p ∈ certified → 1-(failure p) ≤ (E p).ground.μ.real (stream p))
    (X Xr rw rv KW Kv bx bW bv lam : (p : Prep) → ℝ)
    (allowance loading : (p : Prep) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (p : Prep) → p ∈ certified → ∀ c, 0 < (allowance p) c)
    (hax : (p : Prep) → p ∈ certified → ∀ i, (allowance p) (.inr (.inl i)) ≤ (bx p))
    (haW : (p : Prep) → p ∈ certified → ∀ i j, (allowance p) (.inl (i,j)) ≤ (bW p))
    (hav : (p : Prep) → p ∈ certified → ∀ i b a, (allowance p) (.inr (.inr (.inl (i,b,a)))) ≤ (bv p))
    (htrace : (p : Prep) → p ∈ certified → (X p) ≤ (Xr p))
    (htrace0 : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ i l, mindTrace ((E p).start.state ω).val i l ≤ (Xr p))
    (hrate : (p : Prep) → p ∈ certified → ∀ l, (E p).mind.drift.rate l ≤ (lam p))
    (hKW : (p : Prep) → p ∈ certified → 0 ≤ (KW p))
    (hKv : (p : Prep) → p ∈ certified → 0 ≤ (Kv p))
    (relation : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s (.inl (i,j))| ≤ (KW p))
    (value : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv p))
    (amplitude : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω), ∀ s,
      PhysicalMindState s → InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E p).mind.amplitude (s,((E p).supportHistory ω).input t,q) c j)^2 ≤ (loading p) c^2)
    (hcloseW : (p : Prep) → p ∈ certified → (KW p)*(H p)+(bW p) < (rw p))
    (hclosev : (p : Prep) → p ∈ certified → (Kv p)*(H p)+(bv p) < (rv p))
    (hclosex : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ i,
      max (mindActivity ((E p).start.state ω).val i) (1-(E p).mind.drift.activity.g)+2*(bx p) ≤ (X p))
    (start startError : (p : Prep) → Fin N → ℝ)
    (initial : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ i,
      |mindActivity ((E p).start.state ω).val i-(start p) i| ≤ (startError p) i)
    (Z d : (p : Prep) → ℝ → Fin N → ℝ)
    (hZ : (p : Prep) → p ∈ certified → ∀ t ∈ Icc (0:ℝ) (H p), ∀ i, 0 ≤ (Z p) t i)
    (reference_integrable : (p : Prep) → p ∈ certified → ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget (E p).mind.activity.σ (E p).mind.activity.g ((Z p) t) i) volume 0 (H p))
    (error_integrable : (p : Prep) → p ∈ certified → ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError (E p).mind.activity.σ ((Z p) t) ((d p) t) i) volume 0 (H p))
    (support : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω),
      ∀ s, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs (E p).mind.drift (((E p).supportHistory ω).input t) q s i-(Z p) t i| ≤ (d p) t i)
    (vstart valueError : (p : Prep) → Fin N → Fin n → T → ℝ)
    (initial_value : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ i b a,
      |mindValue ((E p).start.state ω).val i b a-(vstart p) i b a| ≤ (valueError p) i b a)
    (Lx : (p : Prep) → Fin N → ℝ)
    (Lv : (p : Prep) → Fin N → Fin n → T → ℝ)
    (hLx : (p : Prep) → p ∈ certified → ∀ i, 0 ≤ (Lx p) i)
    (hLv : (p : Prep) → p ∈ certified → ∀ i b a, 0 ≤ (Lv p) i b a)
    (score : (p : Prep) → ℝ → Fin N → ℝ)
    (read : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0:ℝ) (numericalStop (E p) (H p) (numbers p) (after p) ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s.val → ∀ i,
      |(E p).mind.reads.output (physicalReadState i s)-(score p) t i| ≤
        (Lx p) i*|mindActivity s.val i-pendingReference (E p) (start p) (Z p) i t|+
          ∑ b, ∑ a, (Lv p) i b a*|mindValue s.val i b a-(vstart p) i b a|)
    (w : (p : Prep) → Fin N)
    (hw : (p : Prep) → p ∈ certified → (w p) ∈ (numbers p))
    (outputs : (p : Prep) → p ∈ certified → ∀ j ∈ (numbers p), (E p).mind.reads.outputs j=true)
    (release : (p : Prep) → p ∈ certified → ∀ ω ∈ (stream p),
      (((E p).supportHistory ω).native (H p) false).release
        (firstNumberIndex (((E p).supportHistory ω).native (H p) false) (numbers p) (after p)) ≤ (H p))
    (qualifies : (p : Prep) → p ∈ certified → (E p).mind.reads.actionBar < (score p) (H p) (w p)-
      pendingScoreBill (E p) (startError p) (Z p) (d p) (allowance p) (valueError p) (Kv p) (Lx p) (Lv p) (w p) (H p))
    (rivals : (p : Prep) → p ∈ certified → ∀ t ∈ Icc (after p) (H p), ∀ j ∈ (numbers p), j ≠ (w p) →
      (score p) t j+pendingScoreBill (E p) (startError p) (Z p) (d p) (allowance p) (valueError p) (Kv p) (Lx p) (Lv p) j t <
        (E p).mind.reads.actionBar)
    (ρ : Bool → Measure Prep) (population : ∀ a, IsProbabilityMeasure (ρ a))
    (ell : Fin N → ℝ) (z : ℝ)
    (weights : ∀ (a : Bool) (side : Set (Fin N)), Integrable (fun p ↦ if p ∈ certified ∧ w p ∈ side then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) (ρ a))
    (statistics : ∀ (a : Bool) (side : Set (Fin N)), Integrable
      (fun p ↦ (E p).ground.μ.real (numericalSide (E p) (H p) (numbers p) (after p) side)) (ρ a))
    (low : 1/2 < ∫ p, (if p ∈ certified ∧ ell (w p) ≤ z then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ false)
    (high : 1/2 < ∫ p, (if p ∈ certified ∧ z < ell (w p) then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ true) :
    let F := fun a u ↦ ∫ p, (E p).ground.μ.real
      (numericalSide (E p) (H p) (numbers p) (after p) {i | ell i ≤ u}) ∂ρ a
    let R := fun a ↦ ∫ p, (E p).ground.μ.real
      (numericalSide (E p) (H p) (numbers p) (after p) univ) ∂ρ a
    let L := fun a u ↦ ∫ p, (if p ∈ certified ∧ ell (w p) ≤ u then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ a
    let U := fun a u ↦ ∫ p, (if p ∈ certified ∧ u < ell (w p) then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ a
    (∀ a u, 0 < R a → L a u ≤ F a u/R a ∧ F a u/R a ≤ 1-U a u) ∧
      0 < R false ∧ 0 < R true ∧
      ∀ ml mh, (1/2 ≤ F false ml/R false) →
        (∀ y < ml, F false y/R false < 1/2) →
        (1/2 ≤ F true mh/R true) → (∀ y < mh, F true y/R true < 1/2) →
        ml ≤ z ∧ z < mh := by
  dsimp only
  let F := fun a u ↦ ∫ p, (E p).ground.μ.real
    (numericalSide (E p) (H p) (numbers p) (after p) {i | ell i ≤ u}) ∂ρ a
  let R := fun a ↦ ∫ p, (E p).ground.μ.real
    (numericalSide (E p) (H p) (numbers p) (after p) univ) ∂ρ a
  let A := fun a u ↦ ∫ p, (E p).ground.μ.real
    (numericalSide (E p) (H p) (numbers p) (after p) {i | u < ell i}) ∂ρ a
  let L := fun a u ↦ ∫ p, (if p ∈ certified ∧ ell (w p) ≤ u then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ a
  let U := fun a u ↦ ∫ p, (if p ∈ certified ∧ u < ell (w p) then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ a
  have lower (a : Bool) (side : Set (Fin N)) :=
    pending_numerical_population certified E H hH numbers after stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex start startError initial Z d hZ reference_integrable error_integrable support vstart valueError initial_value Lx Lv hLx hLv score read w hw outputs release qualifies rivals (ρ a) side (weights a side) (statistics a side)
  have hL (a : Bool) (u : ℝ) : L a u ≤ F a u := lower a {i | ell i ≤ u}
  have hU (a : Bool) (u : ℝ) : U a u ≤ A a u := lower a {i | u < ell i}
  have nonnegF (a : Bool) (u : ℝ) : 0 ≤ F a u := integral_nonneg (fun _ ↦ measureReal_nonneg)
  have nonnegA (a : Bool) (u : ℝ) : 0 ≤ A a u := integral_nonneg (fun _ ↦ measureReal_nonneg)
  have split (a : Bool) (u : ℝ) : F a u+A a u=R a := by
    rw [← integral_add (statistics a _) (statistics a _)]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun p ↦
      numericalSide_split (E p) (H p) (numbers p) (after p) ell u))
  have bounded (a : Bool) : R a ≤ 1 := by
    let := population a
    calc
      R a ≤ ∫ _, (1:ℝ) ∂ρ a := integral_mono (statistics a univ) (integrable_const 1) (fun p ↦ by
        let := (E p).ground.probability
        exact measureReal_le_one)
      _ = 1 := by simp
  have conditional (a : Bool) (u : ℝ) (hr : 0 < R a) :
      L a u ≤ F a u/R a ∧ F a u/R a ≤ 1-U a u := by
    have hf := nonnegF a u
    have ha := nonnegA a u
    have hs := split a u
    have hb := bounded a
    have hl := mul_le_mul_of_nonneg_right (hL a u) hr.le
    have hu := mul_le_mul_of_nonneg_right (hU a u) hr.le
    have hfr := mul_le_mul_of_nonneg_left hb hf
    have har := mul_le_mul_of_nonneg_left hb ha
    constructor
    · exact (le_div_iff₀ hr).mpr (by nlinarith)
    · exact (div_le_iff₀ hr).mpr (by nlinarith)
  have mono (a : Bool) : Monotone (F a) := by
    intro u v huv
    exact integral_mono (statistics a _) (statistics a _) (fun p ↦ by
      let := (E p).ground.probability
      exact measureReal_mono (numericalSide_mono (E p) (H p) (numbers p) (after p)
        (fun _ hi ↦ hi.trans huv)))
  have hp0 : 0 < R false := by
    have := hL false z
    have := nonnegA false z
    have := split false z
    change 1/2 < L false z at low
    linarith
  have hp1 : 0 < R true := by
    have := hU true z
    have := nonnegF true z
    have := split true z
    change 1/2 < U true z at high
    linarith
  refine ⟨conditional,hp0,hp1,?_⟩
  intro ml mh _ hml hmh _
  have hlo := (conditional false z hp0).1
  have hhi := (conditional true z hp1).2
  change 1/2 < L false z at low
  change 1/2 < U true z at high
  constructor
  · by_contra hn
    exact (not_lt_of_ge (low.le.trans hlo)) (hml z (lt_of_not_ge hn))
  · by_contra hn
    have hh := div_le_div_of_nonneg_right (mono true (le_of_not_gt hn)) hp1.le
    linarith

end
end MindFormal.Judgment
