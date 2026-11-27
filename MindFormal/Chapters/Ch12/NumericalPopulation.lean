import MindFormal.Chapters.Ch12.NumericalDistribution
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

/-- Integrate AN7--AN9's derived native winner on any measurable certified
subset of complete preparations. Uncertified mass contributes zero, and all
native deferrals remain outside both numerical sides. -/
theorem pending_numerical_population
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
    (ρ : Measure Prep) (side : Set (Fin N))
    (hweight : Integrable (fun p ↦ if p ∈ certified ∧ w p ∈ side then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ρ)
    (hstat : Integrable (fun p ↦ (E p).ground.μ.real (numericalSide (E p) (H p) (numbers p) (after p) side)) ρ) :
    (∫ p, (if p ∈ certified ∧ w p ∈ side then 1-min 1 ((failure p)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading p) c ≠ 0), 2*Real.exp (-((allowance p) c^2/(2*(loading p) c^2*(H p))))) else 0) ∂ρ) ≤
      ∫ p, (E p).ground.μ.real (numericalSide (E p) (H p) (numbers p) (after p) side) ∂ρ := by
  apply integral_mono hweight hstat
  intro p
  dsimp only
  split_ifs with h
  · have hp := h.1
    obtain ⟨good,_,_,mass,win⟩ := pending_numerical_transfer (E p) (H p) (hH p hp) (numbers p) (after p) (stream p) (hstream p hp) (failure p) (hmass p hp) (X p) (Xr p) (rw p) (rv p) (KW p) (Kv p) (bx p) (bW p) (bv p) (lam p) (allowance p) (loading p) (ha p hp) (hax p hp) (haW p hp) (hav p hp) (htrace p hp) (htrace0 p hp) (hrate p hp) (hKW p hp) (hKv p hp) (relation p hp) (value p hp) (amplitude p hp) (hcloseW p hp) (hclosev p hp) (hclosex p hp) (start p) (startError p) (initial p hp) (Z p) (d p) (hZ p hp) (reference_integrable p hp) (error_integrable p hp) (support p hp) (vstart p) (valueError p) (initial_value p hp) (Lx p) (Lv p) (hLx p hp) (hLv p hp) (score p) (read p hp) (w p) (hw p hp) (outputs p hp) (release p hp) (qualifies p hp) (rivals p hp)
    let : IsProbabilityMeasure (E p).ground.μ := (E p).ground.probability
    apply mass.trans (measureReal_mono (fun ω hω ↦ ?_))
    obtain ⟨t,_,_,hit,_⟩ := (win ω hω).2
    refine ⟨w p,⟨hw p hp,h.2⟩,?_⟩
    rw [hit]
  · exact measureReal_nonneg

end
end MindFormal.Judgment
