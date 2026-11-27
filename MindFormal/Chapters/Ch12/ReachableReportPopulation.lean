import MindFormal.Chapters.Ch12.ReportMeans
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
set_option maxHeartbeats 2000000 in
-- Expand the finite reporting and population integrals in one shared derivation.
/-- PF1.8 from the repaired reachable-history report, for every declared
preparation measure and bounded failure recording. No native chance is supplied. -/
theorem reachable_report_population {Prep : Type*} [MeasurableSpace Prep] (ρ : Measure Prep)
    (E : (p : Prep) → StateExperiment Ω N n T Λ J)
    (H : (p : Prep) → ℝ≥0)
    (hH : (p : Prep) → (H p) ≤ (E p).horizon)
    (stream : (p : Prep) → Set Ω)
    (hstream : (p : Prep) → MeasurableSet (stream p))
    (failure : (p : Prep) → ℝ)
    (hmass : (p : Prep) → 1-(failure p) ≤ (E p).ground.μ.real (stream p))
    (X Xr rw rv KW Kv bx bW bv lam : (p : Prep) → ℝ)
    (allowance loading : (p : Prep) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (p : Prep) → ∀ c, 0 < (allowance p) c)
    (hax : (p : Prep) → ∀ i, (allowance p) (.inr (.inl i)) ≤ (bx p))
    (haW : (p : Prep) → ∀ i j, (allowance p) (.inl (i,j)) ≤ (bW p))
    (hav : (p : Prep) → ∀ i b a, (allowance p) (.inr (.inr (.inl (i,b,a)))) ≤ (bv p))
    (htrace : (p : Prep) → (X p) ≤ (Xr p))
    (htrace0 : (p : Prep) → ∀ ω ∈ (stream p), ∀ i l, mindTrace ((E p).start.state ω).val i l ≤ (Xr p))
    (hrate : (p : Prep) → ∀ l, (E p).mind.drift.rate l ≤ (lam p))
    (hKW : (p : Prep) → 0 ≤ (KW p))
    (hKv : (p : Prep) → 0 ≤ (Kv p))
    (relation : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (H p), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s (.inl (i,j))| ≤ (KW p))
    (value : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (H p), ∀ s,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E p).mind.drift (((E p).supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv p))
    (amplitude : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (H p), ∀ s,
      PhysicalMindState s → InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E p).mind.amplitude (s,((E p).supportHistory ω).input t,q) c j)^2 ≤ (loading p) c^2)
    (hcloseW : (p : Prep) → (KW p)*(H p)+(bW p) < (rw p))
    (hclosev : (p : Prep) → (Kv p)*(H p)+(bv p) < (rv p))
    (hclosex : (p : Prep) → ∀ ω ∈ (stream p), ∀ i,
      max (mindActivity ((E p).start.state ω).val i) (1-(E p).mind.drift.activity.g)+2*(bx p) ≤ (X p))
    (cells : (p : Prep) → ℕ)
    (cut : (p : Prep) → ℕ → ℝ)
    (ordered : (p : Prep) → Monotone (cut p))
    (first : (p : Prep) → (cut p) 0=0)
    (last : (p : Prep) → (cut p) (cells p)=(H p))
    (load loadError : (p : Prep) → ℕ → Fin N → ℝ)
    (hload : (p : Prep) → ∀ k i, 0 ≤ (load p) k i)
    (start startError : (p : Prep) → Fin N → ℝ)
    (hinitial : (p : Prep) → ∀ ω ∈ (stream p), ∀ i, |mindActivity ((E p).start.state ω).val i-(start p) i| ≤ (startError p) i)
    (support : (p : Prep) → ∀ ω ∈ (stream p), ∀ k < (cells p), ∀ t ∈ Ioo ((cut p) k) ((cut p) (k+1)),
      ∀ s, InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs (E p).mind.drift (((E p).supportHistory ω).input t) q s i-(load p) k i| ≤ (loadError p) k i)
    (slot : (p : Prep) → Ω → ℕ)
    (on w : (p : Prep) → Fin N)
    (band : (p : Prep) → Set (Fin N))
    (ell : (p : Prep) → Fin N → ℝ)
    (score scoreError : (p : Prep) → ℝ → Fin N → ℝ)
    (L U d low high π : (p : Prep) → ℝ)
    (χ : ℝ)
    (hχ : 0 < χ)
    (hL : (p : Prep) → 0 ≤ (L p))
    (hLU : (p : Prep) → (L p) ≤ (U p))
    (hU : (p : Prep) → (U p) ≤ (H p))
    (read : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (0 : ℝ) (H p), ∀ s : PhysicalState N n T Λ,
      InCorridorBox ((E p).start.state ω).val (X p) (Xr p) (rw p) (rv p) s.val → ∀ j,
      |(E p).mind.reads.output (physicalReadState j s)-(score p) t j| ≤ (scoreError p) t j)
    (release : (p : Prep) → ∀ ω ∈ (stream p), (((E p).supportHistory ω).native (H p) false).release ((slot p) ω) ∈ Icc (0 : ℝ) (U p))
    (before : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Ico (0 : ℝ) (L p),
      (((E p).supportHistory ω).native (H p) false).release ((slot p) ω) ≤ t → ∀ j,
      (E p).mind.reads.outputs j=true → (score p) t j+(scoreError p) t j < (E p).mind.reads.actionBar)
    (hw : (p : Prep) → (E p).mind.reads.outputs (w p)=true)
    (qualifies : (p : Prep) → (E p).mind.reads.actionBar ≤ (score p) (U p) (w p)-(scoreError p) (U p) (w p))
    (outside : (p : Prep) → ∀ t ∈ Icc (L p) (U p), ∀ j, (E p).mind.reads.outputs j=true → j ∉ (band p) →
      (score p) t j+(scoreError p) t j < (E p).mind.reads.actionBar ∨
      ∃ i ∈ (band p), (E p).mind.reads.outputs i=true ∧ (score p) t j+(scoreError p) t j < (score p) t i-(scoreError p) t i)
    (bridge : (p : Prep) → ∀ ω ∈ (stream p), ∀ t ∈ Icc (L p) (U p), ∀ j ∈ (band p),
      (E p).supportRecord (H p) false ((slot p) ω) ω=(t,Sum.inl j) →
      |(ell p) j-((E p).supportHistory ω).x t (on p)/χ| ≤ (d p))
    (low_bound : (p : Prep) → ∀ t ∈ Icc (L p) (U p), (low p) ≤
      (piecewiseComparison (E p).mind.activity.ν ((start p) (on p)) (cut p)
        (fun k ↦ normalizedTarget (E p).mind.activity.σ (E p).mind.activity.g ((load p) k) (on p)) (cells p) t -
       (Real.exp (-(E p).mind.activity.ν*t)*(startError p) (on p)+
        ∑ k ∈ Finset.range (cells p), comparisonWeight (E p).mind.activity.ν t ((cut p) k) ((cut p) (k+1))*
          comparisonTargetError (E p).mind.activity.σ ((load p) k) ((loadError p) k) (on p)+
        2*(allowance p) (.inr (.inl (on p)))))/χ)
    (high_bound : (p : Prep) → ∀ t ∈ Icc (L p) (U p),
      (piecewiseComparison (E p).mind.activity.ν ((start p) (on p)) (cut p)
        (fun k ↦ normalizedTarget (E p).mind.activity.σ (E p).mind.activity.g ((load p) k) (on p)) (cells p) t +
       (Real.exp (-(E p).mind.activity.ν*t)*(startError p) (on p)+
        ∑ k ∈ Finset.range (cells p), comparisonWeight (E p).mind.activity.ν t ((cut p) k) ((cut p) (k+1))*
          comparisonTargetError (E p).mind.activity.σ ((load p) k) ((loadError p) k) (on p)+
        2*(allowance p) (.inr (.inl (on p)))))/χ ≤ (high p))
    (labels : (p : Prep) → ∀ j ∈ (band p), (ell p) j ∈ Icc (0 : ℝ) 1)
    (fallback Hdone : Prep → Ω → ℝ)
    (hQmeas : ∀ p, AEStronglyMeasurable ((fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p) (E p).ground.μ)
    (hQ : ∀ p ω, (fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∈ Icc (0 : ℝ) 1)
    (hmean : Integrable (fun p ↦ ∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ρ)
    (hπ : Integrable π ρ) (hdone : ∀ p, (∫ ω,Hdone p ω ∂(E p).ground.μ)=π p)
    (hlo : Integrable (fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*max 0 (low p-d p)-π p) ρ) (hhi : Integrable (fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*min 1 (high p+d p)+(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p-π p) ρ) :
    (∀ p, (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*max 0 (low p-d p) ≤ ∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ ∧
      (∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ≤ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*min 1 (high p+d p)+(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p) ∧
    (∫ p,(fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*max 0 (low p-d p)-π p) p ∂ρ) ≤ ((∫ p,(∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)-∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) ∧ ((∫ p,(∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)-∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) ≤ (∫ p,(fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*min 1 (high p+d p)+(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p-π p) p ∂ρ) ∧
    (0 < (∫ p,(fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*max 0 (low p-d p)-π p) p ∂ρ) → 0 < ((∫ p,(∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)-∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ)) ∧
    ((∫ p,(fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*min 1 (high p+d p)+(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p-π p) p ∂ρ) < 0 → ((∫ p,(∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)-∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) < 0) ∧
    ((∫ p,(fun p ↦ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*min 1 (high p+d p)+(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p-π p) p ∂ρ) ≤ 0 → ((∫ p,(∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ∂ρ)-∫ p,(∫ ω,Hdone p ω ∂(E p).ground.μ) ∂ρ) ≤ 0) := by
  have individual (p : Prep) : (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*max 0 (low p-d p) ≤ ∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ ∧
      (∫ ω,(fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p ω ∂(E p).ground.μ) ≤ (1-(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p)*min 1 (high p+d p)+(fun p ↦ min 1 (failure p+∑ c ∈ Finset.univ.filter (fun c ↦ loading p c ≠ 0), 2*Real.exp (-(allowance p c^2/(2*loading p c^2*H p))))) p := by
    let : IsProbabilityMeasure (E p).ground.μ := (E p).ground.probability
    obtain ⟨good,hm,_,hmass,hg⟩ := reachable_report_transfer (E p) (H p) (hH p) (stream p) (hstream p) (failure p) (hmass p) (X p) (Xr p) (rw p) (rv p) (KW p) (Kv p) (bx p) (bW p) (bv p) (lam p) (allowance p) (loading p) (ha p) (hax p) (haW p) (hav p) (htrace p) (htrace0 p) (hrate p) (hKW p) (hKv p) (relation p) (value p) (amplitude p) (hcloseW p) (hclosev p) (hclosex p) (cells p) (cut p) (ordered p) (first p) (last p) (load p) (loadError p) (hload p) (start p) (startError p) (hinitial p) (support p) (slot p) (on p) (w p) (band p) (ell p) (score p) (scoreError p) (L p) (U p) χ (d p) (low p) (high p) (π p) hχ (hL p) (hLU p) (hU p) (read p) (release p) (before p) (hw p) (qualifies p) (outside p) (bridge p) (low_bound p) (high_bound p) (labels p)
    have hQi : Integrable ((fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p) (E p).ground.μ :=
      (integrable_const (1 : ℝ)).mono' (hQmeas p) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (hQ p ω).1]; exact (hQ p ω).2)
    apply report_mean_bounds (E p).ground.μ ((fun p ω ↦ match ((E p).supportRecord (H p) false (slot p ω) ω).2 with | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) p) hQi (hQ p) good hm hmass
      (le_max_left _ _) (min_le_left _ _)
    intro ω hω
    obtain ⟨t,_,j,_,he,hl,hu,_,_⟩ := (hg ω hω).2
    change (match ((E p).supportRecord (H p) false (slot p ω) ω).2 with
      | Sum.inl j => ell p j | Sum.inr _ => fallback p ω) ∈ _
    rw [he]
    exact ⟨hl,hu⟩
  have hl := integral_mono hlo (hmean.sub hπ)
    (fun p ↦ sub_le_sub_right (individual p).1 (π p))
  have hu := integral_mono (hmean.sub hπ) hhi
    (fun p ↦ sub_le_sub_right (individual p).2 (π p))
  simp only [Pi.sub_apply] at hl hu
  rw [integral_sub hmean hπ] at hl hu
  have hid : (fun p ↦ ∫ ω,Hdone p ω ∂(E p).ground.μ)=π := funext hdone
  rw [hid]
  exact ⟨individual,hl,hu,fun h ↦ h.trans_le hl,fun h ↦ hu.trans_lt h,fun h ↦ hu.trans h⟩

end
end MindFormal
