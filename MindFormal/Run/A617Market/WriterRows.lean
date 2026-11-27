import MindFormal.Run.A617Market.Occupation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Market
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def receivedGain (a : A) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let d := (E.observed.member a).drift
  d.gain (fun v b ↦ |assembledResidual d (E.observed.input t ω a) (E.observed.path a t ω) v b|)

def rowForce (a : A) (i j : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let d := (E.observed.member a).drift
  let s := E.observed.path a t ω
  receivedGain E a t ω*d.presence (mindTrace s j)*
    ((1-d.β)*d.drive (E.observed.input t ω a i) (E.observed.rawMode t ω a i) (mindValue s i)+
      d.β*mindActivity s i)

def rowMatrix (a : A) (i j k : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let d := (E.observed.member a).drift
  let s := E.observed.path a t ω
  receivedGain E a t ω*((1-d.β)*d.presence (mindTrace s j)*mindActivity s k+
    if k=j then d.β*mindActivity s i else 0)

omit [Countable J] in
theorem full_row_writer (a : A) (i j : Fin (N a)) (t : ℝ≥0) (ω : Ω) :
    writer E a t ω (.inl (i,j))=rowForce E a i j t ω-
      ∑ k, rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k := by
  have he : (∑ k, rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k)=
      receivedGain E a t ω*((1-(E.observed.member a).drift.β)*
        (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) j)*
        (∑ k, mindRelation (E.observed.path a t ω) i k*mindActivity (E.observed.path a t ω) k)+
        (E.observed.member a).drift.β*mindActivity (E.observed.path a t ω) i*
          mindRelation (E.observed.path a t ω) i j) := by
    have hexp k : rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k=
        (receivedGain E a t ω*(1-(E.observed.member a).drift.β)*
          (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) j))*
          (mindRelation (E.observed.path a t ω) i k*mindActivity (E.observed.path a t ω) k)+
        (if k=j then receivedGain E a t ω*(E.observed.member a).drift.β*
          mindActivity (E.observed.path a t ω) i*mindRelation (E.observed.path a t ω) i j else 0) := by
      unfold rowMatrix
      split_ifs with hk
      · subst k
        ring
      · ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq']
    simp only [Finset.mem_univ,ite_true]
    ring
  rw [he]
  dsimp [writer,assembledDrift,rowForce,receivedGain]
  ring

omit [IsProbabilityMeasure μ] in
theorem OccupationIntegrable.const_mul {τ : Ω → ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hf : OccupationIntegrable (μ := μ) τ f) (c : ℝ) :
    OccupationIntegrable (μ := μ) τ (fun t ω ↦ c*f t ω) := by
  refine ⟨hf.time.mono fun ω hω ↦ hω.const_mul c,?_⟩
  simpa only [integral_const_mul] using hf.outer.const_mul c

omit [IsProbabilityMeasure μ] in
theorem OccupationIntegrable.sub {τ : Ω → ℝ≥0} {f g : ℝ≥0 → Ω → ℝ}
    (hf : OccupationIntegrable (μ := μ) τ f) (hg : OccupationIntegrable (μ := μ) τ g) :
    OccupationIntegrable (μ := μ) τ (fun t ω ↦ f t ω-g t ω) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.time,hg.time] with ω hf hg
    exact hf.sub hg
  · apply (hf.outer.sub hg.outer).congr
    filter_upwards [hf.time,hg.time] with ω hf hg
    exact (integral_sub hf hg).symm

omit [IsProbabilityMeasure μ] in
theorem occupation_sum {C : Type*} [Fintype C] (τ : Ω → ℝ≥0)
    (f : C → ℝ≥0 → Ω → ℝ) (hf : ∀ k, OccupationIntegrable (μ := μ) τ (f k)) :
    occupation (μ := μ) τ (fun t ω ↦ ∑ k, f k t ω)=
      ∑ k, occupation (μ := μ) τ (f k) := by
  unfold occupation
  have he : (fun ω ↦ ∫ s in Ioc 0 (τ ω), ∑ k, f k s ω ∂timeMeasure)=ᵐ[μ]
      fun ω ↦ ∑ k, ∫ s in Ioc 0 (τ ω), f k s ω ∂timeMeasure := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hf k).time] with ω hω
    exact integral_finsetSum _ (fun k _ ↦ hω k)
  rw [integral_congr_ae he,integral_finsetSum _ (fun k _ ↦ (hf k).outer),Finset.sum_div]

omit [IsProbabilityMeasure μ] in
theorem occupation_covariance (τ : Ω → ℝ≥0) (f g : ℝ≥0 → Ω → ℝ)
    (hf : OccupationIntegrable (μ := μ) τ f)
    (hfg : OccupationIntegrable (μ := μ) τ (fun t ω ↦ f t ω*g t ω)) :
    occupation (μ := μ) τ (fun t ω ↦ f t ω*g t ω)=
      occupation (μ := μ) τ f*occupation (μ := μ) τ g+
        occupation (μ := μ) τ (fun t ω ↦ f t ω*(g t ω-occupation (μ := μ) τ g)) := by
  have he : (fun t ω ↦ f t ω*(g t ω-occupation (μ := μ) τ g))=
      fun t ω ↦ f t ω*g t ω-occupation (μ := μ) τ g*f t ω := by
    funext t ω
    ring
  rw [he,occupation_sub τ _ _ hfg (hf.const_mul _),occupation_const_mul]
  ring

omit [Countable J] in
theorem relation_occupation (τ : Ω → ℝ≥0) (a : A) (i j : Fin (N a))
    (h : StationaryCoordinate E τ a (.inl (i,j)))
    (hl : (E.normal.range a).lower (.inl (i,j))=none)
    (hu : (E.normal.range a).upper (.inl (i,j))=none)
    (hF : OccupationIntegrable (μ := μ) τ (rowForce E a i j))
    (hP : OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k)) :
    occupation (μ := μ) τ (rowForce E a i j)+innovationRate E τ a (.inl (i,j))=
      occupation (μ := μ) τ
        (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k) := by
  have hb := occupation_balance E τ a (.inl (i,j)) h.initial h.drift h.push h.innovation h.law
  simp_rw [full_row_writer] at hb
  rw [pushRate_absent E τ a _ hl hu,add_zero,occupation_sub τ _ _ hF hP] at hb
  linarith

omit [Countable J] in
/-- Entrywise covariance correction retains the entire gain-weighted matrix. -/
theorem relation_covariance (τ : Ω → ℝ≥0) (a : A) (i j : Fin (N a))
    (h : StationaryCoordinate E τ a (.inl (i,j)))
    (hl : (E.normal.range a).lower (.inl (i,j))=none)
    (hu : (E.normal.range a).upper (.inl (i,j))=none)
    (hF : OccupationIntegrable (μ := μ) τ (rowForce E a i j))
    (hP : OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ ∑ k, rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k))
    (hH : ∀ k, OccupationIntegrable (μ := μ) τ (rowMatrix E a i j k))
    (hHW : ∀ k, OccupationIntegrable (μ := μ) τ
      (fun t ω ↦ rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k)) :
    occupation (μ := μ) τ (rowForce E a i j)+innovationRate E τ a (.inl (i,j))=
      (∑ k, occupation (μ := μ) τ (rowMatrix E a i j k)*
        occupation (μ := μ) τ (fun t ω ↦ mindRelation (E.observed.path a t ω) i k))+
      ∑ k, occupation (μ := μ) τ (fun t ω ↦ rowMatrix E a i j k t ω*
        (mindRelation (E.observed.path a t ω) i k-
          occupation (μ := μ) τ (fun u ξ ↦ mindRelation (E.observed.path a u ξ) i k))) := by
  rw [relation_occupation E τ a i j h hl hu hF hP,occupation_sum τ _ hHW]
  simp_rw [occupation_covariance τ _ _ (hH _) (hHW _)]
  exact Finset.sum_add_distrib

omit [Countable J] in
/-- Every kind and horizon, with the complete received nonlinear residual. -/
theorem value_occupation (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a))
    (v : V a) (k : Fin (n a))
    (h : StationaryCoordinate E τ a (.inr (.inr (.inl (i,k,v)))))
    (hl : (E.normal.range a).lower (.inr (.inr (.inl (i,k,v))))=none)
    (hu : (E.normal.range a).upper (.inr (.inr (.inl (i,k,v))))=none) :
    occupation (μ := μ) τ (fun t ω ↦
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i)*
      (E.observed.member a).drift.η k*
      (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
          (E.observed.path a t ω) v) k)+
      innovationRate E τ a (.inr (.inr (.inl (i,k,v))))=0 := by
  have hb := occupation_balance E τ a (.inr (.inr (.inl (i,k,v))))
    h.initial h.drift h.push h.innovation h.law
  rw [pushRate_absent E τ a _ hl hu,add_zero] at hb
  exact hb

end
end MindFormal.A617Market
