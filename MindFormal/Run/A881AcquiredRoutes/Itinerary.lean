import MindFormal.Run.A881AcquiredRoutes.NativeEvents
import MindFormal.Equations.A881AcquiredRoutes.ItineraryRoots
set_option linter.style.header false

/-! Native held-cue itineraries. Branch signs and the declared future
world are comparison premises; the exponential identity, first roots,
native ranking, refractory releases, and q calendar are conclusions. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set Filter Matrix
open scoped Topology

variable {N : ℕ}

structure NativeAtlas (D : NativeComparison N) (S : Type*) where
  cell : S → NativeCell D
  contained : ∀ s t, t ∈ Icc (0 : ℝ) (cell s).held.duration →
    (cell s).held.start + t ∈ Icc 0 D.H
  cover : ∀ t ∈ Icc (0 : ℝ) D.H,
    ∃ s u, u ∈ Icc (0 : ℝ) (cell s).held.duration ∧ (cell s).held.start + u = t

def NativeAtlas.held {D : NativeComparison N} {S : Type*} (A : NativeAtlas D S) :
    HeldAtlas D.x D.H S := ⟨fun s => (A.cell s).held, A.contained, A.cover⟩

def NativeAtlas.root {D : NativeComparison N} {S : Type*} (A : NativeAtlas D S)
    (i : Fin N) (h : ℝ) : Option ℝ :=
  itineraryFirst (fun s => ((A.cell s).held.segment D.continuous)) i h

theorem NativeAtlas.finite_roots {D : NativeComparison N} {S : Type*} [Finite S]
    (A : NativeAtlas D S) (i : Fin N) (h : ℝ) :
    A.root i h = firstContact (fun t => D.x t i - h) D.H :=
  A.held.finite_first_root D.continuous i h

/-- After each ACTUAL refractory release, the very same segment root
minimum computes the next selected candidate's eligibility contact. A
root atlas is required only when a finite-branch calculation is claimed. -/
theorem NativeComparison.after_release_roots (D : NativeComparison N)
    {n : ℕ} {t : ℝ} {i : Fin N}
    (he : ((D.clock true).search n).event = some (t, i))
    {S : Type*} [Finite S]
    (A : HeldAtlas (fun u => D.x ((D.clock true).release n + u))
      (D.H - (D.clock true).release n) S) :
    itineraryFirst (fun s => (A.cell s).segment (by have hx := D.continuous; fun_prop))
      i (max D.α D.ι) = some (t - (D.clock true).release n) := by
  rw [A.finite_first_root (by have hx := D.continuous; fun_prop)]
  exact D.event_first_root he

/-- Equality of awareness times is simultaneous awareness. The native
IV serial priority remains the separate maximum/priority rule. -/
theorem NativeAtlas.simultaneous_awareness {D : NativeComparison N} {S : Type*} [Finite S]
    (A : NativeAtlas D S) {i j : Fin N} {t : ℝ}
    (hi : A.root i D.α = some t) (hj : A.root j D.α = some t) :
    D.α ≤ D.x t i ∧ D.α ≤ D.x t j ∧
      ∀ u ∈ Icc (0 : ℝ) D.H, u < t → D.x u i < D.α ∧ D.x u j < D.α := by
  rw [A.finite_roots] at hi hj
  have hx := D.continuous
  obtain ⟨_, hai, hbi⟩ := (firstContact_some (by fun_prop)).mp hi
  obtain ⟨_, haj, hbj⟩ := (firstContact_some (by fun_prop)).mp hj
  refine ⟨by linarith, by linarith, ?_⟩
  intro u hu hut
  exact ⟨by linarith [hbi u hu hut], by linarith [hbj u hu hut]⟩

/-- Arbitrarily many branch changes use the actual continuous state at
their accumulation point. No finite exponential/root list is asserted. -/
theorem NativeComparison.accumulation_limit (D : NativeComparison N)
    (t : ℕ → ℝ) (τ : ℝ) (ht : Tendsto t atTop (𝓝 τ)) :
    Tendsto (fun k => D.x (t k)) atTop (𝓝 (D.x τ)) :=
  D.continuous.continuousAt.tendsto.comp ht

theorem NativeAtlas.accumulation_values {D : NativeComparison N} {S : Type*}
    (A : NativeAtlas D S) (s : ℕ → S) (ℓ : ℕ → ℝ)
    (hℓ : ∀ k, ℓ k ∈ Icc (0 : ℝ) (((A.cell (s k)).held.segment D.continuous).length))
    (τ : ℝ) (ht : Tendsto (fun k =>
      ((A.cell (s k)).held.segment D.continuous).clock (ℓ k)) atTop (𝓝 τ)) :
    Tendsto (fun k => (A.cell (s k)).held.branch.x (ℓ k)) atTop (𝓝 (D.x τ)) := by
  have he (k : ℕ) : (A.cell (s k)).held.branch.x (ℓ k) =
      D.x (((A.cell (s k)).held.segment D.continuous).clock (ℓ k)) := by
    obtain ⟨u, _, hc, hx⟩ := (A.cell (s k)).held.segment_point D.continuous (hℓ k)
    rw [hc]
    exact hx
  simpa only [he] using D.accumulation_limit _ τ ht

/-- Every member of a native valid itinerary has the full augmented
solution, the original entering state, positive moving denominator and
the physical clock. Inactive coordinates keep their entering activity. -/
theorem native_itinerary_R2 {D : NativeComparison N} {S : Type*}
    (A : NativeAtlas D S) :
    (∀ s ℓ, (A.cell s).held.branch.lift ℓ =
      NormedSpace.exp (ℓ • (A.cell s).held.branch.matrix) *ᵥ (A.cell s).held.branch.initial) ∧
    (∀ s, (A.cell s).held.branch.V 0 = 1 ∧
      (A.cell s).held.branch.x 0 = D.x (A.cell s).held.start ∧
      (A.cell s).held.branch.time 0 = 0) ∧
    (∀ s, StrictMonoOn (A.cell s).held.localClock (Icc (0 : ℝ) (A.cell s).held.duration) ∧
      ∀ t ∈ Icc (0 : ℝ) (A.cell s).held.duration,
        (A.cell s).held.branch.V ((A.cell s).held.localClock t) = Real.exp (D.activity.ν * t) ∧
        (A.cell s).held.branch.x ((A.cell s).held.localClock t) = D.x ((A.cell s).held.start + t) ∧
        (A.cell s).held.branch.time ((A.cell s).held.localClock t) = t) ∧
    (∀ s ℓ, ℓ ∈ Icc (0 : ℝ) ((A.cell s).held.segment D.continuous).length →
      0 < (A.cell s).held.branch.V ℓ ∧
      D.activity.σ ≤ (A.cell s).held.branch.P ℓ ∧
      HasDerivAt (A.cell s).held.branch.time
        ((A.cell s).held.branch.P ℓ / D.activity.ν) ℓ) ∧
    (∀ s i, i ∉ (A.cell s).held.branch.J → ∀ ℓ,
      (A.cell s).held.branch.x ℓ i =
        D.x (A.cell s).held.start i / (A.cell s).held.branch.V ℓ) ∧
    (∀ s e, (A.cell e).held.start = (A.cell s).held.start + (A.cell s).held.duration →
      (A.cell s).held.branch.x ((A.cell s).held.localClock (A.cell s).held.duration) =
        (A.cell e).held.branch.entering) := by
  refine ⟨fun s => (A.cell s).held.branch.lift_matrix_exp, ?_,
    fun s => (A.cell s).projective D, ?_, ?_, fun s e => NativeCell.restart D (A.cell s) (A.cell e)⟩
  · intro s
    simpa only [← (A.cell s).held.entering] using (A.cell s).held.branch.entering_state
  · intro s ℓ hℓ
    let seg := (A.cell s).held.segment D.continuous
    have hv := seg.branch.V_positive seg.length_nonneg seg.raw_nonneg ℓ hℓ
    refine ⟨hv, ?_, ?_⟩
    · have hp := seg.pool_lower hℓ
      change (A.cell s).held.branch.σ ≤ (A.cell s).held.branch.P ℓ at hp
      simpa only [(A.cell s).sigma] using hp
    · simpa only [(A.cell s).nu] using (A.cell s).held.branch.time_derivative hv
  · intro s i hi ℓ
    simpa only [← (A.cell s).held.entering] using
      (A.cell s).held.branch.inactive_coordinate i hi ℓ

/-- Exact comparison foreclosure across every declared allowed protocol
and duration. Each native atlas covers its entire interval, including
initial, terminal and continuous-limit points. -/
theorem native_all_continuations_foreclosure {P : Type*} {S : P → Type*}
    (D : P → NativeComparison N) (A : ∀ p, NativeAtlas (D p) (S p)) (i : Fin N) (α : ℝ) :
    (¬ ∃ p t, t ∈ Icc (0 : ℝ) (D p).H ∧ α ≤ (D p).x t i) ↔
      ∀ p s ℓ, ℓ ∈ Icc (0 : ℝ) (((A p).cell s).held.segment (D p).continuous).length →
        ((A p).cell s).held.branch.F i α ℓ < 0 :=
  all_continuations_no_hit_iff (fun p => (D p).x) (fun p => (D p).continuous)
    (fun p => (D p).H) (fun p => (A p).held) i α

end
end MindFormal.A881AcquiredRoutes
