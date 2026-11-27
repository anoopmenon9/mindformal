import MindFormal.Run.A881AcquiredRoutes.Itinerary
set_option linter.style.header false

/-! Whole R2/R3 public contracts. The source's comparison path, acquired
frozen bank, branch signs and declared future input are premises. The
matrix representation and the native race calendar are not premises. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set Filter Matrix
open scoped Topology
attribute [local instance] Classical.propDecidable

variable {N : ℕ} {D : NativeComparison N} {S : Type*}

structure R2Calculation (A : NativeAtlas D S) : Prop where
  exponential : ∀ s ℓ, (A.cell s).held.branch.lift ℓ =
    NormedSpace.exp (ℓ • (A.cell s).held.branch.matrix) *ᵥ (A.cell s).held.branch.initial
  entering : ∀ s, (A.cell s).held.branch.V 0 = 1 ∧
    (A.cell s).held.branch.x 0 = D.x (A.cell s).held.start ∧ (A.cell s).held.branch.time 0 = 0
  identification : ∀ s,
    StrictMonoOn (A.cell s).held.localClock (Icc (0 : ℝ) (A.cell s).held.duration) ∧
    ∀ t ∈ Icc (0 : ℝ) (A.cell s).held.duration,
      (A.cell s).held.branch.V ((A.cell s).held.localClock t) = Real.exp (D.activity.ν * t) ∧
      (A.cell s).held.branch.x ((A.cell s).held.localClock t) = D.x ((A.cell s).held.start + t) ∧
      (A.cell s).held.branch.time ((A.cell s).held.localClock t) = t
  denominator : ∀ s ℓ, ℓ ∈ Icc (0 : ℝ) ((A.cell s).held.segment D.continuous).length →
    0 < (A.cell s).held.branch.V ℓ ∧ D.activity.σ ≤ (A.cell s).held.branch.P ℓ ∧
    HasDerivAt (A.cell s).held.branch.time ((A.cell s).held.branch.P ℓ / D.activity.ν) ℓ
  full_pool : ∀ s ℓ, ℓ ∈ Icc (0 : ℝ) ((A.cell s).held.segment D.continuous).length →
    (A.cell s).held.branch.poolAt ((A.cell s).held.branch.x ℓ) = (A.cell s).held.branch.P ℓ
  velocity : ∀ s ℓ, ℓ ∈ Icc (0 : ℝ) ((A.cell s).held.segment D.continuous).length → ∀ i,
    HasDerivAt (fun u => (A.cell s).held.branch.x u i)
      ((A.cell s).held.branch.indicator i * ((A.cell s).held.branch.e i +
        ∑ j, (A.cell s).held.branch.G i j * (A.cell s).held.branch.x ℓ j -
          (A.cell s).held.branch.g * (A.cell s).held.branch.P ℓ) -
        (A.cell s).held.branch.P ℓ * (A.cell s).held.branch.x ℓ i) ℓ
  inactive : ∀ s i, i ∉ (A.cell s).held.branch.J → ∀ ℓ,
    (A.cell s).held.branch.x ℓ i = D.x (A.cell s).held.start i / (A.cell s).held.branch.V ℓ
  restart : ∀ s e, (A.cell e).held.start = (A.cell s).held.start + (A.cell s).held.duration →
    (A.cell s).held.branch.x ((A.cell s).held.localClock (A.cell s).held.duration) =
      (A.cell e).held.branch.entering

theorem native_R2 (A : NativeAtlas D S) : R2Calculation A := by
  obtain ⟨hexp, hentry, hid, hden, hinactive, hrestart⟩ := native_itinerary_R2 A
  refine ⟨hexp, hentry, hid, hden, ?_, ?_, hinactive, hrestart⟩
  · intro s ℓ hℓ
    obtain ⟨t, ht, he⟩ := (A.cell s).held.clock_surjective D.continuous hℓ
    rw [← he]
    have hx := ((A.cell s).held.identification D.continuous).2 t ht |>.2.1
    change (A.cell s).held.branch.poolAt ((A.cell s).held.branch.x _) =
      (A.cell s).held.branch.p₀ + ∑ j,
        (A.cell s).held.branch.c j * (A.cell s).held.branch.x _ j
    rw [hx]
    exact (A.cell s).held.branch.physical_pool _ ((A.cell s).held.signs t ht)
  · intro s ℓ hℓ i
    exact (A.cell s).held.branch.x_derivative (hden s ℓ hℓ).1.ne' i

structure R3Calculation [Finite S] (A : NativeAtlas D S) : Prop where
  roots : ∀ i h, A.root i h = firstContact (fun t => D.x t i - h) D.H
  segments : ∀ s i h,
    (firstContact ((A.cell s).held.branch.F i h)
      ((A.cell s).held.segment D.continuous).length = none ↔
      ∀ ℓ ∈ Icc (0 : ℝ) ((A.cell s).held.segment D.continuous).length,
        (A.cell s).held.branch.x ℓ i < h) ∧
    (h ≤ (A.cell s).held.branch.entering i →
      firstContact ((A.cell s).held.branch.F i h)
        ((A.cell s).held.segment D.continuous).length = some 0) ∧
    ((A.cell s).held.branch.entering i < h → ∀ τ,
      firstContact ((A.cell s).held.branch.F i h)
        ((A.cell s).held.segment D.continuous).length = some τ →
      0 < τ ∧ (A.cell s).held.branch.F i h τ = 0 ∧
        τ ≤ ((A.cell s).held.segment D.continuous).length ∧
        ∀ ℓ ∈ Icc (0 : ℝ) ((A.cell s).held.segment D.continuous).length,
          ℓ < τ → (A.cell s).held.branch.x ℓ i < h)
  eligibility : ∀ t i, 0 ≤ D.guard true t i ↔ max D.α D.ι ≤ D.x t i
  native_contact : ∀ n t i, ((D.clock true).search n).event = some (t, i) →
    firstContact (fun u => D.x ((D.clock true).release n + u) i - max D.α D.ι)
      (D.H - (D.clock true).release n) = some (t - (D.clock true).release n)
  native_rule : ∀ c n t i, ((D.clock c).search n).event = some (t, i) ↔
    (D.clock c).release n ≤ t ∧ t ≤ D.H ∧ 0 ≤ D.guard c t i ∧
    (∀ u, (D.clock c).release n ≤ u → u < t → ∀ j, D.guard c u j < 0) ∧
    (∀ j, 0 ≤ D.guard c t j → D.x t j ≤ D.x t i) ∧
    (∀ j, 0 ≤ D.guard c t j → D.x t j = D.x t i → i ≤ j)
  releases : ∀ c n t i, ((D.clock c).search n).event = some (t, i) →
    (D.clock c).release (n + 1) = t + D.pause c
  pulse : ∀ t i, D.pulse t i = if ∃ n s, ((D.clock true).search n).event = some (s, i) ∧
    s ≤ t ∧ t < s + D.pause true then 1 else 0
  world : ∀ t, D.input t = D.world.read (max t 0) (actionPast (max t 0) D.history)
  zero_awareness : D.α = 0 → ∀ i, A.root i D.α = some 0
  simultaneous : ∀ i j t, A.root i D.α = some t → A.root j D.α = some t →
    D.α ≤ D.x t i ∧ D.α ≤ D.x t j ∧
      ∀ u ∈ Icc (0 : ℝ) D.H, u < t → D.x u i < D.α ∧ D.x u j < D.α
  limits : ∀ (t : ℕ → ℝ) τ, Tendsto t atTop (𝓝 τ) →
    Tendsto (fun k => D.x (t k)) atTop (𝓝 (D.x τ))

theorem native_R3 [Finite S] (A : NativeAtlas D S) : R3Calculation A := by
  refine ⟨A.finite_roots, ?_, D.eligibility, fun _ _ _ => D.event_first_root,
    D.event_rule, D.calendar.1, D.calendar.2.1, D.calendar.2.2.1, ?_,
    fun _ _ _ => A.simultaneous_awareness, D.accumulation_limit⟩
  · intro s i h
    let seg := (A.cell s).held.segment D.continuous
    exact seg.branch.first_valid_contact i h seg.length_nonneg seg.raw_nonneg
  · intro hα i
    rw [A.finite_roots]
    exact D.zero_awareness hα i

end
end MindFormal.A881AcquiredRoutes
