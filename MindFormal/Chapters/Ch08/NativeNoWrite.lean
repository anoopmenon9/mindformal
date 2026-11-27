import MindFormal.Chapters.Ch08.ValueWriter

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The no-write criterion concerns the entire finite-variation part of
III on an interval. It is distinct from a net endpoint change and from
cessation of innovations or action selection. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The bank after subtracting its actual own innovation. -/
def innovationRemovedValue (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin n) (a : T) (t : ℝ) : ℝ :=
  mindValue (G.state t) i b a-
    G.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))

/-- The interval subtraction uses the native complete writer, including
all presences and residual contents and the actual returned input. -/
theorem innovationRemovedValue_change (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin n) (a : T) {t0 t : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t) :
    innovationRemovedValue G i b a t-innovationRemovedValue G i b a t0 =
      ∫ s in t0..t,G.data.presence (mindTrace (G.state s) i)*G.data.η b*
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b := by
  let g := fun s ↦ G.data.presence (mindTrace (G.state s) i)*G.data.η b*
    G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b
  have hi0 : IntervalIntegrable g volume 0 t0 :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (i,b,a)))) le_rfl h0
  have hit : IntervalIntegrable g volume t0 t :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (i,b,a)))) h0 ht
  have hsum := intervalIntegral.integral_add_adjacent_intervals hi0 hit
  have he0 := actual_value_accounting G t0 h0 i b a
  have het := actual_value_accounting G t (h0.trans ht) i b a
  dsimp only [innovationRemovedValue]
  change _ = ∫ s in t0..t,g s
  change _ = (∫ s in (0:ℝ)..t0,g s)+_ at he0
  change _ = (∫ s in (0:ℝ)..t,g s)+_ at het
  linarith

/-- The source's (17), with innovations retained separately. Positive
learning makes cessation of the finite-variation bank equivalent to the
presence-response product vanishing almost everywhere on the interval. -/
theorem native_noWrite_iff (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin n) (a : T) (heta : 0 < G.data.η b)
    {t0 t1 : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) :
    (∀ s ∈ Icc t0 t1,innovationRemovedValue G i b a s =
      innovationRemovedValue G i b a t0) ↔
    ∀ᵐ s,s ∈ Ioo t0 t1 → G.data.presence (mindTrace (G.state s) i)*
      G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b = 0 := by
  let g := fun s ↦ G.data.presence (mindTrace (G.state s) i)*G.data.η b*
    G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b
  have hi : IntervalIntegrable g volume t0 t1 :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (i,b,a)))) h0 h01
  have hge (s : ℝ) : g s = G.data.η b*(G.data.presence (mindTrace (G.state s) i)*
      G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) := by
    dsimp [g]
    ring
  constructor
  · intro hc
    have hz := ae_zero_of_integral_zero_from h01 hi (fun s hs ↦ by
      rw [← innovationRemovedValue_change G i b a h0 hs.1,hc s hs,sub_self])
    filter_upwards [hz] with s hs hst
    have hh := hs hst
    rw [hge] at hh
    exact (mul_eq_zero.mp hh).resolve_left heta.ne'
  · intro hz s hs
    have hz' : ∀ᵐ w,w ∈ Ioo t0 t1 → g w = 0 := by
      filter_upwards [hz] with w hw hwt
      rw [hge,hw hwt,mul_zero]
    have hh := integral_zero_of_ae_zero hs hz'
    rw [← innovationRemovedValue_change G i b a h0 hs.1] at hh
    exact sub_eq_zero.mp hh

end
end MindFormal
