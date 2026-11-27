import MindFormal.Chapters.Ch03.Passage
import MindFormal.Equations.NativeReads
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 03.12 C10, 03.14 D3--D5: primitive output-read threshold calibration
on the complete bounded box. It states the source activity-only qualifying
level; it is a property of the primitive read on physical states, not of a
solved path, a selected label, or a probability. -/
def LiveActivityRead (C : LiveData Ω N n T Λ J 𝒩) (h : ℝ) : Prop :=
  ∀ s : PhysicalState N n T Λ, ‖s.val‖ ≤ C.control.B+C.control.C → ∀ i,
    0 ≤ C.data.reads.guards false s i ↔
      C.data.reads.outputs i = true ∧ h ≤ mindActivity s.val i

/-- 03.12 C10 and 03.14 D3--D5: a reference winner above h+mu at H,
rivals below h-mu throughout [0,H], computed state error <mu, the source
activity-only threshold calibration and an enabled winner imply its first
actual native label by H with probability >=1-failure. All state errors,
native searches and records are constructed from primitive C. -/
theorem live_activity_winner (C : LiveData Ω N n T Λ J 𝒩) (i : Fin N)
    {h μ : ℝ} (hread : LiveActivityRead C h) (hout : C.data.reads.outputs i = true)
    (herr : C.control.error < μ)
    (winnerMargin : h+μ ≤
      C.reference.path.IccExtend C.horizon.coe_nonneg C.horizon (.inr (.inl i)))
    (rivalMargins : ∀ j, j ≠ i → C.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.horizon : ℝ),
        C.reference.path.IccExtend C.horizon.coe_nonneg t (.inr (.inl j)) ≤ h-μ) :
    C.good ⊆ C.act 0 i 0 C.horizon ∧
      1-C.control.failure ≤ C.data.μ.real (C.act 0 i 0 C.horizon) := by
  have hon : C.good ⊆ C.act 0 i 0 C.horizon := by
    intro z hz
    have hbox := (frozen_good_spec C.control).2.2 z hz
    have hdist := C.control.stateTube.distance z hz
    have hq : 0 ≤ C.data.reads.guards false
        ((C.data.toPhysicalNoiseData.globalData z).realPath C.horizon) i := by
      apply (hread _ (hbox C.horizon ⟨C.horizon.coe_nonneg,le_rfl⟩).2 i).mpr
      refine ⟨hout,?_⟩
      have hd := (abs_le.mp (hdist (.inr (.inl i)) C.horizon
        ⟨C.horizon.coe_nonneg,le_rfl⟩)).1
      change h ≤ (C.data.toPhysicalNoiseData.globalData z).state C.horizon (.inr (.inl i))
      linarith
    obtain ⟨t,j,he,ht⟩ := native_qualified_by ((C.schedule z).search 0)
      ⟨by rw [(C.schedule z).initial_release]; exact C.horizon.coe_nonneg,le_rfl⟩ i hq
    have hat := ((C.schedule z).search 0).attained t j he
    rw [(C.schedule z).initial_release] at hat
    have hc := (hread _ (hbox t ⟨hat.1,ht⟩).2 j).mp hat.2.2
    have hji : j = i := by
      by_contra hn
      have hm := rivalMargins j hn hc.1 t ⟨hat.1,ht⟩
      have hd := (abs_le.mp (hdist (.inr (.inl j)) t ⟨hat.1,ht⟩)).2
      have hact := hc.2
      change h ≤ (C.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl j)) at hact
      linarith
    exact (live_act_iff C 0 i 0 C.horizon z).mpr ⟨t,hji ▸ he,hat.1,ht⟩
  exact ⟨hon,(live_good_spec C).2.1.trans (measureReal_mono hon)⟩

/-- 03.12 C3--C10: the source's exact mu and logarithmic H are retained.
heldTargetCalibration explicitly supplies the missing identification of the
C2 held constant-input reference with the C10 winner/rival envelopes on C's
verified reference. hread is the source activity-only qualifying read, and
the computed full-state error must be below mu. This proves the actual first
label with the foundation's failure bound; it does not derive C8's sharper
box-specific constants from C's possibly more conservative control. -/
theorem live_03_12 (C : LiveData Ω N n T Λ J 𝒩) (i : Fin N)
    (ν aStar γ h : ℝ) (hread : LiveActivityRead C h)
    (hout : C.data.reads.outputs i = true)
    (_hH : (C.horizon : ℝ) = passageTime ν aStar 0
      (h+min (h*γ/(2*aStar-γ)) ((aStar-h)/2)))
    (herr : C.control.error < min (h*γ/(2*aStar-γ)) ((aStar-h)/2))
    (heldTargetCalibration :
      h+min (h*γ/(2*aStar-γ)) ((aStar-h)/2) ≤
        C.reference.path.IccExtend C.horizon.coe_nonneg C.horizon (.inr (.inl i)) ∧
      ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ t ∈ Icc 0 (C.horizon : ℝ),
        C.reference.path.IccExtend C.horizon.coe_nonneg t (.inr (.inl j)) ≤
          h-min (h*γ/(2*aStar-γ)) ((aStar-h)/2)) :
    1-C.control.failure ≤ C.data.μ.real (C.act 0 i 0 C.horizon) := by
  exact (live_activity_winner C i hread hout herr heldTargetCalibration.1
    heldTargetCalibration.2).2

/-- 03.14 D3--D5: the printed activity margins on the verified reference
and computed full-state error below mu give the actual chain-head first act
by H. hread is the primitive activity-only threshold calibration; the source
D4 coefficient-box-to-control calculation remains separate if one wants its
sharper displayed failure constant. This theorem uses the proved control. -/
theorem live_03_14 (C : LiveData Ω N n T Λ J 𝒩) (head : Fin N)
    {h μ : ℝ} (hread : LiveActivityRead C h) (hout : C.data.reads.outputs head = true)
    (herr : C.control.error < μ)
    (D3winner : h+μ ≤
      C.reference.path.IccExtend C.horizon.coe_nonneg C.horizon (.inr (.inl head)))
    (D3rivals : ∀ j, j ≠ head → C.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.horizon : ℝ),
        C.reference.path.IccExtend C.horizon.coe_nonneg t (.inr (.inl j)) ≤ h-μ) :
    1-C.control.failure ≤ C.data.μ.real (C.act 0 head 0 C.horizon) := by
  exact (live_activity_winner C head hread hout herr D3winner D3rivals).2

end
end MindFormal
