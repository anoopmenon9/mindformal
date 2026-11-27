import MindTag
import MindFormal.Run.A640SharedReports.Held

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω A J:Type*} [mΩ:MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n:A→ℕ} {V Λ:A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:J→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {E:CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB} {a:A} {H:ℝ≥0}

/-- RM1.5 positive floor region. P: the whole ordinary native experiment
and every support in its normalization pool. H: verified primitive held
rectangle, entering states, strict no-exit closure, positive time, printed
share range and floor inequality, full bill below one half. Steps: none.
C: the actual endpoint awareness majority; no reference mean is used. -/
@[clause "19.27" 9]
theorem result_19_27_9_L642 (C:OrdinaryCertificateData (E:=E) a H) (R:HeldRectangle C)
    (i:Fin (N a)) (α:ℝ) (hH:0<H)
    (ht:floorTheta (E.observed.member a).activity.ν (E.observed.member a).activity.g
      H α (R.startLo i) (C.allowance (.inr (.inl i)))∈Ioo (0:ℝ) 1)
    (hfloor:(E.observed.member a).activity.σ<
      R.lo i*(1-floorTheta (E.observed.member a).activity.ν (E.observed.member a).activity.g
        H α (R.startLo i) (C.allowance (.inr (.inl i))))/
        floorTheta (E.observed.member a).activity.ν (E.observed.member a).activity.g
          H α (R.startLo i) (C.allowance (.inr (.inl i)))-∑ j∈Finset.univ.erase i,R.hi j)
    (hε:C.toCertificate.errorProbability<1/2) :
    1/2<μ.real {ω | α ≤ mindActivity (E.observed.path a H ω) i} := by
  obtain ⟨good,_,_,hp,hg⟩:=R.event C
  have hhi:∀ j,0 ≤ R.hi j:=fun j ↦ (R.lo_nonnegative j).trans (R.ordered j)
  have hm:=floor_lower_margin (E.observed.member a).activity.ν_pos
    (show (0:ℝ)<H by exact_mod_cast hH) (E.observed.member a).activity.σ_pos
    (R.lo_nonnegative i) (Finset.sum_nonneg (fun j _ ↦ hhi j)) ht.1 hfloor
  have hs:good⊆{ω | α ≤ mindActivity (E.observed.path a H ω) i}:=by
    intro ω hω
    have hh:=(hg ω hω i).1
    exact (hm.le.trans (le_max_left _ _)).trans (by simpa [targetLo] using hh)
  linarith [measureReal_mono (μ:=μ) hs]

/-- RM1.5 negative floor region. The printed upper activity term is
positive, so theta exceeds g as well as lying in (0,1); this essential
positive-part branch condition is retained. The entering upper state,
all rival lower supports and the whole native error bill remain. -/
@[clause "19.27" 10]
theorem result_19_27_10_L642 (C:OrdinaryCertificateData (E:=E) a H) (R:HeldRectangle C)
    (i:Fin (N a)) (α:ℝ) (hH:0<H)
    (ht:floorTheta (E.observed.member a).activity.ν (E.observed.member a).activity.g
      H α (R.startHi i) (-C.allowance (.inr (.inl i)))∈Ioo (0:ℝ) 1)
    (hbranch:(E.observed.member a).activity.g<floorTheta
      (E.observed.member a).activity.ν (E.observed.member a).activity.g
      H α (R.startHi i) (-C.allowance (.inr (.inl i))))
    (hfloor:R.hi i*(1-floorTheta (E.observed.member a).activity.ν
        (E.observed.member a).activity.g H α (R.startHi i) (-C.allowance (.inr (.inl i))))/
        floorTheta (E.observed.member a).activity.ν (E.observed.member a).activity.g
          H α (R.startHi i) (-C.allowance (.inr (.inl i)))-
        (∑ j∈Finset.univ.erase i,R.lo j)<(E.observed.member a).activity.σ)
    (hε:C.toCertificate.errorProbability<1/2) :
    1/2<μ.real {ω | mindActivity (E.observed.path a H ω) i<α} := by
  obtain ⟨good,_,_,hp,hg⟩:=R.event C
  have hm:=floor_upper_margin (E.observed.member a).activity.ν_pos
    (show (0:ℝ)<H by exact_mod_cast hH) (E.observed.member a).activity.σ_pos
    ((R.lo_nonnegative i).trans (R.ordered i))
    (Finset.sum_nonneg (fun j _ ↦ R.lo_nonnegative j)) ht.1 hbranch hfloor
  have hs:good⊆{ω | mindActivity (E.observed.path a H ω) i<α}:=by
    intro ω hω
    have hx:mindActivity (E.observed.path a H ω) i ≤
        expConv (E.observed.member a).activity.ν (R.startHi i)
          (fun _ ↦ max (R.hi i/((E.observed.member a).activity.σ+R.hi i+
            ∑ j∈Finset.univ.erase i,R.lo j)-(E.observed.member a).activity.g) 0) H+
              4*C.allowance (.inr (.inl i)) := by
      simpa [targetHi] using (hg ω hω i).2
    exact hx.trans_lt hm
  linarith [measureReal_mono (μ:=μ) hs]

end
end MindFormal.A640SharedReports
