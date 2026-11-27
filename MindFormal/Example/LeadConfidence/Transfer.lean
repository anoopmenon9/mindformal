import MindFormal.Example.LeadConfidence.PairTube
import MindFormal.Example.LeadConfidence.NativeTube
import MindFormal.Tools.ScalarExit.HitGeometry
import MindFormal.Tools.ScalarExit.RaceSandwich
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The finite moving-race transfer from source target and residual bounds.
The reflection tube, actual first answer, matched-total error and lead error
are all conclusions. The comparison ends at the actual answer. -/
theorem moving_native_exit {Ω : Type*} (G : PhysicalGlobalData N n T Λ)
    (H r : ℝ≥0) (hr : r ≤ H) (fav riv : Fin N)
    (B : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t ↦ B t ω)
    (h0 : ∀ ω, B 0 ω=0) (ω : Ω) {a S d υ L d₀ dT b : ℝ}
    (hL : L=2*a-S) (he : 0≤d₀) (hT : 0≤dT) (hb : 0≤b)
    (margin : L+4*(d₀+dT+2*b)<S)
    (read : ∀ t ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ G.reads.guards false (G.realPath t) i ↔ a ≤ mindActivity (G.state t) i)
    (start : ∀ i ∈ ({fav,riv}:Set (Fin N)),
      mindActivity (G.state 0) i<a ∧ |mindActivity (G.state 0) i-S/2|≤d₀)
    (coeff : ∀ t ≤ r, (t:ℝ) ≤ ((G.native H false).search 0).event.elim (H:ℝ) Prod.fst →
      |G.target fav t-(S+d)/2|≤dT ∧ |G.target riv t-(S-d)/2|≤dT ∧
      |G.driver t (.inr (.inl fav))-υ*B t ω|≤b ∧
      |G.driver t (.inr (.inl riv))+υ*B t ω|≤b ∧
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → G.reads.guards false (G.realPath t) i < 0)
    (hLp : 0<L+2*(d₀+dT+2*b))
    (hit : levelHit (fun t ω ↦ |ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B t ω|)
      (L+2*(d₀+dT+2*b)) ω=r) :
    ∃ t w, ((G.native H false).search 0).event=some (t,w) ∧ t ≤ r ∧
      w ∈ ({fav,riv}:Set (Fin N)) ∧
      |mindActivity (G.state t) fav+mindActivity (G.state t) riv-S| ≤ 2*(d₀+dT+2*b) ∧
      |(|mindActivity (G.state t) fav-mindActivity (G.state t) riv|)-L| ≤ 2*(d₀+dT+2*b) ∧
      (∀ s ∈ Icc (0:ℝ) t,
        |mindActivity (G.state s) fav-(S+ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B s.toNNReal ω)/2|≤d₀+dT+2*b ∧
        |mindActivity (G.state s) riv-(S-ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B s.toNNReal ω)/2|≤d₀+dT+2*b) := by
  let search := (G.native H false).search 0
  let cap := search.event.elim (H:ℝ) Prod.fst
  have hc0 : 0≤cap := by
    have hh := (native_cap_mem search (by rw [(G.native H false).initial_release]; exact H.coe_nonneg)).1
    exact (G.native H false).initial_release.symm ▸ hh
  let U : ℝ≥0 := ⟨min cap r,le_min hc0 r.coe_nonneg⟩
  have hUr : U≤r := show (U:ℝ)≤(r:ℝ) from min_le_right _ _
  have hUc : (U:ℝ)≤cap := min_le_left _ _
  let Z := fun t : ℝ ↦ ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B t.toNNReal ω
  have geo := ScalarExit.absolute_hit_geometry
    (ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B)
    (ScalarExit.ouPath_continuous _ _ _ _ _ hc ω)
    (by rw [ScalarExit.ouPath_zero _ _ _ _ _ h0]; simpa using hLp.le) hit
  have tube (t : ℝ) (ht : t ∈ Icc (0:ℝ) U) :
      |mindActivity (G.state t) fav-(S+Z t)/2|≤d₀+dT+2*b ∧
      |mindActivity (G.state t) riv-(S-Z t)/2|≤d₀+dT+2*b := by
    have hall (s : ℝ≥0) (hs : s≤U) := coeff s (hs.trans hUr)
      ((show (s:ℝ)≤(U:ℝ) from hs).trans hUc)
    have hp := pair_coordinate_tube G U fav B hc h0 ω (sign := 1) (L := L)
      (d := d) (S := S) (υ := υ) (Or.inl rfl) he hT hb margin
      (fun s hs ↦ geo.1 s (hs.trans hUr)) (start fav (by simp)).2
      (fun s hs ↦ by simpa only [one_mul] using (hall s hs).2.2.1)
      (fun s hs ↦ by
        have hh := (hall s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).1
        simpa only [Real.coe_toNNReal _ hs.1,one_mul] using hh) ⟨t,ht⟩
    have hm := pair_coordinate_tube G U riv B hc h0 ω (sign := -1) (L := L)
      (d := d) (S := S) (υ := υ) (Or.inr rfl) he hT hb margin
      (fun s hs ↦ geo.1 s (hs.trans hUr)) (start riv (by simp)).2
      (fun s hs ↦ by simpa only [neg_one_mul,neg_mul,sub_neg_eq_add,one_mul] using (hall s hs).2.2.2.1)
      (fun s hs ↦ by
        have hh := (hall s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).2.1
        simpa only [Real.coe_toNNReal _ hs.1,neg_one_mul,← sub_eq_add_neg] using hh) ⟨t,ht⟩
    simpa only [Z,one_mul,neg_one_mul,← sub_eq_add_neg] using And.intro hp hm
  obtain ⟨t,w,event,htr,hpair,htotal,hlead⟩ := native_outer_exit G H fav riv hL
    ⟨r.coe_nonneg,hr⟩ Z read
    (fun s hs i hi ↦ by
      have hh := coeff s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hUr))
        (by rw [Real.coe_toNNReal _ hs.1]; exact hs.2.trans hUc)
      simpa only [Real.coe_toNNReal _ hs.1] using hh.2.2.2.2 i hi)
    (fun i hi ↦ (start i hi).1) tube
    (by simpa only [Z,Real.toNNReal_coe] using (abs_eq hLp.le).mp geo.2.2)
  refine ⟨t,w,event,htr,hpair,htotal,hlead,?_⟩
  intro s hs
  apply tube s
  refine ⟨hs.1,le_min ?_ (hs.2.trans htr)⟩
  change s ≤ search.event.elim (H:ℝ) Prod.fst
  have hevent : search.event=some (t,w) := event
  simpa only [hevent,Option.elim_some] using hs.2

end
end MindFormal.LeadConfidence
