import MindFormal.Example.LeadConfidence.Transfer
import MindFormal.Example.LeadConfidence.Sandwich
import MindFormal.Tools.ScalarExit.ExitLimit
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open ItoFiltration
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The complete deterministic native step in OC1.14--15. Both asymmetric
exit times, the answer and its lead are derived from outer exit and the
stopped coefficient certificate; they are not supplied as desired events. -/
theorem finite_native_sandwich {Ω : Type*} (G : PhysicalGlobalData N n T Λ)
    (H r : ℝ≥0) (hr : r ≤ H) (fav riv : Fin N)
    (B : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t ↦ B t ω)
    (h0 : ∀ ω, B 0 ω=0) (ω : Ω) {a S d υ L d₀ dT b : ℝ}
    (hL : L=2*a-S) (he : 0 ≤ d₀) (hT : 0 ≤ dT) (hb : 0 ≤ b)
    (interior : 2*(d₀+dT+2*b)<L) (margin : L+4*(d₀+dT+2*b)<S)
    (read : ∀ t ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ G.reads.guards false (G.realPath t) i ↔ a ≤ mindActivity (G.state t) i)
    (start : ∀ i ∈ ({fav,riv}:Set (Fin N)),
      mindActivity (G.state 0) i<a ∧ |mindActivity (G.state 0) i-S/2| ≤ d₀)
    (coeff : ∀ t ≤ r, (t:ℝ) ≤ ((G.native H false).search 0).event.elim (H:ℝ) Prod.fst →
      |G.target fav t-(S+d)/2| ≤ dT ∧ |G.target riv t-(S-d)/2| ≤ dT ∧
      |G.driver t (.inr (.inl fav))-υ*B t ω| ≤ b ∧
      |G.driver t (.inr (.inl riv))+υ*B t ω| ≤ b ∧
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → G.reads.guards false (G.realPath t) i < 0)
    (hit : levelHit (fun t ω ↦ |ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B t ω|)
      (L+2*(d₀+dT+2*b)) ω=r) :
    let e := d₀+dT+2*b
    let Z := ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B
    let τm := levelHit (fun t ω ↦ |Z t ω-2*e|) L
    let τp := levelHit (fun t ω ↦ |Z t ω+2*e|) L
    ∃ t w, ((G.native H false).search 0).event=some (t,w) ∧ t ≤ r ∧
      w ∈ ({fav,riv}:Set (Fin N)) ∧
      |mindActivity (G.state t) fav+mindActivity (G.state t) riv-S| ≤ 2*e ∧
      |(|mindActivity (G.state t) fav-mindActivity (G.state t) riv|)-L| ≤ 2*e ∧
      (stoppedValue Z τm ω=L+2*e → w=fav) ∧
      (w=fav → stoppedValue Z τp ω=L-2*e) := by
  let e := d₀+dT+2*b
  let Z := ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have hLp : 0<L := lt_of_le_of_lt (by positivity) interior
  have hZc : Continuous fun t ↦ Z t ω := ScalarExit.ouPath_continuous _ _ _ _ _ hc ω
  have hZ0 : Z 0 ω=0 := ScalarExit.ouPath_zero _ _ _ _ _ h0 ω
  have inner (a' b' : ℝ) (ha' : -(L+2*e) ≤ a') (hb' : b' ≤ L+2*e) :
      ∃ s : ℝ≥0, levelHit (fun t ω ↦ |Z t ω-(a'+b')/2|) ((b'-a')/2) ω=s := by
    have hh := ScalarExit.inner_exit_le Z ω hZc ha' hb'
    rw [hit] at hh
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hh)
    exact ⟨s,hs.symm⟩
  obtain ⟨sm,hsm⟩ := inner (-L+2*e) (L+2*e) (by linarith) le_rfl
  obtain ⟨sp,hsp⟩ := inner (-L-2*e) (L-2*e) (by linarith) (by linarith)
  have gm := ScalarExit.asymmetric_hit_geometry Z hZc (by linarith : -L+2*e<L+2*e)
    (by rw [hZ0]; constructor <;> dsimp [e] at * <;> linarith) hsm
  have gp := ScalarExit.asymmetric_hit_geometry Z hZc (by linarith : -L-2*e<L-2*e)
    (by rw [hZ0]; constructor <;> dsimp [e] at * <;> linarith) hsp
  have hmform : (-L+2*e+(L+2*e))/2=2*e := by ring
  have hmwidth : ((L+2*e)-(-L+2*e))/2=L := by ring
  have hpform : (-L-2*e+(L-2*e))/2= -2*e := by ring
  have hpwidth : ((L-2*e)-(-L-2*e))/2=L := by ring
  rw [hmform,hmwidth] at hsm
  rw [hpform,hpwidth] at hsp
  simp only [neg_mul,sub_neg_eq_add] at hsp
  obtain ⟨t,w,ht,htr,hpair,hsum,hlead,tube⟩ := moving_native_exit G H r hr fav riv
    B hc h0 ω hL he hT hb margin read start coeff (by linarith) hit
  have hsand := native_sandwich G H fav riv hL hLp sm.coe_nonneg sp.coe_nonneg
    (fun s ↦ Z s.toNNReal ω) read
    (fun s hs i hi ↦ by
      have hh := coeff s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans htr))
        (by rw [ht,Option.elim_some,Real.coe_toNNReal _ hs.1]; exact hs.2)
      simpa only [Real.coe_toNNReal _ hs.1] using hh.2.2.2.2 i hi)
    (fun i hi ↦ (start i hi).1) ht tube
    (fun s hs ↦ (gm.1 s.toNNReal ((Real.toNNReal_lt_iff_lt_coe hs.1).mpr hs.2)).1)
    (fun s hs ↦ (gp.1 s.toNNReal ((Real.toNNReal_lt_iff_lt_coe hs.1).mpr hs.2)).2)
    (by simpa only [Real.toNNReal_coe] using gp.2)
  refine ⟨t,w,ht,htr,hpair,hsum,hlead,?_,?_⟩
  · change Z (levelHit (fun t ω ↦ |Z t ω-2*e|) L ω).untopA ω=L+2*e → w=fav
    rw [hsm]
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    simpa [e] using hsand.1
  · change w=fav → Z (levelHit (fun t ω ↦ |Z t ω+2*e|) L ω).untopA ω=L-2*e
    rw [hsp]
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    simpa [e] using hsand.2

end
end MindFormal.LeadConfidence
