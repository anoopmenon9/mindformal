import MindFormal.Example.LeadConfidence.PairTube
import MindFormal.Example.LeadConfidence.NativeTube
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The held source equations identify the actual native answer with the
OU boundary, including its constant total and lead. Holds are required only
until the earlier of the first actual slot and the reference exit. -/
theorem held_native_exit {Ω : Type*} (G : PhysicalGlobalData N n T Λ)
    (H r : ℝ≥0) (hr : r ≤ H) (fav riv : Fin N)
    (B : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t ↦ B t ω)
    (h0 : ∀ ω, B 0 ω=0) (ω : Ω) {a S d υ L : ℝ}
    (hL : L=2*a-S) (hLp : 0 < L) (hLS : L < S)
    (read : ∀ t ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ G.reads.guards false (G.realPath t) i ↔ a ≤ mindActivity (G.state t) i)
    (start : mindActivity (G.state 0) fav=S/2 ∧ mindActivity (G.state 0) riv=S/2)
    (held : ∀ t ≤ r, (t:ℝ) ≤ ((G.native H false).search 0).event.elim (H:ℝ) Prod.fst →
      G.target fav t=(S+d)/2 ∧ G.target riv t=(S-d)/2 ∧
      G.driver t (.inr (.inl fav))=υ*B t ω ∧
      G.driver t (.inr (.inl riv))= -υ*B t ω ∧
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → G.reads.guards false (G.realPath t) i < 0)
    (inside : ∀ t ≤ r, |ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B t ω| ≤ L)
    (before : ∀ t < r, |ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B t ω| < L)
    (hit : |ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B r ω|=L) :
    ∃ w, ((G.native H false).search 0).event=some ((r:ℝ),w) ∧
      w ∈ ({fav,riv}:Set (Fin N)) ∧
      (w=fav ↔ ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B r ω=L) ∧
      mindActivity (G.state r) fav+mindActivity (G.state r) riv=S ∧
      |mindActivity (G.state r) fav-mindActivity (G.state r) riv|=L := by
  let search := (G.native H false).search 0
  let cap := search.event.elim (H:ℝ) Prod.fst
  have hc0 : 0 ≤ cap := by
    have hh := (native_cap_mem search (by rw [(G.native H false).initial_release]; exact H.coe_nonneg)).1
    exact ((G.native H false).initial_release.symm ▸ hh)
  let U : ℝ≥0 := ⟨min cap r,le_min hc0 r.coe_nonneg⟩
  have hUr : U ≤ r := show (U:ℝ) ≤ (r:ℝ) from min_le_right _ _
  have hUc : (U:ℝ) ≤ cap := min_le_left _ _
  let Z := fun t : ℝ ↦ ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B t.toNNReal ω
  have tube (t : ℝ) (ht : t ∈ Icc (0:ℝ) U) :
      |mindActivity (G.state t) fav-(S+Z t)/2| ≤ 0 ∧
      |mindActivity (G.state t) riv-(S-Z t)/2| ≤ 0 := by
    have hall (s : ℝ≥0) (hs : s ≤ U) := held s (hs.trans hUr) ((show (s:ℝ) ≤ (U:ℝ) from hs).trans hUc)
    have hinside : ∀ s ≤ U, |ScalarExit.ouPath G.data.activity.ν d 0 (2*υ) B s ω| ≤ L+2*((0:ℝ)+0+2*0) := by
      simpa only [mul_zero,add_zero] using fun s hs ↦ inside s (hs.trans hUr)
    have hp := pair_coordinate_tube G U fav B hc h0 ω (d := d) (S := S) (υ := υ)
      (sign := 1) (L := L) (d₀ := 0) (dT := 0) (b := 0) (Or.inl rfl)
      le_rfl le_rfl le_rfl (by simpa using hLS) hinside
      (by rw [start.1,sub_self,abs_zero])
      (fun s hs ↦ by rw [(hall s hs).2.2.1]; simp)
      (fun s hs ↦ by
        have hh := (hall s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).1
        rw [Real.coe_toNNReal _ hs.1] at hh
        simp [hh]) ⟨t,ht⟩
    have hm := pair_coordinate_tube G U riv B hc h0 ω (d := d) (S := S) (υ := υ)
      (sign := -1) (L := L) (d₀ := 0) (dT := 0) (b := 0) (Or.inr rfl)
      le_rfl le_rfl le_rfl (by simpa using hLS) hinside
      (by rw [start.2,sub_self,abs_zero])
      (fun s hs ↦ by rw [(hall s hs).2.2.2.1]; simp)
      (fun s hs ↦ by
        have hh := (hall s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).2.1
        rw [Real.coe_toNNReal _ hs.1] at hh
        simp [hh,sub_eq_add_neg]) ⟨t,ht⟩
    simpa only [Z,one_mul,neg_one_mul,add_neg_cancel_left,add_zero,mul_zero,← sub_eq_add_neg] using And.intro hp hm
  have hs0 : ∀ i ∈ ({fav,riv}:Set (Fin N)), mindActivity (G.state 0) i < a := by
    intro i hi
    rcases hi with hi | hi
    · have hi' : i=fav := hi
      rw [hi',start.1]
      linarith
    · have hi' : i=riv := hi
      rw [hi',start.2]
      linarith
  obtain ⟨t,w,event,htr,hpair,htotal,hlead⟩ := native_outer_exit G H fav riv (e := 0) hL
    ⟨r.coe_nonneg,hr⟩ Z read
    (fun s hs i hi ↦ by
      have hh := held s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hUr))
        (by rw [Real.coe_toNNReal _ hs.1]; exact hs.2.trans hUc)
      simpa only [Real.coe_toNNReal _ hs.1] using hh.2.2.2.2 i hi)
    hs0 tube (by
      have hh := (abs_eq hLp.le).mp hit
      simpa only [Z,Real.toNNReal_coe,mul_zero,add_zero] using hh)
  have hat := search.attained t w event
  have ht0 : 0 ≤ t := (G.native H false).initial_release.symm ▸ hat.1
  have hevent : search.event=some (t,w) := event
  have htU : t ≤ U := by
    change t ≤ min cap r
    apply le_min _ htr
    dsimp [cap]
    rw [hevent]
    exact le_rfl
  have hmatch := tube t ⟨ht0,htU⟩
  have hxf := sub_eq_zero.mp (abs_nonpos_iff.mp hmatch.1)
  have hxr := sub_eq_zero.mp (abs_nonpos_iff.mp hmatch.2)
  have hzl : |Z t|=L := by
    have he := sub_eq_zero.mp (abs_nonpos_iff.mp (hlead.trans_eq (mul_zero 2)))
    rw [hxf,hxr] at he
    convert he using 1 ; congr 1 ; ring
  have htime : t=(r:ℝ) := by
    by_contra hn
    have hlt : t.toNNReal < r := by
      change (t.toNNReal:ℝ) < (r:ℝ)
      rw [Real.coe_toNNReal _ ht0]
      exact lt_of_le_of_ne htr hn
    exact (ne_of_lt (before _ hlt)) hzl
  subst t
  have hc := native_pair_contact G H fav riv a read
    (fun s hs i hi ↦ by
      have hh := held s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
        (by rw [Real.coe_toNNReal _ hs.1]; change (s:ℝ) ≤ search.event.elim (H:ℝ) Prod.fst; rw [hevent]; exact hs.2)
      simpa only [Real.coe_toNNReal _ hs.1] using hh.2.2.2.2 i hi) hs0 event
  refine ⟨w,event,hpair,?_,?_,?_⟩
  · constructor
    · intro hw
      rw [hw,hxf] at hc
      simpa only [Z,Real.toNNReal_coe] using (show Z r=L by linarith [hc.2.1])
    · intro hz
      rcases hpair with hw | hw
      · exact hw
      · have hw' : w=riv := hw
        rw [hw',hxr] at hc
        have hz' : Z r=L := by simpa only [Z,Real.toNNReal_coe] using hz
        rw [hz'] at hc
        exfalso
        linarith [hc.2.1]
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp (htotal.trans_eq (mul_zero 2)))
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp (hlead.trans_eq (mul_zero 2)))

end
end MindFormal.LeadConfidence
