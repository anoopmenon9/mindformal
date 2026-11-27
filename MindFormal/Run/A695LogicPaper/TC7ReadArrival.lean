import MindFormal.Run.RestartedActivity

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set

/-- Strict opposite target margins imply an actual winning threshold
crossing before the deadline and exclude the losing response throughout
the read. The original driver and the physical zero floor are retained. -/
theorem native_read_arrival (G : PhysicalGlobalData 6 1 Unit Unit)
    (winner loser : Fin 6) {p L D b : ℝ} (hp : 0 ≤ p) (hL : 0 ≤ L)
    (hD : D∈Ioc (0 : ℝ) (1/100))
    (hb : b∈Icc (0 : ℝ) (D/100000000))
    (hstart : G.x p loser ≤ D/10)
    (hnoise : ∀ s∈Icc (0 : ℝ) (p+L),∀ i,
      |G.driver s.toNNReal (.inr (.inl i))| ≤ b)
    (htarget : ∀ s∈Ioc p (p+L),
      3/20+D/10000 ≤ G.target winner s ∧ G.target loser s ≤ 3/20-D/10000)
    (hexp : Real.exp (-G.data.activity.ν*L) ≤ D/1000000) :
    3/20 ≤ G.x (p+L) winner ∧ ∀ s∈Icc p (p+L),G.x s loser<3/20 := by
  have hn (i : Fin 6) (s : ℝ) (hs : s∈Icc p (p+L)) :
      |G.driver s.toNNReal (.inr (.inl i))-
        G.driver p.toNNReal (.inr (.inl i))| ≤ 2*b := (abs_sub _ _).trans (by
    linarith [hnoise s ⟨hp.trans hs.1,hs.2⟩ i,
      hnoise p ⟨hp,le_add_of_nonneg_right hL⟩ i])
  constructor
  · have h := (G.activity_from_bounds winner hp (le_add_of_nonneg_right hL)
      (lo:=3/20+D/10000) (hi:=1) (by positivity [hD.1]) (by norm_num)
      (by linarith [hD.2]) (by positivity [hb.1])
      (fun s hs ↦ ⟨(htarget s hs).1,by
        linarith [(G.target_bounds winner s).2,G.data.activity.g_pos]⟩)
      (fun s hs ↦ hn winner s hs)).1
    simp only [add_sub_cancel_left,referenceActivity] at h
    have he0 := (Real.exp_pos (-G.data.activity.ν*L)).le
    have hs0 := (G.realPath p).property.1 winner
    change 0 ≤ mindActivity (G.state p) winner at hs0
    have hcost := mul_le_mul_of_nonneg_right
      (show (3/20 : ℝ)+D/10000 ≤ 1 by linarith [hD.2]) he0
    change 3/20 ≤ mindActivity (G.state (p+L)) winner
    nlinarith [mul_nonneg hs0 he0,hb.2]
  · intro s hs
    have hhi : 0 ≤ (3/20 : ℝ)-D/10000 := by linarith [hD.2]
    have h := (G.activity_from_bounds loser hp hs.1 (lo:=0) (hi:=3/20-D/10000)
      le_rfl hhi hhi (by positivity [hb.1])
      (fun z hz ↦ ⟨(G.target_bounds loser z).1,
        (htarget z ⟨hz.1,hz.2.trans hs.2⟩).2⟩)
      (fun z hz ↦ hn loser z ⟨hz.1,hz.2.trans hs.2⟩)).2
    have hnegative : G.x p loser-((3/20 : ℝ)-D/10000) ≤ 0 := by
      linarith [hD.2]
    change mindActivity (G.state p) loser-((3/20 : ℝ)-D/10000) ≤ 0 at hnegative
    have he0 := (Real.exp_pos (-G.data.activity.ν*(s-p))).le
    have hprod := mul_nonpos_of_nonpos_of_nonneg hnegative he0
    dsimp only [referenceActivity] at h
    change mindActivity (G.state s) loser<3/20
    nlinarith [hD.1,hb.2]

end
end MindFormal.A695LogicPaper.TC7
