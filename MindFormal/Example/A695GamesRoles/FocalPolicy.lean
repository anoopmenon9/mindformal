import MindFormal.Example.A695GamesRoles.FocalPath

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair

def policyLabel (arm : Bool) : Fin 7 := if arm then 0 else 1
def policyRival (arm : Bool) : Fin 7 := if arm then 1 else 0

theorem query_policy_gap (arm : Bool) (x : Fin 7 → ℝ)
    (h2 : (1/100000000 : ℝ) ≤ x 2) (h3 : (1/100000000 : ℝ) ≤ x 3)
    (hD : |(1-forecast arm)*x 2-forecast arm*x 3+
      (1-2*forecast arm)*(1/10000000000)| ≤ 102*tiny) :
    (1/10000000 : ℝ) ≤ queryRaw arm x (policyLabel arm)-queryRaw arm x (policyRival arm) := by
  have hd := abs_le.mp hD
  cases arm <;> norm_num [forecast,tiny] at hd
  all_goals norm_num [queryRaw,queryDrive,queryLinks,policyLabel,policyRival]
  all_goals linarith [hd.1,hd.2]

variable (G : SharpPath 7 2 Unit Unit) {K : ℕ} {epsilon : ℝ} {arm : Bool}
    (he : 0 < epsilon) (hd : G.data=nativeData 0 K epsilon he)

include hd in
theorem focal_policy_targets {t : ℝ}
    (hP : actualPool G t ∈ Icc (99 : ℝ) 10000)
    (hx : ∀ i,mindActivity (G.state t) i ∈ Icc (0 : ℝ) 2)
    (h2 : (1/100000000 : ℝ) ≤ mindActivity (G.state t) 2)
    (h3 : (1/100000000 : ℝ) ≤ mindActivity (G.state t) 3)
    (hSum : mindActivity (G.state t) 2+mindActivity (G.state t) 3 ≤ 9/20)
    (hD : |(1-forecast arm)*mindActivity (G.state t) 2-
      forecast arm*mindActivity (G.state t) 3+(1-2*forecast arm)*(1/10000000000)| ≤ 102*tiny)
    (hJ : ∀ i : Fin 7,i.val < 5 →
      |actualInput G t i-max (queryRaw arm (mindActivity (G.state t)) i) 0| ≤ 19*tiny) :
    (3/2000 : ℝ) ≤ G.target (policyLabel arm) t ∧
      (1/1000000000000 : ℝ) ≤ G.target (policyLabel arm) t-G.target (policyRival arm) t := by
  let x := mindActivity (G.state t)
  have hraw0 : 2 ≤ queryRaw arm x 0 := by
    norm_num [queryRaw,queryDrive,queryLinks]
    have ha := (hx 2).1
    have hb := (hx 3).1
    change x 2+x 3 ≤ 9/20 at hSum
    change 0 ≤ x 2 at ha
    change 0 ≤ x 3 at hb
    linarith
  have hraw1 : 20 ≤ queryRaw arm x 1 := by
    norm_num [queryRaw,queryDrive,queryLinks]
    have ha := (hx 2).1
    have hb := (hx 3).1
    change 0 ≤ x 2 at ha
    change 0 ≤ x 3 at hb
    linarith
  have herr0 := hJ 0 (by norm_num)
  have herr1 := hJ 1 (by norm_num)
  change |actualInput G t 0-max (queryRaw arm x 0) 0| ≤ _ at herr0
  change |actualInput G t 1-max (queryRaw arm x 1) 0| ≤ _ at herr1
  rw [max_eq_left (by linarith : 0 ≤ queryRaw arm x 0)] at herr0
  rw [max_eq_left (by linarith : 0 ≤ queryRaw arm x 1)] at herr1
  have hgap := query_policy_gap arm x h2 h3 hD
  have hg : G.data.activity.g=1/10000000000 := by rw [hd,(native_parameters 0 K epsilon he).2.2.1]
  have hact (i : Fin 7) (hi : i=0 ∨ i=1) :
      G.target i t=actualInput G t i/actualPool G t-1/10000000000 := by
    have hj : 1 ≤ actualInput G t i := by
      rcases hi with rfl | rfl
      · have ha := abs_le.mp herr0
        norm_num [tiny] at ha
        linarith [ha.1]
      · have ha := abs_le.mp herr1
        norm_num [tiny] at ha
        linarith [ha.1]
    have hshare : (1/10000 : ℝ) ≤ actualInput G t i/actualPool G t := by
      apply (le_div_iff₀ (actualPool_positive G t)).mpr
      nlinarith [hP.2]
    change max (actualInput G t i/actualPool G t-G.data.activity.g) 0=_
    rw [hg,max_eq_left (by linarith : 0 ≤ actualInput G t i/actualPool G t-1/10000000000)]
  have hside (i : Fin 7) (hi : i=0 ∨ i=1) := hact i hi
  have hlabels : policyLabel arm=0 ∨ policyLabel arm=1 := by cases arm <;> simp [policyLabel]
  have hrivals : policyRival arm=0 ∨ policyRival arm=1 := by cases arm <;> simp [policyRival]
  have hjgap : (1/100000000 : ℝ) ≤ actualInput G t (policyLabel arm)-actualInput G t (policyRival arm) := by
    have ha := abs_le.mp herr0
    have hb := abs_le.mp herr1
    norm_num [tiny] at ha hb
    cases arm <;> norm_num [policyLabel,policyRival] at hgap ⊢ <;> linarith [ha.1,ha.2,hb.1,hb.2]
  have hjfav : (199/10 : ℝ) ≤ actualInput G t (policyLabel arm) := by
    have ha := abs_le.mp herr0
    have hb := abs_le.mp herr1
    norm_num [tiny] at ha hb
    cases arm <;> norm_num [policyLabel,policyRival] at hgap ⊢ <;> linarith [ha.1,hb.1]
  constructor
  · rw [hside _ hlabels]
    have hshare : (19/10000 : ℝ) ≤ actualInput G t (policyLabel arm)/actualPool G t := by
      apply (le_div_iff₀ (actualPool_positive G t)).mpr
      nlinarith [hP.2]
    linarith
  · rw [hside _ hlabels,hside _ hrivals]
    have hshare : (1/1000000000000 : ℝ) ≤
        (actualInput G t (policyLabel arm)-actualInput G t (policyRival arm))/actualPool G t := by
      apply (le_div_iff₀ (actualPool_positive G t)).mpr
      nlinarith [hP.2]
    rw [sub_div] at hshare
    linarith

end
end MindFormal.A695GamesRoles.Learner
