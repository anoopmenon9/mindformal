import MindTag
import MindFormal.Tools.A640SharedReports.MixedGame

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports.MixedGame
noncomputable section
open Set
open scoped BigOperators

/-- KM1.14. P: independent Bool send choices, within-kind symmetric,
with their explicit product masses on every full send/withhold profile.
H: the two probabilities lie in [0,1]. Steps: none. C: both product laws
are normalized/nonnegative and their actual complementary-send success
probability is the printed product. Common signals need a different law. -/
@[clause "19.28" 42]
theorem result_19_28_42_L642 {p q:ℝ} (hp:p∈Icc (0:ℝ) 1) (hq:q∈Icc (0:ℝ) 1) (k l:ℕ) :
    ((∀ s,0 ≤ mass p k s) ∧ (∑ s,mass p k s)=1) ∧
    ((∀ t,0 ≤ mass q l t) ∧ (∑ t,mass q l t)=1) ∧
    successChance p q k l=(1-(1-p)^k)*(1-(1-q)^l) :=
  ⟨⟨mass_nonnegative hp k,mass_total p k⟩,⟨mass_nonnegative hq l,mass_total q l⟩,
    success_eq p q k l⟩

/-- KM1.14. P: each member's actual send and withhold payoff, averaged
over the independent choices of its k-1 or l-1 other same-kind members and
all opposite-kind members. H: product probabilities in [0,1]. Steps:
none. C: both exact unilateral sending advantages and the exhaustive
mixed own-menu Nash conditions, including endpoints and indifference.
These are the declared game; no native private-contrast fit is presumed. -/
@[clause "19.28" 63]
theorem result_19_28_43_63_L642 {p q:ℝ} (hp:p∈Icc (0:ℝ) 1) (hq:q∈Icc (0:ℝ) 1)
    (b cA cB:ℝ) (k l:ℕ) :
    (sendValue p q b cA (k-1) l-holdValue p q b (k-1) l=
      b*(1-p)^(k-1)*(1-(1-q)^l)-cA) ∧
    (sendValue q p b cB (l-1) k-holdValue q p b (l-1) k=
      b*(1-q)^(l-1)*(1-(1-p)^k)-cB) ∧
    (BestResponse p (sendValue p q b cA (k-1) l) (holdValue p q b (k-1) l) ↔
      (b*(1-p)^(k-1)*(1-(1-q)^l)-cA<0 → p=0) ∧
      (0<b*(1-p)^(k-1)*(1-(1-q)^l)-cA → p=1)) ∧
    (BestResponse q (sendValue q p b cB (l-1) k) (holdValue q p b (l-1) k) ↔
      (b*(1-q)^(l-1)*(1-(1-p)^k)-cB<0 → q=0) ∧
      (0<b*(1-q)^(l-1)*(1-(1-p)^k)-cB → q=1)) := by
  refine ⟨advantage p q b cA k l,advantage q p b cB l k,?_,?_⟩
  · simpa only [advantage] using best_response_iff (send:=sendValue p q b cA (k-1) l)
      (hold:=holdValue p q b (k-1) l) hp
  · simpa only [advantage] using best_response_iff (send:=sendValue q p b cB (l-1) k)
      (hold:=holdValue q p b (l-1) k) hq

/-- KM1.14. P: each member's actual send and withhold payoff, averaged
over the independent choices of its k-1 or l-1 other same-kind members and
all opposite-kind members. H: product probabilities in [0,1]. Steps:
none. C: both exact unilateral sending advantages and the exhaustive
mixed own-menu Nash conditions, including endpoints and indifference.
These are the declared game; no native private-contrast fit is presumed. -/
@[clause "19.28" 43]
theorem result_19_28_43_63_L642_clause_43 {p q:ℝ} (hp:p∈Icc (0:ℝ) 1) (hq:q∈Icc (0:ℝ) 1)
    (b cA cB:ℝ) (k l:ℕ) :
    (sendValue p q b cA (k-1) l-holdValue p q b (k-1) l=
      b*(1-p)^(k-1)*(1-(1-q)^l)-cA) ∧
    (sendValue q p b cB (l-1) k-holdValue q p b (l-1) k=
      b*(1-q)^(l-1)*(1-(1-p)^k)-cB) ∧
    (BestResponse p (sendValue p q b cA (k-1) l) (holdValue p q b (k-1) l) ↔
      (b*(1-p)^(k-1)*(1-(1-q)^l)-cA<0 → p=0) ∧
      (0<b*(1-p)^(k-1)*(1-(1-q)^l)-cA → p=1)) ∧
    (BestResponse q (sendValue q p b cB (l-1) k) (holdValue q p b (l-1) k) ↔
      (b*(1-q)^(l-1)*(1-(1-p)^k)-cB<0 → q=0) ∧
      (0<b*(1-q)^(l-1)*(1-(1-p)^k)-cB → q=1)) := by
  refine ⟨advantage p q b cA k l,advantage q p b cB l k,?_,?_⟩
  · simpa only [advantage] using best_response_iff (send:=sendValue p q b cA (k-1) l)
      (hold:=holdValue p q b (k-1) l) hp
  · simpa only [advantage] using best_response_iff (send:=sendValue q p b cB (l-1) k)
      (hold:=holdValue q p b (l-1) k) hq

/-- KM1.14. P: actual product-strategy mean task payoff, formed by
averaging each kind's own mixed send/withhold payoff over every member.
H: both kinds present. Steps: none. C: the full success-minus-sending-cost
formula. Changed reliability, crowding or benefit changes this game. -/
@[clause "19.28" 44]
theorem result_19_28_44_L642 (p q b cA cB:ℝ) {k l:ℕ} (hk:1 ≤ k) (hl:1 ≤ l) :
    meanPayoff p q b cA cB k l=b*successChance p q k l-
      ((k:ℝ)*cA*p+(l:ℝ)*cB*q)/(k+l:ℕ) := meanPayoff_eq p q b cA cB hk hl

end
end MindFormal.A640SharedReports.MixedGame
