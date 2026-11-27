import MindFormal.Chapters.Ch03.InitialLead
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set

def initialAnswerTarget (R g S : ℝ) : ℝ := S/(R+S)-g
def initialRivalTarget (R K g S : ℝ) : ℝ := K/(R+S)-g
def initialLead (R K g h S : ℝ) : ℝ :=
  h*(1-initialRivalTarget R K g S/initialAnswerTarget R g S)

/-- FR3 on arbitrary matched supports. The complete common denominator
makes the answer target increase and the positive rival/answer ratio
decrease, hence the lead increases strictly. No fitted rates are used. -/
theorem matched_initial_support {R K g h S S' : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hh : 0 < h)
    (hS : 0 ≤ S) (hSS : S < S')
    (ha : 0 < initialAnswerTarget R g S)
    (hb : 0 < initialRivalTarget R K g S') :
    initialAnswerTarget R g S < initialAnswerTarget R g S' ∧
      initialRivalTarget R K g S'/initialAnswerTarget R g S' <
        initialRivalTarget R K g S/initialAnswerTarget R g S ∧
      initialLead R K g h S < initialLead R K g h S' := by
  have hden : 0 < R+S := by linarith
  have hden' : 0 < R+S' := by linarith
  have hai : initialAnswerTarget R g S < initialAnswerTarget R g S' := by
    dsimp [initialAnswerTarget]
    have hv : S/(R+S) < S'/(R+S') :=
      (div_lt_div_iff₀ hden hden').mpr (by nlinarith)
    linarith
  have ha' : 0 < initialAnswerTarget R g S' := ha.trans hai
  have ident (s : ℝ) (hd : R+s ≠ 0) :
      initialRivalTarget R K g s=
        (K/R*(1-g)-g)-(K/R)*initialAnswerTarget R g s := by
    dsimp [initialRivalTarget,initialAnswerTarget]
    field_simp
    ; ring
  have hk : 0 < K/R := div_pos hK hR
  have hc : 0 < K/R*(1-g)-g := by
    rw [ident S' hden'.ne'] at hb
    nlinarith [mul_pos hk ha']
  have hratio : initialRivalTarget R K g S'/initialAnswerTarget R g S' <
      initialRivalTarget R K g S/initialAnswerTarget R g S := by
    rw [div_lt_div_iff₀ ha' ha,ident S hden.ne',ident S' hden'.ne']
    nlinarith [mul_pos hc (sub_pos.mpr hai)]
  refine ⟨hai,hratio,?_⟩
  dsimp only [initialLead]
  nlinarith

/-- FR5/FR9 endpoint directions in the full reconsideration pool. -/
theorem retained_support_endpoints {R N g S S' : ℝ}
    (hR : 0 < R) (hN : 0 < N) (hS : 0 ≤ S) (hSS : S ≤ S') :
    S/(R+S+N)-g ≤ S'/(R+S'+N)-g ∧
      N/(R+S'+N)-g ≤ N/(R+S+N)-g := by
  have hd : 0 < R+S+N := by linarith
  have hd' : 0 < R+S'+N := by linarith
  constructor
  · have hv := (div_le_div_iff₀ hd hd').mpr (show S*(R+S'+N) ≤ S'*(R+S+N) by
      nlinarith [mul_nonneg (sub_nonneg.mpr hSS) (add_pos hR hN).le])
    linarith
  · have hv := div_le_div_of_nonneg_left hN.le hd (by linarith : R+S+N ≤ R+S'+N)
    linarith

/-- FR1/FR4's category check applies to the actual maximum-rival lead.
Learned preservation of this category until the recorded rating is the
entry's reporting premise; this lemma supplies its initial category. -/
theorem initial_rating_category (F : ℝ → ℝ) (hF : Monotone F)
    {lead lo hi low high : ℝ} (hlead : lead ∈ Icc lo hi)
    (hlow : low ≤ F lo) (hhigh : F hi ≤ high) : F lead ∈ Icc low high :=
  ⟨hlow.trans (hF hlead.1),(hF hlead.2).trans hhigh⟩

end
end MindFormal
