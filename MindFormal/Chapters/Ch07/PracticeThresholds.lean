import MindFormal.Chapters.Ch07.ActRace
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Whole-pool held-query inversions and learned exponential crossing clocks
for LI2.3, LI3.3--4 and LI4.2--3. -/
namespace MindFormal.PracticeThresholds
noncomputable section
open Set

def target (S G g : ℝ) : ℝ := max (max S 0/(max S 0+G)-g) 0
def required (G g h : ℝ) : ℝ := (g+h)/(1-g-h)*G

theorem raw_threshold {S G g h : ℝ} (hG : 0 < G) (hg : 0 ≤ g) (hh : 0 < h) (hgh : g+h<1) :
    h ≤ target S G g ↔ required G g h ≤  S := by
  have hr : 0 < required G g h := by
    unfold required
    exact mul_pos (div_pos (by linarith) (by linarith)) hG
  rw [target,target_floor_iff (le_max_right S 0) hG hh (by linarith)]
  change required G g h ≤  max S 0 ↔ required G g h ≤  S
  rw [le_max_iff,or_iff_left (by linarith)]

theorem query_threshold {S G g gamma chi : ℝ} (hG : 0 < G) (hg : 0 ≤ g)
    (hgamma : 0 < gamma) (hchi : 0 < chi) (hgh : g+chi/gamma<1) :
    chi≤gamma*target S G g ↔ required G g (chi/gamma)≤ S := by
  rw [mul_comm gamma, ← div_le_iff₀ hgamma]
  exact raw_threshold hG hg (div_pos hchi hgamma) hgh

theorem learned_crossing {limit delta rate star N : ℝ} (hd : 0 < delta) (hr : 0 < rate)
    (hs : star < limit) :
    (star ≤ limit-delta*Real.exp (-rate*N) ↔
      (1/rate)*Real.log (delta/(limit-star))≤N) ∧
    (star < limit-delta*Real.exp (-rate*N) ↔
      (1/rate)*Real.log (delta/(limit-star))<N) := by
  let cut := (1/rate)*Real.log (delta/(limit-star))
  have hp : 0 < delta/(limit-star) := div_pos hd (by linarith)
  have he : Real.exp (-rate*cut)=(limit-star)/delta := by
    rw [show -rate*cut= -Real.log (delta/(limit-star)) by dsimp [cut]; field_simp,
      Real.exp_neg,Real.exp_log hp]
    field_simp
  have hle : Real.exp (-rate*N)≤Real.exp (-rate*cut) ↔ cut≤N := by
    rw [Real.exp_le_exp]
    constructor <;> intro h <;> nlinarith
  have hlt : Real.exp (-rate*N)<Real.exp (-rate*cut) ↔ cut<N := by
    rw [Real.exp_lt_exp]
    constructor <;> intro h <;> nlinarith
  rw [he,le_div_iff₀ hd] at hle
  rw [he,lt_div_iff₀ hd] at hlt
  constructor <;> constructor <;> intro h
  · exact hle.mp (by nlinarith)
  · have := hle.mpr h; nlinarith
  · exact hlt.mp (by nlinarith)
  · have := hlt.mpr h; nlinarith

theorem raw_strict {S G g h : ℝ} (hG : 0 < G) (hg : 0 ≤ g)
    (hh : 0 < h) (hgh : g+h < 1) :
    h < target S G g ↔ required G g h < S := by
  have hd : 0 < max S 0+G := by positivity
  have he : 0 < 1-g-h := by linarith
  have hr : 0 < required G g h := by
    unfold required
    exact mul_pos (div_pos (by linarith) (by linarith)) hG
  rw [target, lt_max_iff, or_iff_left (not_lt_of_ge hh.le)]
  have hmid : h < max S 0/(max S 0+G)-g ↔ required G g h < max S 0 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]
    unfold required
    rw [div_mul_eq_mul_div, div_lt_iff₀ he]
    constructor <;> intro hlt <;> nlinarith
  rw [hmid, lt_max_iff, or_iff_left (not_lt_of_ge hr.le)]

/-- A held raw support with context inhibition has exactly LI4.2's test. -/
theorem context {base Q xB xA G g gamma chi : ℝ} (hG : 0 < G) (hg : 0 ≤ g)
    (hgamma : 0 < gamma) (hchi : 0 < chi) (hgh : g+chi/gamma < 1)
    (margin : base-Q*xB < required G g (chi/gamma) ∧ required G g (chi/gamma) < base-Q*xA) :
    ¬chi ≤ gamma*target (base-Q*xB) G g ∧ chi < gamma*target (base-Q*xA) G g := by
  have b := query_threshold (S := base-Q*xB) hG hg hgamma hchi hgh
  refine ⟨fun h ↦ not_le_of_gt margin.1 (b.mp h), ?_⟩
  rw [mul_comm gamma, ← div_lt_iff₀ hgamma]
  exact (raw_strict hG hg (div_pos hchi hgamma) hgh).mpr margin.2

/-- Fading is in sender activity; the negative relation is retained in the
query comparison. No passive decay of a relation is introduced. -/
theorem delay {base req Q x0 nu d : ℝ} (hQ : 0 < Q*x0) (hn : 0 < nu) (hr : req<base) :
    req≤base-Q*(x0*Real.exp (-nu*d)) ↔
      (1/nu)*Real.log ((Q*x0)/(base-req))≤d := by
  have h := (learned_crossing (N := d) hQ hn hr).1
  simpa only [mul_assoc] using h

end
end MindFormal.PracticeThresholds
