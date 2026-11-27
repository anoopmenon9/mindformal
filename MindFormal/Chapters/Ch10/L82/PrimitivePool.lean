import MindFormal.Example.PageFunctions
import MindFormal.Chapters.Ch10.L82.ProgramBill

set_option linter.style.header false
set_option linter.style.whitespace false

/-! CR0.1--CR0.3's numerical room for one or two foreground contents.
These are complete-pool inequalities. They leave the particular native
interpreter's admission, continuing row enclosure, re-entry, release and
paper/world construction as separate obligations. No scalar inequality
here is an implementation certificate. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set

def backgroundRaw : ℝ := 1
def foregroundRaw (n : ℝ) : ℝ := 4*n+1
def activityFloor (n : ℝ) : ℝ := 1/(128*n)
def activityRoom (n : ℝ) : ℝ := 1/(256*n)
def primitiveTarget (n raw pool : ℝ) : ℝ := max (raw/pool-activityFloor n) 0

theorem sensory_background_bounds {n : ℝ} (hn : 4≤n) :
    0<1/(4*n+1) ∧ 1/(4*n+1)≤1 := by
  have hd : 0<4*n+1 := by linarith
  refine ⟨div_pos one_pos hd,(div_le_one hd).mpr ?_⟩
  linarith

theorem sensory_foreground_exact {n : ℝ} (hn : 4≤n) :
    (4*n+1)/(4*n+1)=1 := div_self (by linarith)

theorem one_foreground_total {n : ℝ} : (n-1)+foregroundRaw n=5*n := by
  unfold foregroundRaw
  ring

theorem two_foreground_total {n : ℝ} : (n-2)+2*foregroundRaw n=9*n := by
  unfold foregroundRaw
  ring

/-- The raw discrepancy uses the full relation/activity product and
all three drive/residue corrections in the source's stopped box. -/
theorem raw_discrepancy_small {n K χ : ℝ} (hn : 4≤n)
    (hK : K≤1/(64*n)) (hχ : χ≤1/(4096*n)) : 4*n*K+5*χ<1/8 := by
  have hn0 : 0<n := by linarith
  have hK' := (le_div_iff₀ (by positivity : 0<64*n)).mp hK
  have hχ' := (le_div_iff₀ (by positivity : 0<4096*n)).mp hχ
  have hχbound : χ≤1/16384 := by
    by_cases hc : χ≤0
    · linarith
    · have hc0 : 0≤χ := (lt_of_not_ge hc).le
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) hc0]
  nlinarith

theorem full_pool_bounds {n pool : ℝ} (hn : 4≤n)
    (hl : 1+5*n-n/8≤pool) (hu : pool≤1+9*n+n/8) :
    0<pool ∧ (39/8)*n≤pool ∧ pool≤(77/8)*n := by
  constructor
  · linarith
  · constructor <;> linarith

theorem foreground_share {n raw pool : ℝ}
    (hraw : 4*n<raw) (hp : 0<pool) (hu : pool≤(77/8)*n) :
    (32/77:ℝ)<raw/pool := by
  apply (lt_div_iff₀ hp).mpr
  linarith

theorem background_share {n raw pool : ℝ} (hn : 4≤n)
    (hraw : raw<9/8) (hp : 0<pool) (hl : (39/8)*n≤pool) :
    raw/pool<12/100 := by
  apply (div_lt_iff₀ hp).mpr
  linarith

theorem floor_upper {n : ℝ} (hn : 4≤n) : activityFloor n≤1/512 := by
  unfold activityFloor
  apply (div_le_iff₀ (by positivity : 0<128*n)).mpr
  nlinarith

theorem foreground_target {n raw pool : ℝ} (hn : 4≤n)
    (hraw : 4*n<raw) (hp : 0<pool) (hu : pool≤(77/8)*n) :
    (41/100:ℝ)<primitiveTarget n raw pool := by
  have hs := foreground_share hraw hp hu
  have hg := floor_upper hn
  have hm : (41/100:ℝ)<raw/pool-activityFloor n := by linarith
  exact hm.trans_le (le_max_left _ _)

theorem background_target {n raw pool : ℝ} (hn : 4≤n)
    (hraw : raw<9/8) (hp : 0<pool) (hl : (39/8)*n≤pool) :
    primitiveTarget n raw pool<12/100 := by
  have hs := background_share hn hraw hp hl
  have hg : 0≤activityFloor n := by unfold activityFloor; positivity
  exact max_lt_iff.mpr ⟨by linarith,by norm_num⟩

theorem minimum_share {n raw pool : ℝ} (hn : 4≤n)
    (hraw : 7/8<raw) (hp : 0<pool) (hu : pool≤(77/8)*n) :
    1/(11*n)<raw/pool := by
  have hn0 : 0<n := by linarith
  have he : (1/(11*n))*((77/8)*n)=(7/8:ℝ) := by field_simp; ring
  apply (lt_div_iff₀ hp).mpr
  calc
    (1/(11*n))*pool≤(1/(11*n))*((77/8)*n) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 7/8 := he
    _ < raw := hraw

theorem minimum_target {n raw pool : ℝ} (hn : 4≤n)
    (hraw : 7/8<raw) (hp : 0<pool) (hu : pool≤(77/8)*n) :
    2*activityRoom n<primitiveTarget n raw pool := by
  have hn0 : 0<n := by linarith
  have hs := minimum_share hn hraw hp hu
  have he : 1/(11*n)-activityFloor n-2*activityRoom n=(117/1408-1/128)/n := by
    unfold activityFloor activityRoom
    field_simp
    ring
  have hd : 0<(117/1408-1/128:ℝ)/n := div_pos (by norm_num) hn0
  have hstrict : 2*activityRoom n<raw/pool-activityFloor n := by linarith
  exact hstrict.trans_le (le_max_left _ _)

/-- The scalar score estimate holds for every value vector, so it
does not require a common learning rate or bounded learned values. -/
theorem foreground_score {n χ x : ℝ} (hn : 4≤n) (hχ : 0<χ)
    (hχmax : χ≤1/(4096*n)) (hx : (41/100:ℝ)<x)
    (v : PageFamily.Values) : (40/100:ℝ)<PageFamily.score χ (x,v) := by
  have hn0 : 0<n := by linarith
  have hc := (le_div_iff₀ (by positivity : 0<4096*n)).mp hχmax
  have hχb : χ≤1/16384 := by nlinarith
  have he := (abs_lt.mp (PageFamily.score_error hχ (x,v))).1
  dsimp only at he
  linarith

theorem background_score {n χ x : ℝ} (hn : 4≤n) (hχ : 0<χ)
    (hχmax : χ≤1/(4096*n)) (hx : x<12/100)
    (v : PageFamily.Values) : PageFamily.score χ (x,v)<13/100 := by
  have hn0 : 0<n := by linarith
  have hc := (le_div_iff₀ (by positivity : 0<4096*n)).mp hχmax
  have hχb : χ≤1/16384 := by nlinarith
  have he := (abs_lt.mp (PageFamily.score_error hχ (x,v))).2
  dsimp only at he
  linarith

theorem final_awareness_separation {foreground other : ℝ}
    (hf : (40/100:ℝ)<foreground) (ho : other<13/100) :
    (1/5:ℝ)≤foreground ∧ ¬ (1/5:ℝ)≤other := by
  constructor <;> linarith

end
end MindFormal.Logic.L82.Paper
