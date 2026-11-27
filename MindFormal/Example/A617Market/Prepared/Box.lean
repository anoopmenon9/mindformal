import MindFormal.Example.A617Market.Prepared.EnclosureCoefficients
import MindFormal.Tools.ReceiptTiming.Tube

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming

/-- This scaling is used solely to close an artificial first exit.
It changes neither physical drift nor any regulator. -/
def scale : Coord → ℝ :=
  Sum.elim (fun _ ↦ 100) (Sum.elim (fun _ ↦ 2)
    (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)))

def scaledState (s : MindState Content 2 Unit Unit) : MindState Content 2 Unit Unit :=
  fun c ↦ scale c*s c

theorem scaledState_continuous : Continuous scaledState := by
  apply continuous_pi
  intro c
  exact continuous_const.mul (continuous_apply c)

def scaledPath {H : ℝ} (x : C(HorizonTime H,MindState Content 2 Unit Unit)) :
    C(HorizonTime H,MindState Content 2 Unit Unit) :=
  ⟨fun t ↦ scaledState (x t),scaledState_continuous.comp x.continuous⟩

theorem scaled_coordinate (s r : MindState Content 2 Unit Unit) (c : Coord) :
    |scale c*(s c-r c)| ≤ ‖scaledState s-scaledState r‖ := by
  have h := norm_le_pi_norm (scaledState s-scaledState r) c
  simpa only [Real.norm_eq_abs,Pi.sub_apply,scaledState,mul_sub] using h

theorem scaled_box (s r : MindState Content 2 Unit Unit)
    (h : ‖scaledState s-scaledState r‖ ≤ 1)
    (hrW : ∀ i j,mindRelation r i j=0)
    (hrx : ∀ i,mindActivity r i=referencePresence i)
    (hrr : ∀ i,mindTrace r i ()=referencePresence i)
    (hrv : ∀ i d,|mindValue r i d ()| ≤ 2)
    (hs : PhysicalMindState s) :
    (∀ i j,|mindRelation s i j| ≤ 1/100) ∧
    (∀ i,0 ≤ mindActivity s i ∧ mindActivity s i ≤ 1) ∧
    (∀ i,0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 1) ∧
    (∀ i d,|mindValue s i d ()| ≤ 3) := by
  have hc (c : Coord) := (scaled_coordinate s r c).trans h
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    have hh := hc (.inl (i,j))
    change |100*(mindRelation s i j-mindRelation r i j)| ≤ 1 at hh
    rw [hrW,sub_zero,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 100)] at hh
    linarith
  · intro i
    have hh := abs_le.mp (hc (.inr (.inl i)))
    change -1 ≤ 2*(mindActivity s i-mindActivity r i) ∧
      2*(mindActivity s i-mindActivity r i) ≤ 1 at hh
    rw [hrx] at hh
    exact ⟨hs.1 i,by linarith [(referencePresence_bounds i).2]⟩
  · intro i
    have hh := abs_le.mp (hc (.inr (.inr (.inr (i,())))))
    change -1 ≤ 2*(mindTrace s i ()-mindTrace r i ()) ∧
      2*(mindTrace s i ()-mindTrace r i ()) ≤ 1 at hh
    rw [hrr] at hh
    exact ⟨hs.2 i (),by linarith [(referencePresence_bounds i).2]⟩
  · intro i d
    have hh := hc (.inr (.inr (.inl (i,d,()))))
    change |1*(mindValue s i d ()-mindValue r i d ())| ≤ 1 at hh
    rw [one_mul] at hh
    have he := (abs_add_le (mindValue s i d ()-mindValue r i d ()) (mindValue r i d ()))
    rw [sub_add_cancel] at he
    linarith [hrv i d]

theorem scaled_error {w ex ev : ℝ} (s r : MindState Content 2 Unit Unit)
    (hW : ∀ i j,|mindRelation s i j-mindRelation r i j| ≤ w)
    (hx : ∀ i,|mindActivity s i-mindActivity r i| ≤ ex)
    (hr : ∀ i,|mindTrace s i ()-mindTrace r i ()| ≤ ex)
    (hv : ∀ i d,|mindValue s i d ()-mindValue r i d ()| ≤ ev)
    (hw : 100*w < 1) (he : 2*ex < 1) (hv1 : ev < 1) :
    ‖scaledState s-scaledState r‖ < 1 := by
  apply (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)).mpr
  intro c
  rw [Real.norm_eq_abs]
  change |scale c*s c-scale c*r c| < 1
  rw [← mul_sub,abs_mul]
  rcases c with ⟨i,j⟩ | (i | (⟨i,d,t⟩ | ⟨i,l⟩))
  · change |(100:ℝ)| * |mindRelation s i j-mindRelation r i j| < 1
    norm_num
    linarith [hW i j]
  · change |(2:ℝ)| * |mindActivity s i-mindActivity r i| < 1
    norm_num
    linarith [hx i]
  · cases t
    change |(1:ℝ)| * |mindValue s i d ()-mindValue r i d ()| < 1
    norm_num only [abs_one,one_mul]
    exact (hv i d).trans_lt hv1
  · cases l
    change |(2:ℝ)| * |mindTrace s i ()-mindTrace r i ()| < 1
    norm_num
    linarith [hr i]

end
end MindFormal.A617Market.Prepared
