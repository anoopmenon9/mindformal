import MindFormal.Example.A617Market.Prepared.Population
import MindFormal.Example.ReceiptTiming.Numbers

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

def referenceApproval (K : ℝ) : ℝ :=
  (5/2)*K+(4/5-(5/2)*K)*Real.exp (-(8/5:ℝ))-1-
    (1/40)*(1-Real.exp (-(16/5:ℝ)))

theorem reference_approval (K : ℝ) : Acquired.approval (reference K 10)=referenceApproval K := by
  norm_num [reference,Acquired.held_approval,referenceValues,referenceApproval]
  ring

theorem control_reference_margins :
    (73374/100000:ℝ) < referenceApproval (controlReward 0) ∧
    referenceApproval (controlReward 1) < -64/1000 ∧
    (135/1000:ℝ) < referenceApproval (controlReward 2) ∧
    referenceApproval (controlReward 3) < -64/1000 ∧
    (135/1000:ℝ) < referenceApproval (controlReward 4) ∧
    referenceApproval (controlReward 5) < -64/1000 := by
  let q := Real.exp (-4/5:ℝ)
  have hq : (44932896/100000000:ℝ) < q ∧ q < 44932897/100000000 :=
    exp_four_fifths_bounds
  have he₂ : Real.exp (-8/5:ℝ)=q^2 := by
    dsimp [q]
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have he₄ : Real.exp (-16/5:ℝ)=q^4 := by
    rw [show (-16/5:ℝ)=(-8/5)+(-8/5) by ring,Real.exp_add,he₂]
    ring
  have hq₂ : (44932896/100000000:ℝ)^2 < q^2 ∧ q^2 < (44932897/100000000:ℝ)^2 := by
    constructor <;> nlinarith [sq_nonneg (q-44932896/100000000),
      sq_nonneg (q-44932897/100000000)]
  have hq₄ : (44932896/100000000:ℝ)^4 < q^4 ∧ q^4 < (44932897/100000000:ℝ)^4 := by
    constructor <;> nlinarith [sq_nonneg (q^2-(44932896/100000000:ℝ)^2),
      sq_nonneg (q^2-(44932897/100000000:ℝ)^2)]
  norm_num only [controlReward,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    Fin.zero_eta,Fin.isValue] at *
  simp only [referenceApproval,he₂,he₄]
  constructor
  · nlinarith [hq₂.1,hq₂.2,hq₄.1,hq₄.2]
  constructor
  · nlinarith [hq₂.1,hq₂.2,hq₄.1,hq₄.2]
  constructor
  · nlinarith [hq₂.1,hq₂.2,hq₄.1,hq₄.2]
  constructor
  · nlinarith [hq₂.1,hq₂.2,hq₄.1,hq₄.2]
  constructor <;> nlinarith [hq₂.1,hq₂.2,hq₄.1,hq₄.2]

variable {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} {hε : 0 < ε} {c : Control}
  {G : EquationGround Ω Source} {hG : CompletedEquationGround G} {ω : Ω}

def controlState (hε : 0 < ε) (c : Control) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) :=
  ((controlExperiment hε c G hG).supportHistory ω).state t

theorem ControlTube.activity (T : ControlTube hε c G hG ω) {t : ℝ}
    (ht : t ∈ Icc 0 (10:ℝ)) (i : Content) :
    |mindActivity (controlState hε c G hG ω t) i-referencePresence i| ≤ presenceError ε noiseRadius := by
  have hh := T.tube.activity t ht i
  rw [recordedPath_state hε (controlReward_bounds c).1
    ((controlReward_bounds c).2.trans (by norm_num : (4/5:ℝ) ≤ 1))
    G hG ω T.good ⟨ht.1,by linarith [ht.2]⟩] at hh
  exact hh

theorem ControlTube.value (T : ControlTube hε c G hG ω) {t : ℝ}
    (ht : t ∈ Icc 0 (10:ℝ)) (i : Content) (d : Fin 2) :
    |mindValue (controlState hε c G hG ω t) i d ()-
      mindValue (reference (controlReward c) t) i d ()| ≤ valueError ε noiseRadius := by
  have hh := T.tube.value t ht i d
  rw [recordedPath_state hε (controlReward_bounds c).1
    ((controlReward_bounds c).2.trans (by norm_num : (4/5:ℝ) ≤ 1))
    G hG ω T.good ⟨ht.1,by linarith [ht.2]⟩] at hh
  exact hh

theorem ControlTube.approval_bound (T : ControlTube hε c G hG ω) :
    |Acquired.approval (controlState hε c G hG ω 10)-referenceApproval (controlReward c)| ≤
      4*valueError ε noiseRadius := by
  have ha := abs_le.mp (T.value (t:=10) (by norm_num) a 0)
  have hb := abs_le.mp (T.value (t:=10) (by norm_num) a 1)
  have hc := abs_le.mp (T.value (t:=10) (by norm_num) b 0)
  have hd := abs_le.mp (T.value (t:=10) (by norm_num) b 1)
  rw [← reference_approval]
  apply abs_le.mpr
  dsimp only [Acquired.approval]
  constructor <;> linarith

theorem ControlTube.score_bound (T : ControlTube hε c G hG ω) (i : Content) :
    |Acquired.nativeO (controlState hε c G hG ω 10) i-
      Acquired.nativeO (reference (controlReward c) 10) i| ≤
        presenceError ε noiseRadius+2*valueError ε noiseRadius := by
  have hx := abs_le.mp (T.activity (t:=10) (by norm_num) i)
  have hp := abs_le.mp (T.value (t:=10) (by norm_num) i 0)
  have hn := abs_le.mp (T.value (t:=10) (by norm_num) i 1)
  rw [← (reference_presence (controlReward c) 10 i).1] at hx
  apply abs_le.mpr
  dsimp only [Acquired.nativeO]
  constructor <;> linarith

theorem prepared_error_small (hε1 : ε ≤ 1/1000000000000) :
    4*valueError ε noiseRadius < 49/1000 ∧
    2*presenceError ε noiseRadius+4*valueError ε noiseRadius < 49/1000 := by
  dsimp only [valueError,presenceError,noiseRadius]
  constructor <;> linarith

theorem ControlTube.prepared_approval (T : ControlTube hε 0 G hG ω)
    (hε1 : ε ≤ 1/1000000000000) :
    (68/100:ℝ) < Acquired.approval (controlState hε 0 G hG ω 10) := by
  have hh := (abs_le.mp T.approval_bound).1
  linarith [control_reference_margins.1,(prepared_error_small hε1).1]

theorem ControlTube.control_signs
    (hε1 : ε ≤ 1/1000000000000) (T : ∀ c : Control,ControlTube hε c G hG ω) :
    Acquired.approval (controlState hε 1 G hG ω 10) < 0 ∧
    0 < Acquired.approval (controlState hε 2 G hG ω 10) ∧
    Acquired.approval (controlState hε 3 G hG ω 10) < 0 ∧
    0 < Acquired.approval (controlState hε 4 G hG ω 10) ∧
    Acquired.approval (controlState hε 5 G hG ω 10) < 0 := by
  have hh := fun c ↦ abs_le.mp (T c).approval_bound
  have hs := (prepared_error_small hε1).1
  have hr := control_reference_margins
  exact ⟨by linarith [(hh 1).2,hr.2.1],by linarith [(hh 2).1,hr.2.2.1],
    by linarith [(hh 3).2,hr.2.2.2.1],by linarith [(hh 4).1,hr.2.2.2.2.1],
    by linarith [(hh 5).2,hr.2.2.2.2.2]⟩

end
end MindFormal.A617Market.Prepared
