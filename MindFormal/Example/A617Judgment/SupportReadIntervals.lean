import MindFormal.Example.A617Judgment.SupportReadBattery
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.ReadCertificate
noncomputable section
open Set Episodes
open scoped NNReal
variable {d : ℕ} {P : Parameters d} {D : Curriculum P}
    {Q : Generator (Fin d)} {π : Fin d → ℝ} {T Lb H : ℝ≥0} {background : ℝ}
    {C : AcquisitionCertificate P D Q π T}
    {J : ReadCertificate P D Q π T Lb H background C}
    {Ω : Type*} [MeasurableSpace Ω]
    {E : StateExperiment Ω (d + 3) 2 Unit Unit (Coord d)} {M : Finset (Fin d)} {ω : Ω}

/-- A calibrated nondecreasing instrument transports the proved native
activity enclosure to read intervals, retaining its clipped lower end. -/
theorem NativeRead.read_interval (h : J.NativeRead E M ω)
    (f : ℝ → ℝ) (hf : Monotone f) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Port d) :
    f (max (J.curve M t i-J.activityError) 0) ≤
      f (mindActivity ((E.supportHistory ω).state (T+Lb+t)) i) ∧
    f (mindActivity ((E.supportHistory ω).state (T+Lb+t)) i) ≤
      f (J.curve M t i+J.activityError) := by
  have he := abs_le.mp (h.2.2.2.2.1 t ht i)
  have hx : 0 ≤ mindActivity ((E.supportHistory ω).state (T+Lb+t)) i :=
    ((E.supportHistory ω).realPath (T+Lb+t)).property.1 i
  exact ⟨hf (max_le (by linarith) hx),hf (by linarith)⟩

end
end MindFormal.A617Judgment.SupportLearning.ReadCertificate
