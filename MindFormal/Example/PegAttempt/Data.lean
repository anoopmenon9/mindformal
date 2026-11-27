import MindFormal.Run.RationalCorridor
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option synthInstance.maxSize 4096

/-! Exact rational mind and schedule extracted from the preserved mind_builder output.
Admission and well-posedness are checked here; Preparation holds the numerical certificate. -/
namespace MindFormal
open RationalMind

/-- 02.20: piece 0 of the schedule. -/
def pegPreparationSchedulePiece0 : SchedulePiece 3 where
  dur := 1/40
  input := ![[10], [10], [1/10000]]
  focus := fun _ ↦ 0

/-- 02.20: piece 1 of the schedule. -/
def pegPreparationSchedulePiece1 : SchedulePiece 3 where
  dur := 1/40
  input := ![[10], [10], [1/10000]]
  focus := fun _ ↦ 0

/-- 02.20: piece 2 of the schedule. -/
def pegPreparationSchedulePiece2 : SchedulePiece 3 where
  dur := 1/40
  input := ![[10], [10], [1/10000]]
  focus := fun _ ↦ 0

/-- 02.20: piece 3 of the schedule. -/
def pegPreparationSchedulePiece3 : SchedulePiece 3 where
  dur := 1/40
  input := ![[10], [10], [1/10000]]
  focus := fun _ ↦ 0

/-- 02.12, 02.20: The finite instruction-pair preparation, retaining full I-III/D4 and moving gain. -/
def pegPreparationRational : RationalMind 3 1 Unit Unit (Fin 15) where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/10
  β := 1/2
  η := fun _ ↦ 1/100
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1/100000000
  residue := fun _ ↦ 1/1000
  presence := fun _ ↦ 1
  delivery := ![![0, 0, 1]]
  response := fun _ _ ↦ 1
  gainFloor := 1/100
  gainWeight := fun _ _ ↦ 1/100
  gainCap := 1
  sensed := Finset.univ
  primary := {2}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := ![true, true, false]
  awarenessBar := 2
  attentionBar := 2
  actionBar := 4
  pause := fun _ ↦ 4
  loading := fun v ↦ match v with
    | .inl (i, j) => ![![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]]] i j
    | .inr (.inl i) => ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]] i
    | .inr (.inr (.inl (i, b, _))) => ![![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]] i b
    | .inr (.inr (.inr _)) => (fun _ ↦ 0)
  start := fun v ↦ match v with
    | .inl _ => 0
    | .inr (.inl _) => 1/100
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 1/100
  schedule := [pegPreparationSchedulePiece0, pegPreparationSchedulePiece1, pegPreparationSchedulePiece2, pegPreparationSchedulePiece3]

/-- 02.12: the data are admissible, decided by the kernel. -/
theorem pegPreparationRational_admissible : pegPreparationRational.Admissible := by decide +kernel

/-- 02.20: the data are well posed, decided by the kernel. -/
theorem pegPreparationRational_wellPosed : pegPreparationRational.WellPosed := by decide +kernel

end MindFormal
