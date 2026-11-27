import MindFormal.Run.RationalEnclosure
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-!
02.20: RC2 paragraph 1's control, early probe: two contents (the target 0 and the cue 1), c = 0 so no relation is written, R = 0, a joint presentation of input four for 1/2, a blank of 1/8, then a cue-only probe of 1/8.
Written by `tools/mind_builder.py` from `RecallEarlyCertificate.json`; regenerate it rather than edit it. The data
with a schedule of 11 pieces, a certificate (input tolerance 0, largest radius 221/12500),
and the three facts the kernel decides: the data are admissible, they are well posed, and the certificate
checks.
-/

namespace MindFormal
open RationalMind

/-- 02.20: piece 0 of the schedule. -/
def recallEarlySchedulePiece0 : SchedulePiece 2 where
  dur := 1/64
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 1 of the schedule. -/
def recallEarlySchedulePiece1 : SchedulePiece 2 where
  dur := 1/64
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 2 of the schedule. -/
def recallEarlySchedulePiece2 : SchedulePiece 2 where
  dur := 1/32
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 3 of the schedule. -/
def recallEarlySchedulePiece3 : SchedulePiece 2 where
  dur := 1/16
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 4 of the schedule. -/
def recallEarlySchedulePiece4 : SchedulePiece 2 where
  dur := 1/8
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 5 of the schedule. -/
def recallEarlySchedulePiece5 : SchedulePiece 2 where
  dur := 1/8
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 6 of the schedule. -/
def recallEarlySchedulePiece6 : SchedulePiece 2 where
  dur := 1/8
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 7 of the schedule. -/
def recallEarlySchedulePiece7 : SchedulePiece 2 where
  dur := 1/8
  input := fun _ ↦ [0]
  focus := fun _ ↦ 0

/-- 02.20: piece 8 of the schedule. -/
def recallEarlySchedulePiece8 : SchedulePiece 2 where
  dur := 1/32
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 9 of the schedule. -/
def recallEarlySchedulePiece9 : SchedulePiece 2 where
  dur := 1/32
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 10 of the schedule. -/
def recallEarlySchedulePiece10 : SchedulePiece 2 where
  dur := 1/16
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.12, 02.20: RC2 paragraph 1's control, early probe: two contents (the target 0 and the cue 1), c = 0 so no relation is written, R = 0, a joint presentation of input four for 1/2, a blank of 1/8, then a cue-only probe of 1/8. -/
def recallEarlyRational : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8) where
  horizons := [0]
  rates := [0]
  ν := 1
  σ := 1
  g := 1/100
  β := 1/2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 0
  delivery := fun _ _ ↦ 0
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := ∅
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 133/1000
  attentionBar := 2
  actionBar := 3
  pause := fun _ ↦ 1
  loading := fun v ↦ match v with
    | .inl (i, j) => ![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]]] i j
    | .inr (.inl i) => ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]] i
    | .inr (.inr (.inl (i, b, t))) => ![![![![0, 0, 0, 0, 0, 0, 1, 0]]], ![![![0, 0, 0, 0, 0, 0, 0, 1]]]] i b t
    | .inr (.inr (.inr _)) => (fun _ ↦ 0)
  start := fun v ↦ match v with
    | .inl _ => 0
    | .inr (.inl _) => 1/100
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 1/100
  schedule := [recallEarlySchedulePiece0, recallEarlySchedulePiece1, recallEarlySchedulePiece2, recallEarlySchedulePiece3, recallEarlySchedulePiece4, recallEarlySchedulePiece5, recallEarlySchedulePiece6, recallEarlySchedulePiece7, recallEarlySchedulePiece8, recallEarlySchedulePiece9, recallEarlySchedulePiece10]

/-- 02.20: piece 0 of the certificate (path degree 2). -/
def recallEarlyCertPiece0 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [1/100, 227867267/536870912, (-226099713/1073741824)]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [1/100, 9191/536870912, 224335609/1073741824]
  r := 1/25
  ε := 253/200000
  K := 2
  ρ := 251/12500000
  δ := 0
  M := 8

/-- 02.20: piece 1 of the certificate (path degree 2). -/
def recallEarlyCertPiece1 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [8901535/536870912, 448669025/1073741824, (-111297181/536870912)]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [10792475/1073741824, 7028551/1073741824, 217379571/1073741824]
  r := 1/25
  ε := 249/200000
  K := 2
  ρ := 4049/100000000
  δ := 2009/100000000
  M := 8

/-- 02.20: piece 2 of the certificate (path degree 3). -/
def recallEarlyCertPiece2 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [24759179/1073741824, 441721887/1073741824, (-27604987/134217728), 18120015/268435456]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [10955367/1073741824, 1725515/134217728, 53474173/268435456, (-70782415/536870912)]
  r := 1/25
  ε := 2487/1000000
  K := 2
  ρ := 617/5000000
  δ := 81/2000000
  M := 8

/-- 02.20: piece 3 of the certificate (path degree 3). -/
def recallEarlyCertPiece3 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [1198423/33554432, 428130837/1073741824, (-213984947/1073741824), 69164123/1073741824]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [11591309/1073741824, 26760547/1073741824, 200451001/1073741824, (-16481569/134217728)]
  r := 1/25
  ε := 4969/1000000
  K := 2
  ρ := 1177/2500000
  δ := 247/2000000
  M := 8

/-- 02.20: piece 4 of the certificate (path degree 3). -/
def recallEarlyCertPiece4 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [64288721/1073741824, 402186611/1073741824, (-200799209/1073741824), 31493091/536870912]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [14014665/1073741824, 25145277/536870912, 43779703/268435456, (-14274151/134217728)]
  r := 1/25
  ε := 9901/1000000
  K := 2
  ρ := 2011/1000000
  δ := 4709/10000000
  M := 8

/-- 02.20: piece 5 of the certificate (path degree 3). -/
def recallEarlyCertPiece5 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [111547579/1073741824, 177464219/536870912, (-22150585/134217728), 55585111/1073741824]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [11407091/536870912, 88747313/1073741824, 16548903/134217728, (-46913507/536870912)]
  r := 1/25
  ε := 8737/1000000
  K := 2
  ρ := 153/40000
  δ := 503/250000
  M := 8

/-- 02.20: piece 6 of the certificate (path degree 3). -/
def recallEarlyCertPiece6 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [299323/2097152, 313223247/1073741824, (-156382581/1073741824), 6131711/134217728]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [35792953/1073741824, 58736067/536870912, 97287023/1073741824, (-38335169/536870912)]
  r := 1/25
  ε := 771/100000
  K := 2
  ρ := 751/125000
  δ := 1913/500000
  M := 8

/-- 02.20: piece 7 of the certificate (path degree 3). -/
def recallEarlyCertPiece7 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [47514653/268435456, (-47513963/268435456), 94888949/1073741824, (-29764523/1073741824)]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [12961833/268435456, 34550283/268435456, (-40904551/268435456), 79328159/1073741824]
  r := 1/25
  ε := 2139/250000
  K := 458/125
  ρ := 543/50000
  δ := 6009/1000000
  M := 8

/-- 02.20: piece 8 of the certificate (path degree 3). -/
def recallEarlyCertPiece8 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl i) => ![[20965767/134217728, (-167726097/1073741824), 5240941/67108864, (-3440173/134217728)], [20965767/134217728, 358407273/1073741824, (-179186559/1073741824), 29404679/536870912]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[66720877/1073741824, 101005117/1073741824, (-134336929/1073741824), 35593529/536870912]], ![[66720877/1073741824, 101005487/1073741824, 64327355/536870912, (-100128143/1073741824)]]] i l
  r := 1/25
  ε := 1527/500000
  K := 177/50
  ρ := 49/4000
  δ := 1087/100000
  M := 8

/-- 02.20: piece 9 of the certificate (path degree 3). -/
def recallEarlyCertPiece9 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl i) => ![[162565745/1073741824, (-162565707/1073741824), 81275107/1073741824, (-1667165/67108864)], [178753171/1073741824, 347380241/1073741824, (-5427299/33554432), 56999985/1073741824]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[69748271/1073741824, 46408669/536870912, (-127663969/1073741824), 4260205/67108864]], ![[34999941/536870912, 27188377/268435456, 59634561/536870912, (-47633137/536870912)]]] i l
  r := 1/25
  ε := 741/250000
  K := 1773/500
  ρ := 69/5000
  δ := 613/50000
  M := 8

/-- 02.20: piece 10 of the certificate (path degree 3). -/
def recallEarlyCertPiece10 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl i) => ![[157564123/1073741824, (-78781915/536870912), 78752299/1073741824, (-6363571/268435456)], [47360235/268435456, 336691927/1073741824, (-168282679/1073741824), 54392255/1073741824]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[72526221/1073741824, 10629609/134217728, (-121196345/1073741824), 63853995/1073741824]], ![[18377999/268435456, 3622831/33554432, 55107183/536870912, (-44181609/536870912)]]] i l
  r := 1/25
  ε := 2977/500000
  K := 357/100
  ρ := 221/12500
  δ := 1381/100000
  M := 8

/-- 02.20: the certificate. -/
def recallEarlyCertificate : Certificate 2 1 (Fin 1) (Fin 1) where
  η := 0
  pieces := [recallEarlyCertPiece0, recallEarlyCertPiece1, recallEarlyCertPiece2, recallEarlyCertPiece3, recallEarlyCertPiece4, recallEarlyCertPiece5, recallEarlyCertPiece6, recallEarlyCertPiece7, recallEarlyCertPiece8, recallEarlyCertPiece9, recallEarlyCertPiece10]

/-- 02.12: the data are admissible, decided by the kernel. -/
theorem recallEarlyRational_admissible : recallEarlyRational.Admissible := by decide +kernel

/-- 02.20: the data are well posed, decided by the kernel. -/
theorem recallEarlyRational_wellPosed : recallEarlyRational.WellPosed := by decide +kernel

/-- 02.20: the certificate checks, decided by the kernel. -/
theorem recallEarlyCertificate_check : recallEarlyRational.check recallEarlyCertificate = true := by
  decide +kernel

end MindFormal
