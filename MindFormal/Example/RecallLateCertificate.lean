import MindFormal.Run.RationalEnclosure
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-!
02.20: RC2 paragraph 1's control, late probe: two contents (the target 0 and the cue 1), c = 0 so no relation is written, R = 0, a joint presentation of input four for 1/2, a blank of 1/2, then a cue-only probe of 1/8.
Written by `tools/mind_builder.py` from `RecallLateCertificate.json`; regenerate it rather than edit it. The data
with a schedule of 13 pieces, a certificate (input tolerance 0, largest radius 1991/100000),
and the three facts the kernel decides: the data are admissible, they are well posed, and the certificate
checks.
-/

namespace MindFormal
open RationalMind

/-- 02.20: piece 0 of the schedule. -/
def recallLateSchedulePiece0 : SchedulePiece 2 where
  dur := 1/64
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 1 of the schedule. -/
def recallLateSchedulePiece1 : SchedulePiece 2 where
  dur := 1/64
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 2 of the schedule. -/
def recallLateSchedulePiece2 : SchedulePiece 2 where
  dur := 1/32
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 3 of the schedule. -/
def recallLateSchedulePiece3 : SchedulePiece 2 where
  dur := 1/16
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 4 of the schedule. -/
def recallLateSchedulePiece4 : SchedulePiece 2 where
  dur := 1/8
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 5 of the schedule. -/
def recallLateSchedulePiece5 : SchedulePiece 2 where
  dur := 1/8
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 6 of the schedule. -/
def recallLateSchedulePiece6 : SchedulePiece 2 where
  dur := 1/8
  input := fun _ ↦ [4]
  focus := fun _ ↦ 0

/-- 02.20: piece 7 of the schedule. -/
def recallLateSchedulePiece7 : SchedulePiece 2 where
  dur := 1/8
  input := fun _ ↦ [0]
  focus := fun _ ↦ 0

/-- 02.20: piece 8 of the schedule. -/
def recallLateSchedulePiece8 : SchedulePiece 2 where
  dur := 1/8
  input := fun _ ↦ [0]
  focus := fun _ ↦ 0

/-- 02.20: piece 9 of the schedule. -/
def recallLateSchedulePiece9 : SchedulePiece 2 where
  dur := 1/4
  input := fun _ ↦ [0]
  focus := fun _ ↦ 0

/-- 02.20: piece 10 of the schedule. -/
def recallLateSchedulePiece10 : SchedulePiece 2 where
  dur := 1/32
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 11 of the schedule. -/
def recallLateSchedulePiece11 : SchedulePiece 2 where
  dur := 1/32
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 12 of the schedule. -/
def recallLateSchedulePiece12 : SchedulePiece 2 where
  dur := 1/16
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.12, 02.20: RC2 paragraph 1's control, late probe: two contents (the target 0 and the cue 1), c = 0 so no relation is written, R = 0, a joint presentation of input four for 1/2, a blank of 1/2, then a cue-only probe of 1/8. -/
def recallLateRational : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8) where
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
  schedule := [recallLateSchedulePiece0, recallLateSchedulePiece1, recallLateSchedulePiece2, recallLateSchedulePiece3, recallLateSchedulePiece4, recallLateSchedulePiece5, recallLateSchedulePiece6, recallLateSchedulePiece7, recallLateSchedulePiece8, recallLateSchedulePiece9, recallLateSchedulePiece10, recallLateSchedulePiece11, recallLateSchedulePiece12]

/-- 02.20: piece 0 of the certificate (path degree 2). -/
def recallLateCertPiece0 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [1/100, 227867267/536870912, (-226099713/1073741824)]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [1/100, 9191/536870912, 224335609/1073741824]
  r := 1/25
  ε := 3289/10000000
  K := 2
  ρ := 5221/1000000000
  δ := 0
  M := 32

/-- 02.20: piece 1 of the certificate (path degree 2). -/
def recallLateCertPiece1 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [8901535/536870912, 448669025/1073741824, (-111297181/536870912)]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [10792475/1073741824, 7028551/1073741824, 217379571/1073741824]
  r := 1/25
  ε := 3237/10000000
  K := 2
  ρ := 1053/100000000
  δ := 2611/500000000
  M := 32

/-- 02.20: piece 2 of the certificate (path degree 3). -/
def recallLateCertPiece2 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [24759179/1073741824, 441721887/1073741824, (-27604987/134217728), 18120015/268435456]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [10955367/1073741824, 1725515/134217728, 53474173/268435456, (-70782415/536870912)]
  r := 1/25
  ε := 3109/5000000
  K := 2
  ρ := 391/12500000
  δ := 527/50000000
  M := 32

/-- 02.20: piece 3 of the certificate (path degree 3). -/
def recallLateCertPiece3 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [1198423/33554432, 428130837/1073741824, (-213984947/1073741824), 69164123/1073741824]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [11591309/1073741824, 26760547/1073741824, 200451001/1073741824, (-16481569/134217728)]
  r := 1/25
  ε := 311/250000
  K := 2
  ρ := 1183/10000000
  δ := 3129/100000000
  M := 32

/-- 02.20: piece 4 of the certificate (path degree 3). -/
def recallLateCertPiece4 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [64288721/1073741824, 402186611/1073741824, (-200799209/1073741824), 31493091/536870912]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [14014665/1073741824, 25145277/536870912, 43779703/268435456, (-14274151/134217728)]
  r := 1/25
  ε := 1243/500000
  K := 2
  ρ := 5051/10000000
  δ := 37/312500
  M := 32

/-- 02.20: piece 5 of the certificate (path degree 3). -/
def recallLateCertPiece5 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [111547579/1073741824, 177464219/536870912, (-22150585/134217728), 55585111/1073741824]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [11407091/536870912, 88747313/1073741824, 16548903/134217728, (-46913507/536870912)]
  r := 1/25
  ε := 2193/1000000
  K := 2
  ρ := 4801/5000000
  δ := 1263/2500000
  M := 32

/-- 02.20: piece 6 of the certificate (path degree 3). -/
def recallLateCertPiece6 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [299323/2097152, 313223247/1073741824, (-156382581/1073741824), 6131711/134217728]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [35792953/1073741824, 58736067/536870912, 97287023/1073741824, (-38335169/536870912)]
  r := 1/25
  ε := 387/200000
  K := 2
  ρ := 377/250000
  δ := 9603/10000000
  M := 32

/-- 02.20: piece 7 of the certificate (path degree 3). -/
def recallLateCertPiece7 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [47514653/268435456, (-47513963/268435456), 94888949/1073741824, (-29764523/1073741824)]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [12961833/268435456, 34550283/268435456, (-40904551/268435456), 79328159/1073741824]
  r := 1/25
  ε := 1073/500000
  K := 458/125
  ρ := 1363/500000
  δ := 1509/1000000
  M := 32

/-- 02.20: piece 8 of the certificate (path degree 3). -/
def recallLateCertPiece8 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [20965767/134217728, (-167723701/1073741824), 20934801/268435456, (-26267099/1073741824)]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [66720877/1073741824, 197259/2097152, (-66962579/536870912), 16680867/268435456]
  r := 1/25
  ε := 1831/1000000
  K := 721/200
  ρ := 4569/1000000
  δ := 2727/1000000
  M := 32

/-- 02.20: piece 9 of the certificate (path degree 4). -/
def recallLateCertPiece9 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl _) => [37004449/268435456, (-37004381/268435456), 9249613/134217728, (-6129971/268435456), 1361743/268435456]
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr _)) => [9672899/134217728, 8829177/134217728, (-54636843/536870912), 60454567/1073741824, (-4566967/268435456)]
  r := 1/25
  ε := 1837/500000
  K := 1807/500
  ρ := 639/50000
  δ := 457/100000
  M := 32

/-- 02.20: piece 10 of the certificate (path degree 3). -/
def recallLateCertPiece10 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl i) => ![[115276375/1073741824, (-28819087/268435456), 57632681/1073741824, (-1182197/67108864)], [115276375/1073741824, 205428511/536870912, (-102704467/536870912), 33707795/536870912]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[347989/4194304, 102309/4194304, (-17679019/268435456), 5229115/134217728]], ![[347989/4194304, 13095737/536870912, 48068891/268435456, (-129482281/1073741824)]]] i l
  r := 1/25
  ε := 4269/5000000
  K := 3429/1000
  ρ := 1427/100000
  δ := 1279/100000
  M := 32

/-- 02.20: piece 11 of the certificate (path degree 3). -/
def recallLateCertPiece11 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl i) => ![[55864847/536870912, (-27932417/268435456), 27929755/536870912, (-9166597/536870912)], [1998705/16777216, 49777035/134217728, (-199089165/1073741824), 65341431/1073741824]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[44917937/536870912, 2736717/134217728, (-66794761/1073741824), 2498309/67108864]], ![[90087485/1073741824, 18914953/536870912, 90069165/536870912, (-123456611/1073741824)]]] i l
  r := 1/25
  ε := 2073/2500000
  K := 1719/500
  ρ := 1593/100000
  δ := 357/25000
  M := 32

/-- 02.20: piece 12 of the certificate (path degree 3). -/
def recallLateCertPiece12 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl _ => [0]
    | .inr (.inl i) => ![[108292133/1073741824, (-108291931/1073741824), 54125611/1073741824, (-17494457/1073741824)], [70084475/536870912, 192981913/536870912, (-192909367/1073741824), 62352083/1073741824]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[22614011/268435456, 278679/16777216, (-15749961/268435456), 37325745/1073741824]], ![[91441819/1073741824, 6091147/134217728, 168410867/1073741824, (-28722867/268435456)]]] i l
  r := 1/25
  ε := 417/250000
  K := 433/125
  ρ := 1991/100000
  δ := 797/50000
  M := 32

/-- 02.20: the certificate. -/
def recallLateCertificate : Certificate 2 1 (Fin 1) (Fin 1) where
  η := 0
  pieces := [recallLateCertPiece0, recallLateCertPiece1, recallLateCertPiece2, recallLateCertPiece3, recallLateCertPiece4, recallLateCertPiece5, recallLateCertPiece6, recallLateCertPiece7, recallLateCertPiece8, recallLateCertPiece9, recallLateCertPiece10, recallLateCertPiece11, recallLateCertPiece12]

/-- 02.12: the data are admissible, decided by the kernel. -/
theorem recallLateRational_admissible : recallLateRational.Admissible := by decide +kernel

/-- 02.20: the data are well posed, decided by the kernel. -/
theorem recallLateRational_wellPosed : recallLateRational.WellPosed := by decide +kernel

/-- 02.20: the certificate checks, decided by the kernel. -/
theorem recallLateCertificate_check : recallLateRational.check recallLateCertificate = true := by
  decide +kernel

end MindFormal
