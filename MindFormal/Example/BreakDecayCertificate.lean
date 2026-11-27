import MindFormal.Run.RationalEnclosure
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-!
02.20: 11.12 paragraph 4's break member with entering link W_ij = 1/2: two contents, the answer's trace entering at 1/100, (the answer 0 and the cue 1), one value element, one horizon and one trace rate; the break world holds u_1 = 1, u_0 = 0 and no focus.
Written by `tools/mind_builder.py` from `BreakDecayCertificate.json`; regenerate it rather than edit it. The data
with a schedule of 8 pieces, a certificate (input tolerance 0, largest radius 883/250000),
and the three facts the kernel decides: the data are admissible, they are well posed, and the certificate
checks.
-/

namespace MindFormal
open RationalMind

/-- 02.20: piece 0 of the schedule. -/
def breakDecaySchedulePiece0 : SchedulePiece 2 where
  dur := 1/32
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 1 of the schedule. -/
def breakDecaySchedulePiece1 : SchedulePiece 2 where
  dur := 1/32
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 2 of the schedule. -/
def breakDecaySchedulePiece2 : SchedulePiece 2 where
  dur := 1/16
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 3 of the schedule. -/
def breakDecaySchedulePiece3 : SchedulePiece 2 where
  dur := 1/8
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 4 of the schedule. -/
def breakDecaySchedulePiece4 : SchedulePiece 2 where
  dur := 1/8
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 5 of the schedule. -/
def breakDecaySchedulePiece5 : SchedulePiece 2 where
  dur := 1/8
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 6 of the schedule. -/
def breakDecaySchedulePiece6 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 7 of the schedule. -/
def breakDecaySchedulePiece7 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.12, 02.20: 11.12 paragraph 4's break member with entering link W_ij = 1/2: two contents, the answer's trace entering at 1/100, (the answer 0 and the cue 1), one value element, one horizon and one trace rate; the break world holds u_1 = 1, u_0 = 0 and no focus. -/
def breakDecayRational : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8) where
  horizons := [0]
  rates := [0]
  ν := 1/100
  σ := 1
  g := 1/10
  β := 1/2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1/100
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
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
  awarenessBar := 1/4
  attentionBar := 1
  actionBar := 1
  pause := fun _ ↦ 1
  loading := fun v ↦ match v with
    | .inl (i, j) => ![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]]] i j
    | .inr (.inl i) => ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]] i
    | .inr (.inr (.inl (i, b, t))) => ![![![![0, 0, 0, 0, 0, 0, 1, 0]]], ![![![0, 0, 0, 0, 0, 0, 0, 1]]]] i b t
    | .inr (.inr (.inr _)) => (fun _ ↦ 0)
  start := fun v ↦ match v with
    | .inl (i, j) => ![![0, 1/2], ![0, 0]] i j
    | .inr (.inl i) => ![1/10, 1/5] i
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (i, l))) => ![![1/100], ![1/2]] i l
  schedule := [breakDecaySchedulePiece0, breakDecaySchedulePiece1, breakDecaySchedulePiece2, breakDecaySchedulePiece3, breakDecaySchedulePiece4, breakDecaySchedulePiece5, breakDecaySchedulePiece6, breakDecaySchedulePiece7]

/-- 02.20: piece 0 of the certificate (path degree 3). -/
def breakDecayCertPiece0 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[0, 0, 4199/536870912, 48341/1073741824], [1/2, (-26843545/1073741824), 1223849/1073741824, (-6477/33554432)]], ![[0, 3221235/536870912, 3563397/134217728, (-11431481/1073741824)], [0, 161061241/536870912, (-120626849/1073741824), 40508253/1073741824]]] i j
    | .inr (.inl i) => ![[1/10, (-536871/536870912), 5369/1073741824, (-9/536870912)], [1/5, 1891831/1073741824, 76701/1073741824, (-18887/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[1/100, 96636741/1073741824, (-48850585/1073741824), 8017307/536870912]], ![[1/2, (-322122471/1073741824), 161991725/1073741824, (-13285275/268435456)]]] i l
  r := 1/100
  ε := 3029/10000000
  K := 2
  ρ := 1221/125000000
  δ := 0
  M := 48

/-- 02.20: piece 1 of the certificate (path degree 3). -/
def breakDecayCertPiece1 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[5/536870912, 333/536870912, 12929/1073741824, 45693/1073741824], [67004155/134217728, (-26767661/1073741824), 1204421/1073741824, (-198009/1073741824)]], ![[228817/1073741824, 4095357/536870912, 13717789/536870912, (-5516391/536870912)], [2487441/268435456, 157350927/536870912, (-29207389/268435456), 39123145/1073741824]]] i j
    | .inr (.inl i) => ![[107340633/1073741824, (-536703/536870912), 5367/1073741824, (-9/536870912)], [214807559/1073741824, 1896569/1073741824, 74931/1073741824, (-9135/536870912)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[3427525/268435456, 93630511/1073741824, (-47347445/1073741824), 485665/33554432]], ![[263480579/536870912, (-312153525/1073741824), 157010095/1073741824, (-12876673/268435456)]]] i l
  r := 1/100
  ε := 587/2000000
  K := 2
  ρ := 1987/100000000
  δ := 9769/1000000000
  M := 48

/-- 02.20: piece 2 of the certificate (path degree 3). -/
def breakDecayCertPiece2 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[45/1073741824, 1607/1073741824, 17279/1073741824, 10489/268435456], [535197921/1073741824, (-26692961/1073741824), 1185625/1073741824, (-184937/1073741824)]], ![[511233/1073741824, 9873269/1073741824, 13195503/536870912, (-10462827/1073741824)], [4917825/268435456, 307514089/1073741824, (-56563071/536870912), 18571289/536870912]]] i j
    | .inr (.inl i) => ![[107307095/1073741824, (-1073071/1073741824), 5365/1073741824, (-9/536870912)], [214866899/1073741824, 1901199/1073741824, 36601/536870912, (-8695/536870912)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[8295145/536870912, 45358317/536870912, (-45877597/1073741824), 14830271/1073741824]], ![[517358119/1073741824, (-151245327/536870912), 19017345/134217728, (-49151093/1073741824)]]] i l
  r := 1/100
  ε := 1467/2500000
  K := 2
  ρ := 77/1250000
  δ := 497/25000000
  M := 48

/-- 02.20: piece 3 of the certificate (path degree 3). -/
def breakDecayCertPiece3 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[223/1073741824, 1063/268435456, 793/33554432, 17623/536870912], [533534197/1073741824, (-6636725/268435456), 17971/16777216, (-80715/536870912)]], ![[76803/67108864, 3262663/268435456, 12196369/536870912, (-9415447/1073741824)], [38458099/1073741824, 146902349/536870912, (-13254377/134217728), 16750681/536870912]]] i j
    | .inr (.inl i) => ![[107240049/1073741824, (-67025/67108864), 2681/536870912, (-9/536870912)], [107493003/536870912, 1910147/1073741824, 69885/1073741824, (-493/33554432)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[22084491/1073741824, 42577153/536870912, (-10762573/268435456), 6752793/536870912]], ![[499034745/1073741824, (-284044591/1073741824), 142768439/1073741824, (-22381125/536870912)]]] i l
  r := 1/100
  ε := 293/250000
  K := 2
  ρ := 307/1250000
  δ := 6161/100000000
  M := 48

/-- 02.20: piece 4 of the certificate (path degree 3). -/
def breakDecayCertPiece4 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[1219/1073741824, 3059/268435456, 38553/1073741824, 13825/536870912], [265116745/536870912, (-6566723/268435456), 1089745/1073741824, (-134747/1073741824)]], ![[1611463/536870912, 4677323/268435456, 2608361/134217728, (-2046225/268435456)], [36796161/536870912, 67215011/268435456, (-23372277/268435456), 7305125/268435456]]] i j
    | .inr (.inl i) => ![[53553041/536870912, (-1071061/1073741824), 5355/1073741824, (-9/536870912)], [215225835/1073741824, 963441/536870912, 63977/1073741824, (-13885/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[501289/16777216, 75022481/1073741824, (-2374445/67108864), 2979659/268435456]], ![[232836251/536870912, (-125221503/536870912), 126000555/1073741824, (-9876071/268435456)]]] i l
  r := 1/100
  ε := 1057/1000000
  K := 2
  ρ := 291/625000
  δ := 2457/10000000
  M := 48

/-- 02.20: piece 5 of the certificate (path degree 3). -/
def breakDecayCertPiece5 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[3405/1073741824, 11581/536870912, 48889/1073741824, 21385/1073741824], [526966893/1073741824, (-6500185/268435456), 519665/536870912, (-7041/67108864)]], ![[5871647/1073741824, 23543905/1073741824, 4450441/268435456, (-7121465/1073741824)], [105796131/1073741824, 123426025/536870912, (-41273005/536870912), 25518091/1073741824]]] i j
    | .inr (.inl i) => ![[106972283/1073741824, (-1069723/1073741824), 5349/1073741824, (-9/536870912)], [53866917/268435456, 485557/268435456, 7347/134217728, (-12255/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[20444987/536870912, 33040667/536870912, (-33526417/1073741824), 10518157/1073741824]], ![[54532341/134217728, (-220787829/1073741824), 55601149/536870912, (-8715985/268435456)]]] i l
  r := 1/100
  ε := 9557/10000000
  K := 2
  ρ := 7337/10000000
  δ := 4657/10000000
  M := 48

/-- 02.20: piece 6 of the certificate (path degree 4). -/
def breakDecayCertPiece6 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[3553/536870912, 18191/536870912, 56733/1073741824, 18289/1073741824, (-2119/268435456)], [130933205/268435456, (-25746171/1073741824), 997707/1073741824, (-12717/134217728), 15087/536870912]], ![[4539439/536870912, 6915333/268435456, 15163201/1073741824, (-6592459/1073741824), 1596949/1073741824], [16926587/134217728, 227408909/1073741824, (-73088211/1073741824), 23676115/1073741824, (-1392179/268435456)]]] i j
    | .inr (.inl i) => ![[106838651/1073741824, (-1068387/1073741824), 2671/536870912, (-9/536870912)], [215711341/1073741824, 1956349/1073741824, 54229/1073741824, (-11445/1073741824), 2441/1073741824]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[24323417/536870912, 58191709/1073741824, (-29625299/1073741824), 9818517/1073741824, (-2181139/1073741824)]], ![[102582423/268435456, (-97308995/536870912), 6141965/67108864, (-32545739/1073741824), 7227607/1073741824]]] i l
  r := 1/100
  ε := 1913/1000000
  K := 2
  ρ := 1831/1000000
  δ := 3669/5000000
  M := 48

/-- 02.20: piece 7 of the certificate (path degree 4). -/
def breakDecayCertPiece7 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[625/33554432, 67647/1073741824, 67319/1073741824, 2473/268435456, (-5669/1073741824)], [258678581/536870912, (-6316127/268435456), 116569/134217728, (-71835/1073741824), 20471/1073741824]], ![[8422571/536870912, 34106637/1073741824, 10810979/1073741824, (-1251129/268435456), 1206631/1073741824], [188045097/1073741824, 3046189/16777216, (-896813/16777216), 9069261/536870912, (-4214655/1073741824)]]] i j
    | .inr (.inl i) => ![[6660743/67108864, (-1065719/1073741824), 5329/1073741824, (-9/536870912)], [1689091/8388608, 990735/536870912, 23275/536870912, (-9019/1073741824), 461/268435456]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[30744037/536870912, 22541865/536870912, (-11535513/536870912), 7646665/1073741824, (-1698673/1073741824)]], ![[367336865/1073741824, (-18891617/134217728), 9568119/134217728, (-25348887/1073741824), 2814667/536870912]]] i l
  r := 1/100
  ε := 1577/1000000
  K := 2
  ρ := 883/250000
  δ := 229/125000
  M := 48

/-- 02.20: the certificate. -/
def breakDecayCertificate : Certificate 2 1 (Fin 1) (Fin 1) where
  η := 0
  pieces := [breakDecayCertPiece0, breakDecayCertPiece1, breakDecayCertPiece2, breakDecayCertPiece3, breakDecayCertPiece4, breakDecayCertPiece5, breakDecayCertPiece6, breakDecayCertPiece7]

/-- 02.12: the data are admissible, decided by the kernel. -/
theorem breakDecayRational_admissible : breakDecayRational.Admissible := by decide +kernel

/-- 02.20: the data are well posed, decided by the kernel. -/
theorem breakDecayRational_wellPosed : breakDecayRational.WellPosed := by decide +kernel

/-- 02.20: the certificate checks, decided by the kernel. -/
theorem breakDecayCertificate_check : breakDecayRational.check breakDecayCertificate = true := by
  decide +kernel

end MindFormal
