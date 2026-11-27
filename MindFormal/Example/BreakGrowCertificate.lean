import MindFormal.Run.RationalEnclosure
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-!
02.20: 11.12 paragraph 4's break member with entering link W_ij = 1/10: two contents, the answer's trace entering at 1/100, (the answer 0 and the cue 1), one value element, one horizon and one trace rate; the break world holds u_1 = 1, u_0 = 0 and no focus.
Written by `tools/mind_builder.py` from `BreakGrowCertificate.json`; regenerate it rather than edit it. The data
with a schedule of 8 pieces, a certificate (input tolerance 0, largest radius 883/250000),
and the three facts the kernel decides: the data are admissible, they are well posed, and the certificate
checks.
-/

namespace MindFormal
open RationalMind

/-- 02.20: piece 0 of the schedule. -/
def breakGrowSchedulePiece0 : SchedulePiece 2 where
  dur := 1/32
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 1 of the schedule. -/
def breakGrowSchedulePiece1 : SchedulePiece 2 where
  dur := 1/32
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 2 of the schedule. -/
def breakGrowSchedulePiece2 : SchedulePiece 2 where
  dur := 1/16
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 3 of the schedule. -/
def breakGrowSchedulePiece3 : SchedulePiece 2 where
  dur := 1/8
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 4 of the schedule. -/
def breakGrowSchedulePiece4 : SchedulePiece 2 where
  dur := 1/8
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 5 of the schedule. -/
def breakGrowSchedulePiece5 : SchedulePiece 2 where
  dur := 1/8
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 6 of the schedule. -/
def breakGrowSchedulePiece6 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.20: piece 7 of the schedule. -/
def breakGrowSchedulePiece7 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1]]
  focus := fun _ ↦ 0

/-- 02.12, 02.20: 11.12 paragraph 4's break member with entering link W_ij = 1/10: two contents, the answer's trace entering at 1/100, (the answer 0 and the cue 1), one value element, one horizon and one trace rate; the break world holds u_1 = 1, u_0 = 0 and no focus. -/
def breakGrowRational : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8) where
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
    | .inl (i, j) => ![![0, 1/10], ![0, 0]] i j
    | .inr (.inl i) => ![1/10, 1/5] i
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (i, l))) => ![![1/100], ![1/2]] i l
  schedule := [breakGrowSchedulePiece0, breakGrowSchedulePiece1, breakGrowSchedulePiece2, breakGrowSchedulePiece3, breakGrowSchedulePiece4, breakGrowSchedulePiece5, breakGrowSchedulePiece6, breakGrowSchedulePiece7]

/-- 02.20: piece 0 of the certificate (path degree 3). -/
def breakGrowCertPiece0 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[0, 214749/536870912, 1910387/1073741824, (-736191/1073741824)], [1/10, 16106123/1073741824, (-461615/67108864), 2573647/1073741824]], ![[0, 3221235/536870912, 14253843/536870912, (-11428955/1073741824)], [0, 161061241/536870912, (-120601543/1073741824), 40501415/1073741824]]] i j
    | .inr (.inl i) => ![[1/10, (-536871/536870912), 5369/1073741824, (-9/536870912)], [1/5, 261791/134217728, 33297/536870912, (-4433/268435456)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[1/100, 96636741/1073741824, (-48850585/1073741824), 8017307/536870912]], ![[1/2, (-322122471/1073741824), 81046481/536870912, (-53177625/1073741824)]]] i l
  r := 1/100
  ε := 303/1000000
  K := 2
  ρ := 9771/1000000000
  δ := 0
  M := 48

/-- 02.20: piece 1 of the certificate (path degree 3). -/
def breakGrowCertPiece1 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[15265/1073741824, 546743/1073741824, 57543/33554432, (-710679/1073741824)], [107870365/1073741824, 1956505/134217728, (-7144583/1073741824), 621327/268435456]], ![[114409/536870912, 8190753/1073741824, 6859081/268435456, (-2757643/268435456)], [9949789/1073741824, 39337927/134217728, (-58402445/536870912), 39116939/1073741824]]] i j
    | .inr (.inl i) => ![[107340633/1073741824, (-536703/536870912), 5367/1073741824, (-9/536870912)], [214813877/1073741824, 1049219/536870912, 16233/268435456, (-17147/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[3427525/268435456, 93630511/1073741824, (-47347445/1073741824), 485665/33554432]], ![[65870157/134217728, (-312147305/1073741824), 157107909/1073741824, (-25771029/536870912)]]] i l
  r := 1/100
  ε := 367/1250000
  K := 2
  ρ := 497/25000000
  δ := 2443/250000000
  M := 48

/-- 02.20: piece 2 of the certificate (path degree 3). -/
def breakGrowCertPiece2 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[34127/1073741824, 164939/268435456, 887047/536870912, (-84275/134217728)], [54176295/536870912, 15212751/1073741824, (-6909313/1073741824), 2358971/1073741824]], ![[127809/268435456, 9873361/1073741824, 26391967/1073741824, (-5230525/536870912)], [19671397/1073741824, 153758587/536870912, (-113102073/1073741824), 18568611/536870912]]] i j
    | .inr (.inl i) => ![[107307095/1073741824, (-1073071/1073741824), 5365/1073741824, (-9/536870912)], [53719879/268435456, 2102447/1073741824, 31655/536870912, (-16313/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[8295145/536870912, 45358317/536870912, (-45877597/1073741824), 14830271/1073741824]], ![[517358505/1073741824, (-302478423/1073741824), 38058307/268435456, (-49184791/1073741824)]]] i l
  r := 1/100
  ε := 5869/10000000
  K := 2
  ρ := 3081/50000000
  δ := 1989/100000000
  M := 48

/-- 02.20: piece 3 of the certificate (path degree 3). -/
def breakGrowCertPiece3 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[82127/1073741824, 873689/1073741824, 51417/33554432, (-303569/536870912)], [109276973/1073741824, 14376483/1073741824, (-1614727/268435456), 2126643/1073741824]], ![[307215/268435456, 3262721/268435456, 24394057/1073741824, (-4707205/536870912)], [19229241/536870912, 293810731/1073741824, (-106011995/1073741824), 16748699/536870912]]] i j
    | .inr (.inl i) => ![[107240049/1073741824, (-67025/67108864), 2681/536870912, (-9/536870912)], [107505581/536870912, 2110171/1073741824, 30099/536870912, (-14785/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[22084491/1073741824, 42577153/536870912, (-10762573/268435456), 6752793/536870912]], ![[499036257/1073741824, (-17751309/67108864), 142856479/1073741824, (-22396423/536870912)]]] i l
  r := 1/100
  ε := 293/250000
  K := 2
  ρ := 307/1250000
  δ := 6163/100000000
  M := 48

/-- 02.20: piece 4 of the certificate (path degree 3). -/
def breakGrowCertPiece4 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[215861/1073741824, 1256681/1073741824, 1417983/1073741824, (-264153/536870912)], [55488633/536870912, 12861041/1073741824, (-2831253/536870912), 1853409/1073741824]], ![[3222991/1073741824, 18709901/1073741824, 10434295/536870912, (-4092319/536870912)], [73593811/1073741824, 8402239/33554432, (-11683445/134217728), 14608947/536870912]]] i j
    | .inr (.inl i) => ![[53553041/536870912, (-1071061/1073741824), 5355/1073741824, (-9/536870912)], [215275845/1073741824, 1062265/536870912, 54661/1073741824, (-3249/268435456)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[501289/16777216, 75022481/1073741824, (-2374445/67108864), 2979659/268435456]], ![[465678285/1073741824, (-250398777/1073741824), 63038567/536870912, (-39531175/1073741824)]]] i l
  r := 1/100
  ε := 1057/1000000
  K := 2
  ρ := 291/625000
  δ := 2457/10000000
  M := 48

/-- 02.20: piece 5 of the certificate (path degree 3). -/
def breakGrowCertPiece5 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[197035/536870912, 99157/67108864, 1220137/1073741824, (-230071/536870912)], [14062505/134217728, 11531947/1073741824, (-621051/134217728), 808513/536870912]], ![[2935907/536870912, 2943119/134217728, 17803559/1073741824, (-7121783/1073741824)], [52899701/536870912, 246868921/1073741824, (-82525429/1073741824), 25516399/1073741824]]] i j
    | .inr (.inl i) => ![[106972283/1073741824, (-1069723/1073741824), 5349/1073741824, (-9/536870912)], [6735695/33554432, 534397/268435456, 49793/1073741824, (-11457/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[20444987/536870912, 33040667/536870912, (-33526417/1073741824), 10518157/1073741824]], ![[27266949/67108864, (-220725711/1073741824), 111268805/1073741824, (-8721893/268435456)]]] i l
  r := 1/100
  ε := 239/250000
  K := 2
  ρ := 3669/5000000
  δ := 4657/10000000
  M := 48

/-- 02.20: piece 6 of the certificate (path degree 4). -/
def breakGrowCertPiece6 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[305275/536870912, 1870029/1073741824, 1049635/1073741824, (-426229/1073741824), 102449/1073741824], [28466765/268435456, 1295683/134217728, (-2184571/536870912), 1499409/1073741824, (-355645/1073741824)]], ![[2269801/268435456, 27662811/1073741824, 15164863/1073741824, (-206033/33554432), 1596325/1073741824], [67709197/536870912, 113715423/536870912, (-36534123/536870912), 23674849/1073741824, (-5568009/1073741824)]]] i j
    | .inr (.inl i) => ![[106838651/1073741824, (-1068387/1073741824), 2671/536870912, (-9/536870912)], [215810195/1073741824, 2149501/1073741824, 45543/1073741824, (-10691/1073741824), 2301/1073741824]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[24323417/536870912, 58191709/1073741824, (-29625299/1073741824), 9818517/1073741824, (-2181139/1073741824)]], ![[205175453/536870912, (-194540351/1073741824), 98329185/1073741824, (-508871/16777216), 7232647/1073741824]]] i l
  r := 1/100
  ε := 1913/1000000
  K := 2
  ρ := 1831/1000000
  δ := 7339/10000000
  M := 48

/-- 02.20: piece 7 of the certificate (path degree 4). -/
def breakGrowCertPiece7 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[142175/134217728, 2321331/1073741824, 383975/536870912, (-324355/1073741824), 38727/536870912], [58103697/536870912, 8439809/1073741824, (-3376459/1073741824), 1145745/1073741824, (-33643/134217728)]], ![[8422965/536870912, 8527199/268435456, 2702991/268435456, (-1251431/268435456), 1206331/1073741824], [94028755/536870912, 97493911/536870912, (-28688381/536870912), 4534483/268435456, (-2107265/536870912)]]] i j
    | .inr (.inl i) => ![[6660743/67108864, (-1065719/1073741824), 5329/1073741824, (-9/536870912)], [108175129/536870912, 2170411/1073741824, 19189/536870912, (-2101/268435456), 217/134217728]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[30744037/536870912, 22541865/536870912, (-11535513/536870912), 7646665/1073741824, (-1698673/1073741824)]], ![[183690387/536870912, (-151030235/1073741824), 76588063/1073741824, (-12682937/536870912), 352077/67108864]]] i l
  r := 1/100
  ε := 1577/1000000
  K := 2
  ρ := 883/250000
  δ := 229/125000
  M := 48

/-- 02.20: the certificate. -/
def breakGrowCertificate : Certificate 2 1 (Fin 1) (Fin 1) where
  η := 0
  pieces := [breakGrowCertPiece0, breakGrowCertPiece1, breakGrowCertPiece2, breakGrowCertPiece3, breakGrowCertPiece4, breakGrowCertPiece5, breakGrowCertPiece6, breakGrowCertPiece7]

/-- 02.12: the data are admissible, decided by the kernel. -/
theorem breakGrowRational_admissible : breakGrowRational.Admissible := by decide +kernel

/-- 02.20: the data are well posed, decided by the kernel. -/
theorem breakGrowRational_wellPosed : breakGrowRational.WellPosed := by decide +kernel

/-- 02.20: the certificate checks, decided by the kernel. -/
theorem breakGrowCertificate_check : breakGrowRational.check breakGrowCertificate = true := by
  decide +kernel

end MindFormal
