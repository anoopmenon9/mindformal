import MindFormal.Example.Coholding.SourceTaylor
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: finite rational remainders for the complete 05.25 quadratic
reference. Variables are epsilon, scaled time, and all three native
focus coordinates. These are untrusted coefficient proposals until
the separate polynomial identities and enclosure soundness are proved. -/
namespace MindFormal.CoholdingSource
open RExpr

def singleLink00RemainderE : RExpr (Fin 5) :=
  .add (.add (.add (.const (1/20)) (.mul (.var 2) (.const (-1/20)))) (.mul (.var 1) (.add (.const (-467/12000)) (.mul (.var 1) (.const (-6921/16000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.const (589/24000)) (.mul (.var 1) (.const (-8917/4000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.add (.const (-1/480)) (.mul (.var 2) (.const (1/40)))) (.mul (.var 1) (.add (.const (200461/9600000)) (.mul (.var 1) (.const (7695679/6400000000)))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (1/48000)) (.mul (.var 1) (.const (-103/8000000)))))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (-1/960)) (.mul (.var 1) (.add (.const (-151/19200000)) (.mul (.var 1) (.const (42411/12800000000)))))))))))))))))

def singleLink01RemainderE : RExpr (Fin 5) :=
  .const 0

def singleLink10RemainderE : RExpr (Fin 5) :=
  .add (.mul (.var 3) (.const (-1/20))) (.mul (.var 0) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 3) (.const (1/40)))))))

def singleLink20RemainderE : RExpr (Fin 5) :=
  .add (.add (.mul (.var 4) (.const (-1/20))) (.mul (.var 1) (.const (-201/40000)))) (.mul (.var 0) (.add (.mul (.var 1) (.add (.const (1/24)) (.mul (.var 1) (.const (3/80000))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.add (.const (-1/4800)) (.mul (.var 4) (.const (1/40)))) (.mul (.var 1) (.const (39999/16000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (-1/48)) (.mul (.var 1) (.const (-203/160000))))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (1/9600)) (.mul (.var 1) (.const (201/32000000)))))))))))))))

def singleActivity0RemainderE : RExpr (Fin 5) :=
  .add (.add (.add (.const (21/10)) (.mul (.var 2) (.const (-1)))) (.mul (.var 1) (.add (.const (49763/60000)) (.mul (.var 1) (.const (25507/500000)))))) (.mul (.var 0) (.add (.add (.add (.add (.add (.const (-1)) (.mul (.var 4) (.const 1))) (.mul (.var 3) (.const 1))) (.mul (.var 2) (.const 1))) (.mul (.var 1) (.add (.add (.add (.add (.const (1231/1500)) (.mul (.var 4) (.const (1/2000)))) (.mul (.var 3) (.const (1/2000)))) (.mul (.var 2) (.const (1/2000)))) (.mul (.var 1) (.add (.const (111427/2000000)) (.mul (.var 1) (.const (-784411/1600000000)))))))) (.mul (.var 0) (.add (.mul (.var 1) (.add (.add (.add (.mul (.var 4) (.const (5/6))) (.mul (.var 3) (.const (5/6)))) (.mul (.var 2) (.const (5/6)))) (.mul (.var 1) (.add (.add (.add (.add (.const (-727/6000)) (.mul (.var 4) (.const (201/4000)))) (.mul (.var 3) (.const (201/4000)))) (.mul (.var 2) (.const (201/4000)))) (.mul (.var 1) (.add (.const (-125039/24000000)) (.mul (.var 1) (.const (302123/3200000000))))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.const (527/720)) (.mul (.var 1) (.add (.const (601591/7200000)) (.mul (.var 1) (.add (.const (13463887/4800000000)) (.mul (.var 1) (.const (16519989/640000000000)))))))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (1/32)) (.mul (.var 1) (.add (.const (5579/2880000)) (.mul (.var 1) (.add (.const (-343241/3200000000)) (.mul (.var 1) (.const (-8524611/1280000000000))))))))))))))))))

def singleTrace0RemainderE : RExpr (Fin 5) :=
  .mul (.var 1) (.add (.const (-5/6)) (.mul (.var 1) (.const (-401/4000))))

def singleValue0RemainderE : RExpr (Fin 5) :=
  .add (.add (.const (1/10)) (.mul (.var 1) (.const (1/1000)))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.const (51/1000)))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.const (-7/120)) (.mul (.var 1) (.const (-801/400000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.const (-1/2000)))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (1/240)) (.mul (.var 1) (.const (601/800000)))))))))))))))

def jointLink00RemainderE : RExpr (Fin 5) :=
  .add (.add (.add (.const (1/20)) (.mul (.var 2) (.const (-1/20)))) (.mul (.var 1) (.add (.const (-45961/1212000)) (.mul (.var 1) (.const (-860869/1616000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.const (5936369/244824000)) (.mul (.var 1) (.const (-36320484661/16484816000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.add (.const (-6673/24482400)) (.mul (.var 2) (.const (1/40)))) (.mul (.var 1) (.add (.const (202950549469/9890889600000)) (.mul (.var 1) (.const (16330141/13187852800)))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (25387/163216000)) (.mul (.var 1) (.const (-1223989809/32969632000000)))))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (-33799/16321600)) (.mul (.var 1) (.add (.const (-447593313/6593926400000)) (.mul (.var 1) (.const (312766857/32969632000000)))))))))))))))))

def jointLink02RemainderE : RExpr (Fin 5) :=
  .add (.add (.add (.const (1/20)) (.mul (.var 2) (.const (-1/20)))) (.mul (.var 1) (.add (.const (-45961/1212000)) (.mul (.var 1) (.const (-1260869/1616000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.const (5330369/244824000)) (.mul (.var 1) (.const (-32178878661/16484816000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.add (.const (53927/24482400)) (.mul (.var 2) (.const (91/4040)))) (.mul (.var 1) (.add (.const (183158185469/9890889600000)) (.mul (.var 1) (.const (3650079611/3296963200000)))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (2310217/16484816000)) (.mul (.var 1) (.const (-111383072619/3329932832000000)))))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (-3075709/1648481600)) (.mul (.var 1) (.add (.const (-40730991483/665986566400000)) (.mul (.var 1) (.const (28461783987/3329932832000000)))))))))))))))))

def jointLink10RemainderE : RExpr (Fin 5) :=
  .add (.add (.mul (.var 3) (.const (-1/20))) (.mul (.var 1) (.add (.const (-45961/1212000)) (.mul (.var 1) (.const (-860869/1616000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.const (5936369/244824000)) (.mul (.var 1) (.const (-36320484661/16484816000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.add (.const (605387/24482400)) (.mul (.var 3) (.const (1/40)))) (.mul (.var 1) (.add (.const (202950549469/9890889600000)) (.mul (.var 1) (.const (16330141/13187852800)))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (25387/163216000)) (.mul (.var 1) (.const (-1223989809/32969632000000)))))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (-33799/16321600)) (.mul (.var 1) (.add (.const (-447593313/6593926400000)) (.mul (.var 1) (.const (312766857/32969632000000)))))))))))))))))

def jointLink12RemainderE : RExpr (Fin 5) :=
  .add (.add (.mul (.var 3) (.const (-1/20))) (.mul (.var 1) (.add (.const (-45961/1212000)) (.mul (.var 1) (.const (-1260869/1616000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.const (5330369/244824000)) (.mul (.var 1) (.const (-32178878661/16484816000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.add (.const (605387/24482400)) (.mul (.var 3) (.const (91/4040)))) (.mul (.var 1) (.add (.const (183158185469/9890889600000)) (.mul (.var 1) (.const (3650079611/3296963200000)))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (2310217/16484816000)) (.mul (.var 1) (.const (-111383072619/3329932832000000)))))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (-3075709/1648481600)) (.mul (.var 1) (.add (.const (-40730991483/665986566400000)) (.mul (.var 1) (.const (28461783987/3329932832000000)))))))))))))))))

def jointLink20RemainderE : RExpr (Fin 5) :=
  .add (.add (.mul (.var 4) (.const (-1/20))) (.mul (.var 1) (.add (.const (-12065723/204020000)) (.mul (.var 1) (.const (4841207209/164848160000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.add (.const (8899/102010)) (.mul (.var 1) (.add (.const (6016681949/247272240000)) (.mul (.var 1) (.const (-299422731779/164848160000000))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.add (.const (-641327/122412000)) (.mul (.var 4) (.const (1/40)))) (.mul (.var 1) (.add (.const (125309605997/32969632000000)) (.mul (.var 1) (.const (5994352323553/6659865664000000)))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (-499/12120)) (.mul (.var 1) (.add (.const (-14908819/4896480000)) (.mul (.var 1) (.const (-6996608251/329696320000000))))))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (605387/244824000)) (.mul (.var 1) (.add (.const (49732285279/197817792000000)) (.mul (.var 1) (.const (175173711473/33299328320000000)))))))))))))))))

def jointLink22RemainderE : RExpr (Fin 5) :=
  .add (.add (.mul (.var 4) (.const (-1/20))) (.mul (.var 1) (.add (.const (-6794519/612060000)) (.mul (.var 1) (.const (363074568209/164848160000000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.add (.const (499/6060)) (.mul (.var 1) (.add (.const (4976549/2448240000)) (.mul (.var 1) (.const (-300555668779/164848160000000))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.add (.const (-611377/122412000)) (.mul (.var 4) (.const (91/4040)))) (.mul (.var 1) (.add (.const (424244344991/98908896000000)) (.mul (.var 1) (.const (5689547436711/6659865664000000)))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (-45409/1224120)) (.mul (.var 1) (.add (.const (-1356702529/494544480000)) (.mul (.var 1) (.const (-636691350841/33299328320000000))))))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (55090217/24727224000)) (.mul (.var 1) (.add (.const (4525637960389/19979596992000000)) (.mul (.var 1) (.const (15940807744043/3363232160320000000)))))))))))))))))

def jointActivity0RemainderE : RExpr (Fin 5) :=
  .add (.add (.add (.const (321/101)) (.mul (.var 2) (.const (-1)))) (.mul (.var 1) (.add (.const (4987219/6120600)) (.mul (.var 1) (.const (436534101/8160800000)))))) (.mul (.var 0) (.add (.add (.add (.add (.add (.const (-100/101)) (.mul (.var 4) (.const (100/101)))) (.mul (.var 3) (.const (100/101)))) (.mul (.var 2) (.const (100/101)))) (.mul (.var 1) (.add (.add (.add (.add (.const (33584657/20606020)) (.mul (.var 4) (.const (3/2020)))) (.mul (.var 3) (.const (3/2020)))) (.mul (.var 2) (.const (3/2020)))) (.mul (.var 1) (.add (.const (557891171831/4994899248000)) (.mul (.var 1) (.const (-29124978707303/16649664160000000)))))))) (.mul (.var 0) (.add (.mul (.var 1) (.add (.add (.add (.add (.const (16467/20402)) (.mul (.var 4) (.const (499/606)))) (.mul (.var 3) (.const (499/606)))) (.mul (.var 2) (.const (499/606)))) (.mul (.var 1) (.add (.add (.add (.add (.const (-3203636951/18545418000)) (.mul (.var 4) (.const (41/808)))) (.mul (.var 3) (.const (41/808)))) (.mul (.var 2) (.const (41/808)))) (.mul (.var 1) (.add (.const (-46828529486899/4994899248000000)) (.mul (.var 1) (.const (10018966911681/33299328320000000))))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.const (13187425/9272709)) (.mul (.var 1) (.add (.const (2534310710293/14984697744000)) (.mul (.var 1) (.add (.const (2598625991350047/336323216032000000)) (.mul (.var 1) (.const (646877177168177/3363232160320000000)))))))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (203882917/3709083600)) (.mul (.var 1) (.add (.const (-1263813345001/2996939548800000)) (.mul (.var 1) (.add (.const (-2084359468137343/2017939296192000000)) (.mul (.var 1) (.const (-33085473267133/672646432064000000))))))))))))))))))

def jointTrace0RemainderE : RExpr (Fin 5) :=
  .mul (.var 1) (.add (.const (-499/606)) (.mul (.var 1) (.const (-407/4040))))

def jointValue0RemainderE : RExpr (Fin 5) :=
  .add (.add (.const (1/10)) (.mul (.var 1) (.const (3/500)))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.const (5343/50500)))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.const (-21201/255025)) (.mul (.var 1) (.const (-12005467/1030301000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.const (-293/101000)))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (33799/2040200)) (.mul (.var 1) (.const (2228641/515150500)))))))))))))))

def jointActivity1RemainderE : RExpr (Fin 5) :=
  .add (.add (.add (.const (220/101)) (.mul (.var 3) (.const (-1)))) (.mul (.var 1) (.add (.const (4987219/6120600)) (.mul (.var 1) (.const (436534101/8160800000)))))) (.mul (.var 0) (.add (.add (.add (.add (.add (.const (-100/101)) (.mul (.var 4) (.const (100/101)))) (.mul (.var 3) (.const (100/101)))) (.mul (.var 2) (.const (100/101)))) (.mul (.var 1) (.add (.add (.add (.add (.const (33584657/20606020)) (.mul (.var 4) (.const (3/2020)))) (.mul (.var 3) (.const (3/2020)))) (.mul (.var 2) (.const (3/2020)))) (.mul (.var 1) (.add (.const (557891171831/4994899248000)) (.mul (.var 1) (.const (-29124978707303/16649664160000000)))))))) (.mul (.var 0) (.add (.mul (.var 1) (.add (.add (.add (.add (.const (16467/20402)) (.mul (.var 4) (.const (499/606)))) (.mul (.var 3) (.const (499/606)))) (.mul (.var 2) (.const (499/606)))) (.mul (.var 1) (.add (.add (.add (.add (.const (-3203636951/18545418000)) (.mul (.var 4) (.const (41/808)))) (.mul (.var 3) (.const (41/808)))) (.mul (.var 2) (.const (41/808)))) (.mul (.var 1) (.add (.const (-46828529486899/4994899248000000)) (.mul (.var 1) (.const (10018966911681/33299328320000000))))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.const (13187425/9272709)) (.mul (.var 1) (.add (.const (2534310710293/14984697744000)) (.mul (.var 1) (.add (.const (2598625991350047/336323216032000000)) (.mul (.var 1) (.const (646877177168177/3363232160320000000)))))))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (203882917/3709083600)) (.mul (.var 1) (.add (.const (-1263813345001/2996939548800000)) (.mul (.var 1) (.add (.const (-2084359468137343/2017939296192000000)) (.mul (.var 1) (.const (-33085473267133/672646432064000000))))))))))))))))))

def jointActivity2RemainderE : RExpr (Fin 5) :=
  .add (.add (.add (.add (.add (.const (3859/10201)) (.mul (.var 4) (.const (-100/101)))) (.mul (.var 3) (.const (1/101)))) (.mul (.var 2) (.const (1/101)))) (.mul (.var 1) (.add (.const (41527393/206060200)) (.mul (.var 1) (.const (804023769047/20812080200000)))))) (.mul (.var 0) (.add (.add (.add (.add (.add (.const (-1800/10201)) (.mul (.var 4) (.const (1800/10201)))) (.mul (.var 3) (.const (1800/10201)))) (.mul (.var 2) (.const (1800/10201)))) (.mul (.var 1) (.add (.add (.add (.add (.const (-1699429413/1040604010)) (.mul (.var 4) (.const (-41359/5151505)))) (.mul (.var 3) (.const (-41359/5151505)))) (.mul (.var 2) (.const (-41359/5151505)))) (.mul (.var 1) (.add (.const (-2310703952561/78825753757500)) (.mul (.var 1) (.const (-42862117391348641/42460806024040000000)))))))) (.mul (.var 0) (.add (.mul (.var 1) (.add (.add (.add (.add (.const (1735901/6181806)) (.mul (.var 4) (.const (599/61206)))) (.mul (.var 3) (.const (599/61206)))) (.mul (.var 2) (.const (599/61206)))) (.mul (.var 1) (.add (.add (.add (.add (.const (117680683499/1873087218000)) (.mul (.var 4) (.const (845573/20606020)))) (.mul (.var 3) (.const (845573/20606020)))) (.mul (.var 2) (.const (845573/20606020)))) (.mul (.var 1) (.add (.const (1170796911374101/504484824048000000)) (.mul (.var 1) (.const (17328857855553211/169843224096160000000))))))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.const (52252483/1873087218)) (.mul (.var 1) (.add (.const (509258191477/7567272360720)) (.mul (.var 1) (.add (.const (223715129194460351/50952967228848000000)) (.mul (.var 1) (.const (2821676061712974531/17154165633712160000000)))))))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (244741217/374617443600)) (.mul (.var 1) (.add (.const (815465072128699/302690894428800000)) (.mul (.var 1) (.add (.const (-20310649822629301/101905934457696000000)) (.mul (.var 1) (.const (-682345924070962249/17154165633712160000000))))))))))))))))))

def jointTrace2RemainderE : RExpr (Fin 5) :=
  .mul (.var 1) (.add (.const (-599/61206)) (.mul (.var 1) (.const (-443466/5151505))))

def jointValue2RemainderE : RExpr (Fin 5) :=
  .add (.add (.const (1/10)) (.mul (.var 1) (.const (3/500)))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.const (4843/50500)))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.add (.const (-39877/510050)) (.mul (.var 1) (.const (-11699437/1030301000)))))) (.mul (.var 0) (.add (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.const (-26663/10201000)))))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.mul (.var 1) (.add (.const (3075709/206060200)) (.mul (.var 1) (.const (202806331/52030200500)))))))))))))))

def residualE (joint : Bool) : Coord → RExpr (Fin 5)
  | .inl (i,j) => if joint then
      if i = 0 then if j = 0 then jointLink00RemainderE else if j = 1 then jointLink00RemainderE else jointLink02RemainderE
      else if i = 1 then if j = 0 then jointLink10RemainderE else if j = 1 then jointLink10RemainderE else jointLink12RemainderE
      else if j = 0 then jointLink20RemainderE else if j = 1 then jointLink20RemainderE else jointLink22RemainderE
    else
      if i = 0 then if j = 0 then singleLink00RemainderE else if j = 1 then singleLink01RemainderE else singleLink01RemainderE
      else if i = 1 then if j = 0 then singleLink10RemainderE else if j = 1 then singleLink01RemainderE else singleLink01RemainderE
      else if j = 0 then singleLink20RemainderE else if j = 1 then singleLink01RemainderE else singleLink01RemainderE
  | .inr (.inl i) => if joint then
      if i = 0 then jointActivity0RemainderE else if i = 1 then jointActivity1RemainderE else jointActivity2RemainderE
    else if i = 0 then singleActivity0RemainderE else if i = 1 then singleLink01RemainderE else singleLink01RemainderE
  | .inr (.inr (.inl (i,_,_))) => if joint then
      if i = 0 then jointValue0RemainderE else if i = 1 then jointValue0RemainderE else jointValue2RemainderE
    else if i = 0 then singleValue0RemainderE else if i = 1 then singleLink01RemainderE else singleLink01RemainderE
  | .inr (.inr (.inr (i,_))) => if joint then
      if i = 0 then jointTrace0RemainderE else if i = 1 then jointTrace0RemainderE else jointTrace2RemainderE
    else if i = 0 then singleTrace0RemainderE else if i = 1 then singleLink01RemainderE else singleLink01RemainderE

def residualBox (i : Fin 5) : ℚ × ℚ :=
  if i = 0 then (0,1/1000000) else if i = 1 then (0,40) else (0,1)

/-- Every proposed remainder has a finite rational enclosure. The
meaning of these expressions is supplied by the separate identities. -/
theorem residual_enclosure_check : ∀ joint c,
    ((residualE joint c).bound residualBox).ok = true ∧
      ((residualE joint c).bound residualBox).mag ≤ 1000000 := by
  decide +kernel

end MindFormal.CoholdingSource
