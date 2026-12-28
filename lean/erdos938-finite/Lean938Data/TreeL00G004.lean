import Lean938Data.Leaves064
import Lean938Data.Leaves065
import Lean938Data.Leaves066
import Lean938Data.Leaves067
import Lean938Data.Leaves068
import Lean938Data.Leaves069
import Lean938Data.Leaves070
import Lean938Data.Leaves071
import Lean938Data.Leaves072
import Lean938Data.Leaves073
import Lean938Data.Leaves074
import Lean938Data.Leaves075
import Lean938Data.Leaves076
import Lean938Data.Leaves077
import Lean938Data.Leaves078
import Lean938Data.Leaves079

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node00_0256 : RankTree := .node 256 leaf0512 leaf0513
theorem node00_0256Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0256 := ReverseTree.node leaf0512Reverse leaf0513Reverse
theorem node00_0256Scan : node00_0256.scanTree (State.two 10000381534660490391 10000381534975763912)=some (State.two 10000383009850080125 10000383011257259052) := scan_node leaf0512Scan leaf0513Scan
theorem node00_0256Size : node00_0256.size=512 := by
  change leaf0512.size+leaf0513.size=512
  rw [leaf0512Size,leaf0513Size]

def node00_0257 : RankTree := .node 256 leaf0514 leaf0515
theorem node00_0257Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0257 := ReverseTree.node leaf0514Reverse leaf0515Reverse
theorem node00_0257Scan : node00_0257.scanTree (State.two 10000383009850080125 10000383011257259052)=some (State.two 10000384522419794048 10000384522945817764) := scan_node leaf0514Scan leaf0515Scan
theorem node00_0257Size : node00_0257.size=512 := by
  change leaf0514.size+leaf0515.size=512
  rw [leaf0514Size,leaf0515Size]

def node00_0258 : RankTree := .node 256 leaf0516 leaf0517
theorem node00_0258Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0258 := ReverseTree.node leaf0516Reverse leaf0517Reverse
theorem node00_0258Scan : node00_0258.scanTree (State.two 10000384522419794048 10000384522945817764)=some (State.two 10000386003724900000 10000386007197531912) := scan_node leaf0516Scan leaf0517Scan
theorem node00_0258Size : node00_0258.size=512 := by
  change leaf0516.size+leaf0517.size=512
  rw [leaf0516Size,leaf0517Size]

def node00_0259 : RankTree := .node 256 leaf0518 leaf0519
theorem node00_0259Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0259 := ReverseTree.node leaf0518Reverse leaf0519Reverse
theorem node00_0259Scan : node00_0259.scanTree (State.two 10000386003724900000 10000386007197531912)=some (State.two 10000387513623408867 10000387514518222761) := scan_node leaf0518Scan leaf0519Scan
theorem node00_0259Size : node00_0259.size=512 := by
  change leaf0518.size+leaf0519.size=512
  rw [leaf0518Size,leaf0519Size]

def node00_0260 : RankTree := .node 256 leaf0520 leaf0521
theorem node00_0260Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0260 := ReverseTree.node leaf0520Reverse leaf0521Reverse
theorem node00_0260Scan : node00_0260.scanTree (State.two 10000387513623408867 10000387514518222761)=some (State.two 10000388992503022272 10000388993038304000) := scan_node leaf0520Scan leaf0521Scan
theorem node00_0260Size : node00_0260.size=512 := by
  change leaf0520.size+leaf0521.size=512
  rw [leaf0520Size,leaf0521Size]

def node00_0261 : RankTree := .node 256 leaf0522 leaf0523
theorem node00_0261Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0261 := ReverseTree.node leaf0522Reverse leaf0523Reverse
theorem node00_0261Scan : node00_0261.scanTree (State.two 10000388992503022272 10000388993038304000)=some (State.two 10000390458918032000 10000390461531406848) := scan_node leaf0522Scan leaf0523Scan
theorem node00_0261Size : node00_0261.size=512 := by
  change leaf0522.size+leaf0523.size=512
  rw [leaf0522Size,leaf0523Size]

def node00_0262 : RankTree := .node 256 leaf0524 leaf0525
theorem node00_0262Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0262 := ReverseTree.node leaf0524Reverse leaf0525Reverse
theorem node00_0262Scan : node00_0262.scanTree (State.two 10000390458918032000 10000390461531406848)=some (State.two 10000391935468536900 10000391938355901024) := scan_node leaf0524Scan leaf0525Scan
theorem node00_0262Size : node00_0262.size=512 := by
  change leaf0524.size+leaf0525.size=512
  rw [leaf0524Size,leaf0525Size]

def node00_0263 : RankTree := .node 256 leaf0526 leaf0527
theorem node00_0263Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0263 := ReverseTree.node leaf0526Reverse leaf0527Reverse
theorem node00_0263Scan : node00_0263.scanTree (State.two 10000391935468536900 10000391938355901024)=some (State.two 10000393448976770312 10000393453391616900) := scan_node leaf0526Scan leaf0527Scan
theorem node00_0263Size : node00_0263.size=512 := by
  change leaf0526.size+leaf0527.size=512
  rw [leaf0526Size,leaf0527Size]

def node00_0264 : RankTree := .node 256 leaf0528 leaf0529
theorem node00_0264Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0264 := ReverseTree.node leaf0528Reverse leaf0529Reverse
theorem node00_0264Scan : node00_0264.scanTree (State.two 10000393448976770312 10000393453391616900)=some (State.two 10000394933755170848 10000394939555667000) := scan_node leaf0528Scan leaf0529Scan
theorem node00_0264Size : node00_0264.size=512 := by
  change leaf0528.size+leaf0529.size=512
  rw [leaf0528Size,leaf0529Size]

def node00_0265 : RankTree := .node 256 leaf0530 leaf0531
theorem node00_0265Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0265 := ReverseTree.node leaf0530Reverse leaf0531Reverse
theorem node00_0265Scan : node00_0265.scanTree (State.two 10000394933755170848 10000394939555667000)=some (State.two 10000396451414227375 10000396452630739203) := scan_node leaf0530Scan leaf0531Scan
theorem node00_0265Size : node00_0265.size=512 := by
  change leaf0530.size+leaf0531.size=512
  rw [leaf0530Size,leaf0531Size]

def node00_0266 : RankTree := .node 256 leaf0532 leaf0533
theorem node00_0266Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0266 := ReverseTree.node leaf0532Reverse leaf0533Reverse
theorem node00_0266Scan : node00_0266.scanTree (State.two 10000396451414227375 10000396452630739203)=some (State.two 10000397931265374084 10000397931511013568) := scan_node leaf0532Scan leaf0533Scan
theorem node00_0266Size : node00_0266.size=512 := by
  change leaf0532.size+leaf0533.size=512
  rw [leaf0532Size,leaf0533Size]

def node00_0267 : RankTree := .node 256 leaf0534 leaf0535
theorem node00_0267Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0267 := ReverseTree.node leaf0534Reverse leaf0535Reverse
theorem node00_0267Scan : node00_0267.scanTree (State.two 10000397931265374084 10000397931511013568)=some (State.two 10000399423890182596 10000399430214864225) := scan_node leaf0534Scan leaf0535Scan
theorem node00_0267Size : node00_0267.size=512 := by
  change leaf0534.size+leaf0535.size=512
  rw [leaf0534Size,leaf0535Size]

def node00_0268 : RankTree := .node 256 leaf0536 leaf0537
theorem node00_0268Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0268 := ReverseTree.node leaf0536Reverse leaf0537Reverse
theorem node00_0268Scan : node00_0268.scanTree (State.two 10000399423890182596 10000399430214864225)=some (State.two 10000400926360898349 10000400926536582408) := scan_node leaf0536Scan leaf0537Scan
theorem node00_0268Size : node00_0268.size=512 := by
  change leaf0536.size+leaf0537.size=512
  rw [leaf0536Size,leaf0537Size]

def node00_0269 : RankTree := .node 256 leaf0538 leaf0539
theorem node00_0269Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0269 := ReverseTree.node leaf0538Reverse leaf0539Reverse
theorem node00_0269Scan : node00_0269.scanTree (State.two 10000400926360898349 10000400926536582408)=some (State.two 10000402411315538048 10000402411743839925) := scan_node leaf0538Scan leaf0539Scan
theorem node00_0269Size : node00_0269.size=512 := by
  change leaf0538.size+leaf0539.size=512
  rw [leaf0538Size,leaf0539Size]

def node00_0270 : RankTree := .node 256 leaf0540 leaf0541
theorem node00_0270Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0270 := ReverseTree.node leaf0540Reverse leaf0541Reverse
theorem node00_0270Scan : node00_0270.scanTree (State.two 10000402411315538048 10000402411743839925)=some (State.two 10000403878205698848 10000403879897221587) := scan_node leaf0540Scan leaf0541Scan
theorem node00_0270Size : node00_0270.size=512 := by
  change leaf0540.size+leaf0541.size=512
  rw [leaf0540Size,leaf0541Size]

def node00_0271 : RankTree := .node 256 leaf0542 leaf0543
theorem node00_0271Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0271 := ReverseTree.node leaf0542Reverse leaf0543Reverse
theorem node00_0271Scan : node00_0271.scanTree (State.two 10000403878205698848 10000403879897221587)=some (State.two 10000405362767113009 10000405362984873608) := scan_node leaf0542Scan leaf0543Scan
theorem node00_0271Size : node00_0271.size=512 := by
  change leaf0542.size+leaf0543.size=512
  rw [leaf0542Size,leaf0543Size]

def node00_0272 : RankTree := .node 256 leaf0544 leaf0545
theorem node00_0272Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0272 := ReverseTree.node leaf0544Reverse leaf0545Reverse
theorem node00_0272Scan : node00_0272.scanTree (State.two 10000405362767113009 10000405362984873608)=some (State.two 10000406837658978027 10000406839819144500) := scan_node leaf0544Scan leaf0545Scan
theorem node00_0272Size : node00_0272.size=512 := by
  change leaf0544.size+leaf0545.size=512
  rw [leaf0544Size,leaf0545Size]

def node00_0273 : RankTree := .node 256 leaf0546 leaf0547
theorem node00_0273Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0273 := ReverseTree.node leaf0546Reverse leaf0547Reverse
theorem node00_0273Scan : node00_0273.scanTree (State.two 10000406837658978027 10000406839819144500)=some (State.two 10000408316540020272 10000408322719212841) := scan_node leaf0546Scan leaf0547Scan
theorem node00_0273Size : node00_0273.size=512 := by
  change leaf0546.size+leaf0547.size=512
  rw [leaf0546Size,leaf0547Size]

def node00_0274 : RankTree := .node 256 leaf0548 leaf0549
theorem node00_0274Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0274 := ReverseTree.node leaf0548Reverse leaf0549Reverse
theorem node00_0274Scan : node00_0274.scanTree (State.two 10000408316540020272 10000408322719212841)=some (State.two 10000409822266662500 10000409827994166681) := scan_node leaf0548Scan leaf0549Scan
theorem node00_0274Size : node00_0274.size=512 := by
  change leaf0548.size+leaf0549.size=512
  rw [leaf0548Size,leaf0549Size]

def node00_0275 : RankTree := .node 256 leaf0550 leaf0551
theorem node00_0275Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0275 := ReverseTree.node leaf0550Reverse leaf0551Reverse
theorem node00_0275Scan : node00_0275.scanTree (State.two 10000409822266662500 10000409827994166681)=some (State.two 10000411307970492249 10000411314295177636) := scan_node leaf0550Scan leaf0551Scan
theorem node00_0275Size : node00_0275.size=512 := by
  change leaf0550.size+leaf0551.size=512
  rw [leaf0550Size,leaf0551Size]

def node00_0276 : RankTree := .node 256 leaf0552 leaf0553
theorem node00_0276Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0276 := ReverseTree.node leaf0552Reverse leaf0553Reverse
theorem node00_0276Scan : node00_0276.scanTree (State.two 10000411307970492249 10000411314295177636)=some (State.two 10000412794504442376 10000412800596299041) := scan_node leaf0552Scan leaf0553Scan
theorem node00_0276Size : node00_0276.size=512 := by
  change leaf0552.size+leaf0553.size=512
  rw [leaf0552Size,leaf0553Size]

def node00_0277 : RankTree := .node 256 leaf0554 leaf0555
theorem node00_0277Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0277 := ReverseTree.node leaf0554Reverse leaf0555Reverse
theorem node00_0277Scan : node00_0277.scanTree (State.two 10000412794504442376 10000412800596299041)=some (State.two 10000414267923471921 10000414271662236872) := scan_node leaf0554Scan leaf0555Scan
theorem node00_0277Size : node00_0277.size=512 := by
  change leaf0554.size+leaf0555.size=512
  rw [leaf0554Size,leaf0555Size]

def node00_0278 : RankTree := .node 256 leaf0556 leaf0557
theorem node00_0278Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0278 := ReverseTree.node leaf0556Reverse leaf0557Reverse
theorem node00_0278Scan : node00_0278.scanTree (State.two 10000414267923471921 10000414271662236872)=some (State.two 10000415804322241000 10000415804822307216) := scan_node leaf0556Scan leaf0557Scan
theorem node00_0278Size : node00_0278.size=512 := by
  change leaf0556.size+leaf0557.size=512
  rw [leaf0556Size,leaf0557Size]

def node00_0279 : RankTree := .node 256 leaf0558 leaf0559
theorem node00_0279Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0279 := ReverseTree.node leaf0558Reverse leaf0559Reverse
theorem node00_0279Scan : node00_0279.scanTree (State.two 10000415804322241000 10000415804822307216)=some (State.two 10000417272149700496 10000417277000073800) := scan_node leaf0558Scan leaf0559Scan
theorem node00_0279Size : node00_0279.size=512 := by
  change leaf0558.size+leaf0559.size=512
  rw [leaf0558Size,leaf0559Size]

def node00_0280 : RankTree := .node 256 leaf0560 leaf0561
theorem node00_0280Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0280 := ReverseTree.node leaf0560Reverse leaf0561Reverse
theorem node00_0280Scan : node00_0280.scanTree (State.two 10000417272149700496 10000417277000073800)=some (State.two 10000418743891324872 10000418745801889161) := scan_node leaf0560Scan leaf0561Scan
theorem node00_0280Size : node00_0280.size=512 := by
  change leaf0560.size+leaf0561.size=512
  rw [leaf0560Size,leaf0561Size]

def node00_0281 : RankTree := .node 256 leaf0562 leaf0563
theorem node00_0281Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0281 := ReverseTree.node leaf0562Reverse leaf0563Reverse
theorem node00_0281Scan : node00_0281.scanTree (State.two 10000418743891324872 10000418745801889161)=some (State.two 10000420228671603200 10000420232103562816) := scan_node leaf0562Scan leaf0563Scan
theorem node00_0281Size : node00_0281.size=512 := by
  change leaf0562.size+leaf0563.size=512
  rw [leaf0562Size,leaf0563Size]

def node00_0282 : RankTree := .node 256 leaf0564 leaf0565
theorem node00_0282Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0282 := ReverseTree.node leaf0564Reverse leaf0565Reverse
theorem node00_0282Scan : node00_0282.scanTree (State.two 10000420228671603200 10000420232103562816)=some (State.two 10000421767118754848 10000421769002856409) := scan_node leaf0564Scan leaf0565Scan
theorem node00_0282Size : node00_0282.size=512 := by
  change leaf0564.size+leaf0565.size=512
  rw [leaf0564Size,leaf0565Size]

def node00_0283 : RankTree := .node 256 leaf0566 leaf0567
theorem node00_0283Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0283 := ReverseTree.node leaf0566Reverse leaf0567Reverse
theorem node00_0283Scan : node00_0283.scanTree (State.two 10000421767118754848 10000421769002856409)=some (State.two 10000423236812652108 10000423242655376400) := scan_node leaf0566Scan leaf0567Scan
theorem node00_0283Size : node00_0283.size=512 := by
  change leaf0566.size+leaf0567.size=512
  rw [leaf0566Size,leaf0567Size]

def node00_0284 : RankTree := .node 256 leaf0568 leaf0569
theorem node00_0284Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0284 := ReverseTree.node leaf0568Reverse leaf0569Reverse
theorem node00_0284Scan : node00_0284.scanTree (State.two 10000423236812652108 10000423242655376400)=some (State.two 10000424728957384225 10000424729448448759) := scan_node leaf0568Scan leaf0569Scan
theorem node00_0284Size : node00_0284.size=512 := by
  change leaf0568.size+leaf0569.size=512
  rw [leaf0568Size,leaf0569Size]

def node00_0285 : RankTree := .node 256 leaf0570 leaf0571
theorem node00_0285Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0285 := ReverseTree.node leaf0570Reverse leaf0571Reverse
theorem node00_0285Scan : node00_0285.scanTree (State.two 10000424728957384225 10000424729448448759)=some (State.two 10000426227030081927 10000426227441324867) := scan_node leaf0570Scan leaf0571Scan
theorem node00_0285Size : node00_0285.size=512 := by
  change leaf0570.size+leaf0571.size=512
  rw [leaf0570Size,leaf0571Size]

def node00_0286 : RankTree := .node 256 leaf0572 leaf0573
theorem node00_0286Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0286 := ReverseTree.node leaf0572Reverse leaf0573Reverse
theorem node00_0286Scan : node00_0286.scanTree (State.two 10000426227030081927 10000426227441324867)=some (State.two 10000427701561731225 10000427706241427232) := scan_node leaf0572Scan leaf0573Scan
theorem node00_0286Size : node00_0286.size=512 := by
  change leaf0572.size+leaf0573.size=512
  rw [leaf0572Size,leaf0573Size]

def node00_0287 : RankTree := .node 256 leaf0574 leaf0575
theorem node00_0287Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0287 := ReverseTree.node leaf0574Reverse leaf0575Reverse
theorem node00_0287Scan : node00_0287.scanTree (State.two 10000427701561731225 10000427706241427232)=some (State.two 10000429173133443200 10000429175214688324) := scan_node leaf0574Scan leaf0575Scan
theorem node00_0287Size : node00_0287.size=512 := by
  change leaf0574.size+leaf0575.size=512
  rw [leaf0574Size,leaf0575Size]

def node00_0288 : RankTree := .node 256 leaf0576 leaf0577
theorem node00_0288Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0288 := ReverseTree.node leaf0576Reverse leaf0577Reverse
theorem node00_0288Scan : node00_0288.scanTree (State.two 10000429173133443200 10000429175214688324)=some (State.two 10000430678156774863 10000430680491211536) := scan_node leaf0576Scan leaf0577Scan
theorem node00_0288Size : node00_0288.size=512 := by
  change leaf0576.size+leaf0577.size=512
  rw [leaf0576Size,leaf0577Size]

def node00_0289 : RankTree := .node 256 leaf0578 leaf0579
theorem node00_0289Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0289 := ReverseTree.node leaf0578Reverse leaf0579Reverse
theorem node00_0289Scan : node00_0289.scanTree (State.two 10000430678156774863 10000430680491211536)=some (State.two 10000432185767848036 10000432187228062296) := scan_node leaf0578Scan leaf0579Scan
theorem node00_0289Size : node00_0289.size=512 := by
  change leaf0578.size+leaf0579.size=512
  rw [leaf0578Size,leaf0579Size]

def node00_0290 : RankTree := .node 256 leaf0580 leaf0581
theorem node00_0290Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0290 := ReverseTree.node leaf0580Reverse leaf0581Reverse
theorem node00_0290Scan : node00_0290.scanTree (State.two 10000432185767848036 10000432187228062296)=some (State.two 10000433665745827984 10000433672070520441) := scan_node leaf0580Scan leaf0581Scan
theorem node00_0290Size : node00_0290.size=512 := by
  change leaf0580.size+leaf0581.size=512
  rw [leaf0580Size,leaf0581Size]

def node00_0291 : RankTree := .node 256 leaf0582 leaf0583
theorem node00_0291Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0291 := ReverseTree.node leaf0582Reverse leaf0583Reverse
theorem node00_0291Scan : node00_0291.scanTree (State.two 10000433665745827984 10000433672070520441)=some (State.two 10000435152048610369 10000435158373303296) := scan_node leaf0582Scan leaf0583Scan
theorem node00_0291Size : node00_0291.size=512 := by
  change leaf0582.size+leaf0583.size=512
  rw [leaf0582Size,leaf0583Size]

def node00_0292 : RankTree := .node 256 leaf0584 leaf0585
theorem node00_0292Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0292 := ReverseTree.node leaf0584Reverse leaf0585Reverse
theorem node00_0292Scan : node00_0292.scanTree (State.two 10000435152048610369 10000435158373303296)=some (State.two 10000436619377423025 10000436620871604375) := scan_node leaf0584Scan leaf0585Scan
theorem node00_0292Size : node00_0292.size=512 := by
  change leaf0584.size+leaf0585.size=512
  rw [leaf0584Size,leaf0585Size]

def node00_0293 : RankTree := .node 256 leaf0586 leaf0587
theorem node00_0293Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0293 := ReverseTree.node leaf0586Reverse leaf0587Reverse
theorem node00_0293Scan : node00_0293.scanTree (State.two 10000436619377423025 10000436620871604375)=some (State.two 10000438117599283200 10000438118329812624) := scan_node leaf0586Scan leaf0587Scan
theorem node00_0293Size : node00_0293.size=512 := by
  change leaf0586.size+leaf0587.size=512
  rw [leaf0586Size,leaf0587Size]

def node00_0294 : RankTree := .node 256 leaf0588 leaf0589
theorem node00_0294Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0294 := ReverseTree.node leaf0588Reverse leaf0589Reverse
theorem node00_0294Scan : node00_0294.scanTree (State.two 10000438117599283200 10000438118329812624)=some (State.two 10000439617319208972 10000439620269936768) := scan_node leaf0588Scan leaf0589Scan
theorem node00_0294Size : node00_0294.size=512 := by
  change leaf0588.size+leaf0589.size=512
  rw [leaf0588Size,leaf0589Size]

def node00_0295 : RankTree := .node 256 leaf0590 leaf0591
theorem node00_0295Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0295 := ReverseTree.node leaf0590Reverse leaf0591Reverse
theorem node00_0295Scan : node00_0295.scanTree (State.two 10000439617319208972 10000439620269936768)=some (State.two 10000441109910234025 10000441110776508504) := scan_node leaf0590Scan leaf0591Scan
theorem node00_0295Size : node00_0295.size=512 := by
  change leaf0590.size+leaf0591.size=512
  rw [leaf0590Size,leaf0591Size]

def node00_0296 : RankTree := .node 256 leaf0592 leaf0593
theorem node00_0296Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0296 := ReverseTree.node leaf0592Reverse leaf0593Reverse
theorem node00_0296Scan : node00_0296.scanTree (State.two 10000441109910234025 10000441110776508504)=some (State.two 10000442596213569600 10000442598034969944) := scan_node leaf0592Scan leaf0593Scan
theorem node00_0296Size : node00_0296.size=512 := by
  change leaf0592.size+leaf0593.size=512
  rw [leaf0592Size,leaf0593Size]

def node00_0297 : RankTree := .node 256 leaf0594 leaf0595
theorem node00_0297Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0297 := ReverseTree.node leaf0594Reverse leaf0595Reverse
theorem node00_0297Scan : node00_0297.scanTree (State.two 10000442596213569600 10000442598034969944)=some (State.two 10000444081798024803 10000444082517015625) := scan_node leaf0594Scan leaf0595Scan
theorem node00_0297Size : node00_0297.size=512 := by
  change leaf0594.size+leaf0595.size=512
  rw [leaf0594Size,leaf0595Size]

def node00_0298 : RankTree := .node 256 leaf0596 leaf0597
theorem node00_0298Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0298 := ReverseTree.node leaf0596Reverse leaf0597Reverse
theorem node00_0298Scan : node00_0298.scanTree (State.two 10000444081798024803 10000444082517015625)=some (State.two 10000445575145268321 10000445577286852872) := scan_node leaf0596Scan leaf0597Scan
theorem node00_0298Size : node00_0298.size=512 := by
  change leaf0596.size+leaf0597.size=512
  rw [leaf0596Size,leaf0597Size]

def node00_0299 : RankTree := .node 256 leaf0598 leaf0599
theorem node00_0299Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0299 := ReverseTree.node leaf0598Reverse leaf0599Reverse
theorem node00_0299Scan : node00_0299.scanTree (State.two 10000445575145268321 10000445577286852872)=some (State.two 10000447062069123200 10000447062358840704) := scan_node leaf0598Scan leaf0599Scan
theorem node00_0299Size : node00_0299.size=512 := by
  change leaf0598.size+leaf0599.size=512
  rw [leaf0598Size,leaf0599Size]

def node00_0300 : RankTree := .node 256 leaf0600 leaf0601
theorem node00_0300Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0300 := ReverseTree.node leaf0600Reverse leaf0601Reverse
theorem node00_0300Scan : node00_0300.scanTree (State.two 10000447062069123200 10000447062358840704)=some (State.two 10000448560402107889 10000448564740448768) := scan_node leaf0600Scan leaf0601Scan
theorem node00_0300Size : node00_0300.size=512 := by
  change leaf0600.size+leaf0601.size=512
  rw [leaf0600Size,leaf0601Size]

def node00_0301 : RankTree := .node 256 leaf0602 leaf0603
theorem node00_0301Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0301 := ReverseTree.node leaf0602Reverse leaf0603Reverse
theorem node00_0301Scan : node00_0301.scanTree (State.two 10000448560402107889 10000448564740448768)=some (State.two 10000450072004787684 10000450078329485329) := scan_node leaf0602Scan leaf0603Scan
theorem node00_0301Size : node00_0301.size=512 := by
  change leaf0602.size+leaf0603.size=512
  rw [leaf0602Size,leaf0603Size]

def node00_0302 : RankTree := .node 256 leaf0604 leaf0605
theorem node00_0302Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0302 := ReverseTree.node leaf0604Reverse leaf0605Reverse
theorem node00_0302Scan : node00_0302.scanTree (State.two 10000450072004787684 10000450078329485329)=some (State.two 10000451552194490888 10000451558308789249) := scan_node leaf0604Scan leaf0605Scan
theorem node00_0302Size : node00_0302.size=512 := by
  change leaf0604.size+leaf0605.size=512
  rw [leaf0604Size,leaf0605Size]

def node00_0303 : RankTree := .node 256 leaf0606 leaf0607
theorem node00_0303Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0303 := ReverseTree.node leaf0606Reverse leaf0607Reverse
theorem node00_0303Scan : node00_0303.scanTree (State.two 10000451552194490888 10000451558308789249)=some (State.two 10000453011663110832 10000453012633649124) := scan_node leaf0606Scan leaf0607Scan
theorem node00_0303Size : node00_0303.size=512 := by
  change leaf0606.size+leaf0607.size=512
  rw [leaf0606Size,leaf0607Size]

def node00_0304 : RankTree := .node 256 leaf0608 leaf0609
theorem node00_0304Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0304 := ReverseTree.node leaf0608Reverse leaf0609Reverse
theorem node00_0304Scan : node00_0304.scanTree (State.two 10000453011663110832 10000453012633649124)=some (State.two 10000454511943026576 10000454518267725625) := scan_node leaf0608Scan leaf0609Scan
theorem node00_0304Size : node00_0304.size=512 := by
  change leaf0608.size+leaf0609.size=512
  rw [leaf0608Size,leaf0609Size]

def node00_0305 : RankTree := .node 256 leaf0610 leaf0611
theorem node00_0305Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0305 := ReverseTree.node leaf0610Reverse leaf0611Reverse
theorem node00_0305Scan : node00_0305.scanTree (State.two 10000454511943026576 10000454518267725625)=some (State.two 10000456005198400000 10000456006542963200) := scan_node leaf0610Scan leaf0611Scan
theorem node00_0305Size : node00_0305.size=512 := by
  change leaf0610.size+leaf0611.size=512
  rw [leaf0610Size,leaf0611Size]

def node00_0306 : RankTree := .node 256 leaf0612 leaf0613
theorem node00_0306Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0306 := ReverseTree.node leaf0612Reverse leaf0613Reverse
theorem node00_0306Scan : node00_0306.scanTree (State.two 10000456005198400000 10000456006542963200)=some (State.two 10000457501742761600 10000457501940908275) := scan_node leaf0612Scan leaf0613Scan
theorem node00_0306Size : node00_0306.size=512 := by
  change leaf0612.size+leaf0613.size=512
  rw [leaf0612Size,leaf0613Size]

def node00_0307 : RankTree := .node 256 leaf0614 leaf0615
theorem node00_0307Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0307 := ReverseTree.node leaf0614Reverse leaf0615Reverse
theorem node00_0307Scan : node00_0307.scanTree (State.two 10000457501742761600 10000457501940908275)=some (State.two 10000458993998116872 10000458996155154289) := scan_node leaf0614Scan leaf0615Scan
theorem node00_0307Size : node00_0307.size=512 := by
  change leaf0614.size+leaf0615.size=512
  rw [leaf0614Size,leaf0615Size]

def node00_0308 : RankTree := .node 256 leaf0616 leaf0617
theorem node00_0308Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0308 := ReverseTree.node leaf0616Reverse leaf0617Reverse
theorem node00_0308Scan : node00_0308.scanTree (State.two 10000458993998116872 10000458996155154289)=some (State.two 10000460463485716225 10000460469810417156) := scan_node leaf0616Scan leaf0617Scan
theorem node00_0308Size : node00_0308.size=512 := by
  change leaf0616.size+leaf0617.size=512
  rw [leaf0616Size,leaf0617Size]

def node00_0309 : RankTree := .node 256 leaf0618 leaf0619
theorem node00_0309Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0309 := ReverseTree.node leaf0618Reverse leaf0619Reverse
theorem node00_0309Scan : node00_0309.scanTree (State.two 10000460463485716225 10000460469810417156)=some (State.two 10000461962410978500 10000461962439892804) := scan_node leaf0618Scan leaf0619Scan
theorem node00_0309Size : node00_0309.size=512 := by
  change leaf0618.size+leaf0619.size=512
  rw [leaf0618Size,leaf0619Size]

def node00_0310 : RankTree := .node 256 leaf0620 leaf0621
theorem node00_0310Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0310 := ReverseTree.node leaf0620Reverse leaf0621Reverse
theorem node00_0310Scan : node00_0310.scanTree (State.two 10000461962410978500 10000461962439892804)=some (State.two 10000463446410113057 10000463448348246528) := scan_node leaf0620Scan leaf0621Scan
theorem node00_0310Size : node00_0310.size=512 := by
  change leaf0620.size+leaf0621.size=512
  rw [leaf0620Size,leaf0621Size]

def node00_0311 : RankTree := .node 256 leaf0622 leaf0623
theorem node00_0311Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0311 := ReverseTree.node leaf0622Reverse leaf0623Reverse
theorem node00_0311Scan : node00_0311.scanTree (State.two 10000463446410113057 10000463448348246528)=some (State.two 10000464926853103425 10000464928725071241) := scan_node leaf0622Scan leaf0623Scan
theorem node00_0311Size : node00_0311.size=512 := by
  change leaf0622.size+leaf0623.size=512
  rw [leaf0622Size,leaf0623Size]

def node00_0312 : RankTree := .node 256 leaf0624 leaf0625
theorem node00_0312Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0312 := ReverseTree.node leaf0624Reverse leaf0625Reverse
theorem node00_0312Scan : node00_0312.scanTree (State.two 10000464926853103425 10000464928725071241)=some (State.two 10000466427679582464 10000466434004285281) := scan_node leaf0624Scan leaf0625Scan
theorem node00_0312Size : node00_0312.size=512 := by
  change leaf0624.size+leaf0625.size=512
  rw [leaf0624Size,leaf0625Size]

def node00_0313 : RankTree := .node 256 leaf0626 leaf0627
theorem node00_0313Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0313 := ReverseTree.node leaf0626Reverse leaf0627Reverse
theorem node00_0313Scan : node00_0313.scanTree (State.two 10000466427679582464 10000466434004285281)=some (State.two 10000467927097930303 10000467927916731992) := scan_node leaf0626Scan leaf0627Scan
theorem node00_0313Size : node00_0313.size=512 := by
  change leaf0626.size+leaf0627.size=512
  rw [leaf0626Size,leaf0627Size]

def node00_0314 : RankTree := .node 256 leaf0628 leaf0629
theorem node00_0314Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0314 := ReverseTree.node leaf0628Reverse leaf0629Reverse
theorem node00_0314Scan : node00_0314.scanTree (State.two 10000467927097930303 10000467927916731992)=some (State.two 10000469387640719376 10000469393965423129) := scan_node leaf0628Scan leaf0629Scan
theorem node00_0314Size : node00_0314.size=512 := by
  change leaf0628.size+leaf0629.size=512
  rw [leaf0628Size,leaf0629Size]

def node00_0315 : RankTree := .node 256 leaf0630 leaf0631
theorem node00_0315Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0315 := ReverseTree.node leaf0630Reverse leaf0631Reverse
theorem node00_0315Scan : node00_0315.scanTree (State.two 10000469387640719376 10000469393965423129)=some (State.two 10000470890156298752 10000470891011755608) := scan_node leaf0630Scan leaf0631Scan
theorem node00_0315Size : node00_0315.size=512 := by
  change leaf0630.size+leaf0631.size=512
  rw [leaf0630Size,leaf0631Size]

def node00_0316 : RankTree := .node 256 leaf0632 leaf0633
theorem node00_0316Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0316 := ReverseTree.node leaf0632Reverse leaf0633Reverse
theorem node00_0316Scan : node00_0316.scanTree (State.two 10000470890156298752 10000470891011755608)=some (State.two 10000472357051481888 10000472360251703716) := scan_node leaf0632Scan leaf0633Scan
theorem node00_0316Size : node00_0316.size=512 := by
  change leaf0632.size+leaf0633.size=512
  rw [leaf0632Size,leaf0633Size]

def node00_0317 : RankTree := .node 256 leaf0634 leaf0635
theorem node00_0317Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0317 := ReverseTree.node leaf0634Reverse leaf0635Reverse
theorem node00_0317Scan : node00_0317.scanTree (State.two 10000472357051481888 10000472360251703716)=some (State.two 10000473847511978988 10000473852882066724) := scan_node leaf0634Scan leaf0635Scan
theorem node00_0317Size : node00_0317.size=512 := by
  change leaf0634.size+leaf0635.size=512
  rw [leaf0634Size,leaf0635Size]

def node00_0318 : RankTree := .node 256 leaf0636 leaf0637
theorem node00_0318Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0318 := ReverseTree.node leaf0636Reverse leaf0637Reverse
theorem node00_0318Scan : node00_0318.scanTree (State.two 10000473847511978988 10000473852882066724)=some (State.two 10000475326538424225 10000475326620108800) := scan_node leaf0636Scan leaf0637Scan
theorem node00_0318Size : node00_0318.size=512 := by
  change leaf0636.size+leaf0637.size=512
  rw [leaf0636Size,leaf0637Size]

def node00_0319 : RankTree := .node 256 leaf0638 leaf0639
theorem node00_0319Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0319 := ReverseTree.node leaf0638Reverse leaf0639Reverse
theorem node00_0319Scan : node00_0319.scanTree (State.two 10000475326538424225 10000475326620108800)=some (State.two 10000476817203119768 10000476819169008601) := scan_node leaf0638Scan leaf0639Scan
theorem node00_0319Size : node00_0319.size=512 := by
  change leaf0638.size+leaf0639.size=512
  rw [leaf0638Size,leaf0639Size]

end Erdos938Finite.Data
