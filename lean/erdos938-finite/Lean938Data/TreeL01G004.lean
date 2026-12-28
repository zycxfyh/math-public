import Lean938Data.TreeL00G008
import Lean938Data.TreeL00G009

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node01_0256 : RankTree := .node 512 node00_0512 node00_0513
theorem node01_0256Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0256 := ReverseTree.node node00_0512Reverse node00_0513Reverse
theorem node01_0256Scan : node01_0256.scanTree (State.two 10000763108534100872 10000763108843203125)=some (State.two 10000766075369476225 10000766077509012300) := scan_node node00_0512Scan node00_0513Scan
theorem node01_0256Size : node01_0256.size=1024 := by
  change node00_0512.size+node00_0513.size=1024
  rw [node00_0512Size,node00_0513Size]

def node01_0257 : RankTree := .node 512 node00_0514 node00_0515
theorem node01_0257Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0257 := ReverseTree.node node00_0514Reverse node00_0515Reverse
theorem node01_0257Scan : node01_0257.scanTree (State.two 10000766075369476225 10000766077509012300)=some (State.two 10000769060674152049 10000769065647363200) := scan_node node00_0514Scan node00_0515Scan
theorem node01_0257Size : node01_0257.size=1024 := by
  change node00_0514.size+node00_0515.size=1024
  rw [node00_0514Size,node00_0515Size]

def node01_0258 : RankTree := .node 512 node00_0516 node00_0517
theorem node01_0258Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0258 := ReverseTree.node node00_0516Reverse node00_0517Reverse
theorem node01_0258Scan : node01_0258.scanTree (State.two 10000769060674152049 10000769065647363200)=some (State.two 10000772028509373144 10000772033329674529) := scan_node node00_0516Scan node00_0517Scan
theorem node01_0258Size : node01_0258.size=1024 := by
  change node00_0516.size+node00_0517.size=1024
  rw [node00_0516Size,node00_0517Size]

def node01_0259 : RankTree := .node 512 node00_0518 node00_0519
theorem node01_0259Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0259 := ReverseTree.node node00_0518Reverse node00_0519Reverse
theorem node01_0259Scan : node01_0259.scanTree (State.two 10000772028509373144 10000772033329674529)=some (State.two 10000775018635239601 10000775022762399752) := scan_node node00_0518Scan node00_0519Scan
theorem node01_0259Size : node01_0259.size=1024 := by
  change node00_0518.size+node00_0519.size=1024
  rw [node00_0518Size,node00_0519Size]

def node01_0260 : RankTree := .node 512 node00_0520 node00_0521
theorem node01_0260Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0260 := ReverseTree.node node00_0520Reverse node00_0521Reverse
theorem node01_0260Scan : node01_0260.scanTree (State.two 10000775018635239601 10000775022762399752)=some (State.two 10000777974486723872 10000777974502174128) := scan_node node00_0520Scan node00_0521Scan
theorem node01_0260Size : node01_0260.size=1024 := by
  change node00_0520.size+node00_0521.size=1024
  rw [node00_0520Size,node00_0521Size]

def node01_0261 : RankTree := .node 512 node00_0522 node00_0523
theorem node01_0261Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0261 := ReverseTree.node node00_0522Reverse node00_0523Reverse
theorem node01_0261Scan : node01_0261.scanTree (State.two 10000777974486723872 10000777974502174128)=some (State.two 10000780944974090496 10000780947121258368) := scan_node node00_0522Scan node00_0523Scan
theorem node01_0261Size : node01_0261.size=1024 := by
  change node00_0522.size+node00_0523.size=1024
  rw [node00_0522Size,node00_0523Size]

def node01_0262 : RankTree := .node 512 node00_0524 node00_0525
theorem node01_0262Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0262 := ReverseTree.node node00_0524Reverse node00_0525Reverse
theorem node01_0262Scan : node01_0262.scanTree (State.two 10000780944974090496 10000780947121258368)=some (State.two 10000783931604413768 10000783936605788881) := scan_node node00_0524Scan node00_0525Scan
theorem node01_0262Size : node01_0262.size=1024 := by
  change node00_0524.size+node00_0525.size=1024
  rw [node00_0524Size,node00_0525Size]

def node01_0263 : RankTree := .node 512 node00_0526 node00_0527
theorem node01_0263Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0263 := ReverseTree.node node00_0526Reverse node00_0527Reverse
theorem node01_0263Scan : node01_0263.scanTree (State.two 10000783931604413768 10000783936605788881)=some (State.two 10000786925421087732 10000786927161414475) := scan_node node00_0526Scan node00_0527Scan
theorem node01_0263Size : node01_0263.size=1024 := by
  change node00_0526.size+node00_0527.size=1024
  rw [node00_0526Size,node00_0527Size]

def node01_0264 : RankTree := .node 512 node00_0528 node00_0529
theorem node01_0264Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0264 := ReverseTree.node node00_0528Reverse node00_0529Reverse
theorem node01_0264Scan : node01_0264.scanTree (State.two 10000786925421087732 10000786927161414475)=some (State.two 10000789934201260992 10000789937231715072) := scan_node node00_0528Scan node00_0529Scan
theorem node01_0264Size : node01_0264.size=1024 := by
  change node00_0528.size+node00_0529.size=1024
  rw [node00_0528Size,node00_0529Size]

def node01_0265 : RankTree := .node 512 node00_0530 node00_0531
theorem node01_0265Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0265 := ReverseTree.node node00_0530Reverse node00_0531Reverse
theorem node01_0265Scan : node01_0265.scanTree (State.two 10000789934201260992 10000789937231715072)=some (State.two 10000792872581575400 10000792873554732484) := scan_node node00_0530Scan node00_0531Scan
theorem node01_0265Size : node01_0265.size=1024 := by
  change node00_0530.size+node00_0531.size=1024
  rw [node00_0530Size,node00_0531Size]

def node01_0266 : RankTree := .node 512 node00_0532 node00_0533
theorem node01_0266Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0266 := ReverseTree.node node00_0532Reverse node00_0533Reverse
theorem node01_0266Scan : node01_0266.scanTree (State.two 10000792872581575400 10000792873554732484)=some (State.two 10000795881623627528 10000795884162636004) := scan_node node00_0532Scan node00_0533Scan
theorem node01_0266Size : node01_0266.size=1024 := by
  change node00_0532.size+node00_0533.size=1024
  rw [node00_0532Size,node00_0533Size]

def node01_0267 : RankTree := .node 512 node00_0534 node00_0535
theorem node01_0267Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0267 := ReverseTree.node node00_0534Reverse node00_0535Reverse
theorem node01_0267Scan : node01_0267.scanTree (State.two 10000795881623627528 10000795884162636004)=some (State.two 10000798844172529156 10000798844914969616) := scan_node node00_0534Scan node00_0535Scan
theorem node01_0267Size : node01_0267.size=1024 := by
  change node00_0534.size+node00_0535.size=1024
  rw [node00_0534Size,node00_0535Size]

def node01_0268 : RankTree := .node 512 node00_0536 node00_0537
theorem node01_0268Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0268 := ReverseTree.node node00_0536Reverse node00_0537Reverse
theorem node01_0268Scan : node01_0268.scanTree (State.two 10000798844172529156 10000798844914969616)=some (State.two 10000801867430949136 10000801873755758025) := scan_node node00_0536Scan node00_0537Scan
theorem node01_0268Size : node01_0268.size=1024 := by
  change node00_0536.size+node00_0537.size=1024
  rw [node00_0536Size,node00_0537Size]

def node01_0269 : RankTree := .node 512 node00_0538 node00_0539
theorem node01_0269Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0269 := ReverseTree.node node00_0538Reverse node00_0539Reverse
theorem node01_0269Scan : node01_0269.scanTree (State.two 10000801867430949136 10000801873755758025)=some (State.two 10000804846416157225 10000804852740967056) := scan_node node00_0538Scan node00_0539Scan
theorem node01_0269Size : node01_0269.size=1024 := by
  change node00_0538.size+node00_0539.size=1024
  rw [node00_0538Size,node00_0539Size]

def node01_0270 : RankTree := .node 512 node00_0540 node00_0541
theorem node01_0270Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0270 := ReverseTree.node node00_0540Reverse node00_0541Reverse
theorem node01_0270Scan : node01_0270.scanTree (State.two 10000804846416157225 10000804852740967056)=some (State.two 10000807806427376689 10000807812752187456) := scan_node node00_0540Scan node00_0541Scan
theorem node01_0270Size : node01_0270.size=1024 := by
  change node00_0540.size+node00_0541.size=1024
  rw [node00_0540Size,node00_0541Size]

def node01_0271 : RankTree := .node 512 node00_0542 node00_0543
theorem node01_0271Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0271 := ReverseTree.node node00_0542Reverse node00_0543Reverse
theorem node01_0271Scan : node01_0271.scanTree (State.two 10000807806427376689 10000807812752187456)=some (State.two 10000810783379146752 10000810784603462908) := scan_node node00_0542Scan node00_0543Scan
theorem node01_0271Size : node01_0271.size=1024 := by
  change node00_0542.size+node00_0543.size=1024
  rw [node00_0542Size,node00_0543Size]

def node01_0272 : RankTree := .node 512 node00_0544 node00_0545
theorem node01_0272Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0272 := ReverseTree.node node00_0544Reverse node00_0545Reverse
theorem node01_0272Scan : node01_0272.scanTree (State.two 10000810783379146752 10000810784603462908)=some (State.two 10000813783374443584 10000813788776563200) := scan_node node00_0544Scan node00_0545Scan
theorem node01_0272Size : node01_0272.size=1024 := by
  change node00_0544.size+node00_0545.size=1024
  rw [node00_0544Size,node00_0545Size]

def node01_0273 : RankTree := .node 512 node00_0546 node00_0547
theorem node01_0273Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0273 := ReverseTree.node node00_0546Reverse node00_0547Reverse
theorem node01_0273Scan : node01_0273.scanTree (State.two 10000813783374443584 10000813788776563200)=some (State.two 10000816758599110927 10000816762159146125) := scan_node node00_0546Scan node00_0547Scan
theorem node01_0273Size : node01_0273.size=1024 := by
  change node00_0546.size+node00_0547.size=1024
  rw [node00_0546Size,node00_0547Size]

def node01_0274 : RankTree := .node 512 node00_0548 node00_0549
theorem node01_0274Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0274 := ReverseTree.node node00_0548Reverse node00_0549Reverse
theorem node01_0274Scan : node01_0274.scanTree (State.two 10000816758599110927 10000816762159146125)=some (State.two 10000819781620677900 10000819781683473800) := scan_node node00_0548Scan node00_0549Scan
theorem node01_0274Size : node01_0274.size=1024 := by
  change node00_0548.size+node00_0549.size=1024
  rw [node00_0548Size,node00_0549Size]

def node01_0275 : RankTree := .node 512 node00_0550 node00_0551
theorem node01_0275Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0275 := ReverseTree.node node00_0550Reverse node00_0551Reverse
theorem node01_0275Scan : node01_0275.scanTree (State.two 10000819781620677900 10000819781683473800)=some (State.two 10000822745635985025 10000822751303682888) := scan_node node00_0550Scan node00_0551Scan
theorem node01_0275Size : node01_0275.size=1024 := by
  change node00_0550.size+node00_0551.size=1024
  rw [node00_0550Size,node00_0551Size]

def node01_0276 : RankTree := .node 512 node00_0552 node00_0553
theorem node01_0276Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0276 := ReverseTree.node node00_0552Reverse node00_0553Reverse
theorem node01_0276Scan : node01_0276.scanTree (State.two 10000822745635985025 10000822751303682888)=some (State.two 10000825718299486225 10000825720924332872) := scan_node node00_0552Scan node00_0553Scan
theorem node01_0276Size : node01_0276.size=1024 := by
  change node00_0552.size+node00_0553.size=1024
  rw [node00_0552Size,node00_0553Size]

def node01_0277 : RankTree := .node 512 node00_0554 node00_0555
theorem node01_0277Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0277 := ReverseTree.node node00_0554Reverse node00_0555Reverse
theorem node01_0277Scan : node01_0277.scanTree (State.two 10000825718299486225 10000825720924332872)=some (State.two 10000828684638611856 10000828684693275075) := scan_node node00_0554Scan node00_0555Scan
theorem node01_0277Size : node01_0277.size=1024 := by
  change node00_0554.size+node00_0555.size=1024
  rw [node00_0554Size,node00_0555Size]

def node01_0278 : RankTree := .node 512 node00_0556 node00_0557
theorem node01_0278Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0278 := ReverseTree.node node00_0556Reverse node00_0557Reverse
theorem node01_0278Scan : node01_0278.scanTree (State.two 10000828684638611856 10000828684693275075)=some (State.two 10000831650978177409 10000831657302995716) := scan_node node00_0556Scan node00_0557Scan
theorem node01_0278Size : node01_0278.size=1024 := by
  change node00_0556.size+node00_0557.size=1024
  rw [node00_0556Size,node00_0557Size]

def node01_0279 : RankTree := .node 512 node00_0558 node00_0559
theorem node01_0279Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0279 := ReverseTree.node node00_0558Reverse node00_0559Reverse
theorem node01_0279Scan : node01_0279.scanTree (State.two 10000831650978177409 10000831657302995716)=some (State.two 10000834656326771816 10000834658320935375) := scan_node node00_0558Scan node00_0559Scan
theorem node01_0279Size : node01_0279.size=1024 := by
  change node00_0558.size+node00_0559.size=1024
  rw [node00_0558Size,node00_0559Size]

def node01_0280 : RankTree := .node 512 node00_0560 node00_0561
theorem node01_0280Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0280 := ReverseTree.node node00_0560Reverse node00_0561Reverse
theorem node01_0280Scan : node01_0280.scanTree (State.two 10000834656326771816 10000834658320935375)=some (State.two 10000837640582010000 10000837646906830201) := scan_node node00_0560Scan node00_0561Scan
theorem node01_0280Size : node01_0280.size=1024 := by
  change node00_0560.size+node00_0561.size=1024
  rw [node00_0560Size,node00_0561Size]

def node01_0281 : RankTree := .node 512 node00_0562 node00_0563
theorem node01_0281Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0281 := ReverseTree.node node00_0562Reverse node00_0563Reverse
theorem node01_0281Scan : node01_0281.scanTree (State.two 10000837640582010000 10000837646906830201)=some (State.two 10000840629555984600 10000840632222188329) := scan_node node00_0562Scan node00_0563Scan
theorem node01_0281Size : node01_0281.size=1024 := by
  change node00_0562.size+node00_0563.size=1024
  rw [node00_0562Size,node00_0563Size]

def node01_0282 : RankTree := .node 512 node00_0564 node00_0565
theorem node01_0282Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0282 := ReverseTree.node node00_0564Reverse node00_0565Reverse
theorem node01_0282Scan : node01_0282.scanTree (State.two 10000840629555984600 10000840632222188329)=some (State.two 10000843617791524000 10000843623862814116) := scan_node node00_0564Scan node00_0565Scan
theorem node01_0282Size : node01_0282.size=1024 := by
  change node00_0564.size+node00_0565.size=1024
  rw [node00_0564Size,node00_0565Size]

def node01_0283 : RankTree := .node 512 node00_0566 node00_0567
theorem node01_0283Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0283 := ReverseTree.node node00_0566Reverse node00_0567Reverse
theorem node01_0283Scan : node01_0283.scanTree (State.two 10000843617791524000 10000843623862814116)=some (State.two 10000846595971018800 10000846596529418256) := scan_node node00_0566Scan node00_0567Scan
theorem node01_0283Size : node01_0283.size=1024 := by
  change node00_0566.size+node00_0567.size=1024
  rw [node00_0566Size,node00_0567Size]

def node01_0284 : RankTree := .node 512 node00_0568 node00_0569
theorem node01_0284Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0284 := ReverseTree.node node00_0568Reverse node00_0569Reverse
theorem node01_0284Scan : node01_0284.scanTree (State.two 10000846595971018800 10000846596529418256)=some (State.two 10000849600820584081 10000849602944504101) := scan_node node00_0568Scan node00_0569Scan
theorem node01_0284Size : node01_0284.size=1024 := by
  change node00_0568.size+node00_0569.size=1024
  rw [node00_0568Size,node00_0569Size]

def node01_0285 : RankTree := .node 512 node00_0570 node00_0571
theorem node01_0285Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0285 := ReverseTree.node node00_0570Reverse node00_0571Reverse
theorem node01_0285Scan : node01_0285.scanTree (State.two 10000849600820584081 10000849602944504101)=some (State.two 10000852547778904064 10000852548188776849) := scan_node node00_0570Scan node00_0571Scan
theorem node01_0285Size : node01_0285.size=1024 := by
  change node00_0570.size+node00_0571.size=1024
  rw [node00_0570Size,node00_0571Size]

def node01_0286 : RankTree := .node 512 node00_0572 node00_0573
theorem node01_0286Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0286 := ReverseTree.node node00_0572Reverse node00_0573Reverse
theorem node01_0286Scan : node01_0286.scanTree (State.two 10000852547778904064 10000852548188776849)=some (State.two 10000855533506359041 10000855535183525808) := scan_node node00_0572Scan node00_0573Scan
theorem node01_0286Size : node01_0286.size=1024 := by
  change node00_0572.size+node00_0573.size=1024
  rw [node00_0572Size,node00_0573Size]

def node01_0287 : RankTree := .node 512 node00_0574 node00_0575
theorem node01_0287Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0287 := ReverseTree.node node00_0574Reverse node00_0575Reverse
theorem node01_0287Scan : node01_0287.scanTree (State.two 10000855533506359041 10000855535183525808)=some (State.two 10000858529895074888 10000858531474040409) := scan_node node00_0574Scan node00_0575Scan
theorem node01_0287Size : node01_0287.size=1024 := by
  change node00_0574.size+node00_0575.size=1024
  rw [node00_0574Size,node00_0575Size]

def node01_0288 : RankTree := .node 512 node00_0576 node00_0577
theorem node01_0288Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0288 := ReverseTree.node node00_0576Reverse node00_0577Reverse
theorem node01_0288Scan : node01_0288.scanTree (State.two 10000858529895074888 10000858531474040409)=some (State.two 10000861542091826641 10000861544556021600) := scan_node node00_0576Scan node00_0577Scan
theorem node01_0288Size : node01_0288.size=1024 := by
  change node00_0576.size+node00_0577.size=1024
  rw [node00_0576Size,node00_0577Size]

def node01_0289 : RankTree := .node 512 node00_0578 node00_0579
theorem node01_0289Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0289 := ReverseTree.node node00_0578Reverse node00_0579Reverse
theorem node01_0289Scan : node01_0289.scanTree (State.two 10000861542091826641 10000861544556021600)=some (State.two 10000864509136986908 10000864514761093801) := scan_node node00_0578Scan node00_0579Scan
theorem node01_0289Size : node01_0289.size=1024 := by
  change node00_0578.size+node00_0579.size=1024
  rw [node00_0578Size,node00_0579Size]

def node01_0290 : RankTree := .node 512 node00_0580 node00_0581
theorem node01_0290Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0290 := ReverseTree.node node00_0580Reverse node00_0581Reverse
theorem node01_0290Scan : node01_0290.scanTree (State.two 10000864509136986908 10000864514761093801)=some (State.two 10000867465094676075 10000867468456313856) := scan_node node00_0580Scan node00_0581Scan
theorem node01_0290Size : node01_0290.size=1024 := by
  change node00_0580.size+node00_0581.size=1024
  rw [node00_0580Size,node00_0581Size]

def node01_0291 : RankTree := .node 512 node00_0582 node00_0583
theorem node01_0291Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0291 := ReverseTree.node node00_0582Reverse node00_0583Reverse
theorem node01_0291Scan : node01_0291.scanTree (State.two 10000867465094676075 10000867468456313856)=some (State.two 10000870453776122944 10000870455789771372) := scan_node node00_0582Scan node00_0583Scan
theorem node01_0291Size : node01_0291.size=1024 := by
  change node00_0582.size+node00_0583.size=1024
  rw [node00_0582Size,node00_0583Size]

def node01_0292 : RankTree := .node 512 node00_0584 node00_0585
theorem node01_0292Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0292 := ReverseTree.node node00_0584Reverse node00_0585Reverse
theorem node01_0292Scan : node01_0292.scanTree (State.two 10000870453776122944 10000870455789771372)=some (State.two 10000873449586593800 10000873451746040644) := scan_node node00_0584Scan node00_0585Scan
theorem node01_0292Size : node01_0292.size=1024 := by
  change node00_0584.size+node00_0585.size=1024
  rw [node00_0584Size,node00_0585Size]

def node01_0293 : RankTree := .node 512 node00_0586 node00_0587
theorem node01_0293Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0293 := ReverseTree.node node00_0586Reverse node00_0587Reverse
theorem node01_0293Scan : node01_0293.scanTree (State.two 10000873449586593800 10000873451746040644)=some (State.two 10000876424417077824 10000876425231777012) := scan_node node00_0586Scan node00_0587Scan
theorem node01_0293Size : node01_0293.size=1024 := by
  change node00_0586.size+node00_0587.size=1024
  rw [node00_0586Size,node00_0587Size]

def node01_0294 : RankTree := .node 512 node00_0588 node00_0589
theorem node01_0294Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0294 := ReverseTree.node node00_0588Reverse node00_0589Reverse
theorem node01_0294Scan : node01_0294.scanTree (State.two 10000876424417077824 10000876425231777012)=some (State.two 10000879414476525125 10000879416063057025) := scan_node node00_0588Scan node00_0589Scan
theorem node01_0294Size : node01_0294.size=1024 := by
  change node00_0588.size+node00_0589.size=1024
  rw [node00_0588Size,node00_0589Size]

def node01_0295 : RankTree := .node 512 node00_0590 node00_0591
theorem node01_0295Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0295 := ReverseTree.node node00_0590Reverse node00_0591Reverse
theorem node01_0295Scan : node01_0295.scanTree (State.two 10000879414476525125 10000879416063057025)=some (State.two 10000882366622227296 10000882369009015096) := scan_node node00_0590Scan node00_0591Scan
theorem node01_0295Size : node01_0295.size=1024 := by
  change node00_0590.size+node00_0591.size=1024
  rw [node00_0590Size,node00_0591Size]

def node01_0296 : RankTree := .node 512 node00_0592 node00_0593
theorem node01_0296Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0296 := ReverseTree.node node00_0592Reverse node00_0593Reverse
theorem node01_0296Scan : node01_0296.scanTree (State.two 10000882366622227296 10000882369009015096)=some (State.two 10000885361407346025 10000885363880618888) := scan_node node00_0592Scan node00_0593Scan
theorem node01_0296Size : node01_0296.size=1024 := by
  change node00_0592.size+node00_0593.size=1024
  rw [node00_0592Size,node00_0593Size]

def node01_0297 : RankTree := .node 512 node00_0594 node00_0595
theorem node01_0297Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0297 := ReverseTree.node node00_0594Reverse node00_0595Reverse
theorem node01_0297Scan : node01_0297.scanTree (State.two 10000885361407346025 10000885363880618888)=some (State.two 10000888329548454912 10000888333510564872) := scan_node node00_0594Scan node00_0595Scan
theorem node01_0297Size : node01_0297.size=1024 := by
  change node00_0594.size+node00_0595.size=1024
  rw [node00_0594Size,node00_0595Size]

def node01_0298 : RankTree := .node 512 node00_0596 node00_0597
theorem node01_0298Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0298 := ReverseTree.node node00_0596Reverse node00_0597Reverse
theorem node01_0298Scan : node01_0298.scanTree (State.two 10000888329548454912 10000888333510564872)=some (State.two 10000891321030292768 10000891324938323187) := scan_node node00_0596Scan node00_0597Scan
theorem node01_0298Size : node01_0298.size=1024 := by
  change node00_0596.size+node00_0597.size=1024
  rw [node00_0596Size,node00_0597Size]

def node01_0299 : RankTree := .node 512 node00_0598 node00_0599
theorem node01_0299Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0299 := ReverseTree.node node00_0598Reverse node00_0599Reverse
theorem node01_0299Scan : node01_0299.scanTree (State.two 10000891321030292768 10000891324938323187)=some (State.two 10000894290661123200 10000894292076769249) := scan_node node00_0598Scan node00_0599Scan
theorem node01_0299Size : node01_0299.size=1024 := by
  change node00_0598.size+node00_0599.size=1024
  rw [node00_0598Size,node00_0599Size]

def node01_0300 : RankTree := .node 512 node00_0600 node00_0601
theorem node01_0300Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0300 := ReverseTree.node node00_0600Reverse node00_0601Reverse
theorem node01_0300Scan : node01_0300.scanTree (State.two 10000894290661123200 10000894292076769249)=some (State.two 10000897252101225625 10000897258426064676) := scan_node node00_0600Scan node00_0601Scan
theorem node01_0300Size : node01_0300.size=1024 := by
  change node00_0600.size+node00_0601.size=1024
  rw [node00_0600Size,node00_0601Size]

def node01_0301 : RankTree := .node 512 node00_0602 node00_0603
theorem node01_0301Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0301 := ReverseTree.node node00_0602Reverse node00_0603Reverse
theorem node01_0301Scan : node01_0301.scanTree (State.two 10000897252101225625 10000897258426064676)=some (State.two 10000900229243734800 10000900229924106752) := scan_node node00_0602Scan node00_0603Scan
theorem node01_0301Size : node01_0301.size=1024 := by
  change node00_0602.size+node00_0603.size=1024
  rw [node00_0602Size,node00_0603Size]

def node01_0302 : RankTree := .node 512 node00_0604 node00_0605
theorem node01_0302Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0302 := ReverseTree.node node00_0604Reverse node00_0605Reverse
theorem node01_0302Scan : node01_0302.scanTree (State.two 10000900229243734800 10000900229924106752)=some (State.two 10000903197450816225 10000903199556259872) := scan_node node00_0604Scan node00_0605Scan
theorem node01_0302Size : node01_0302.size=1024 := by
  change node00_0604.size+node00_0605.size=1024
  rw [node00_0604Size,node00_0605Size]

def node01_0303 : RankTree := .node 512 node00_0606 node00_0607
theorem node01_0303Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0303 := ReverseTree.node node00_0606Reverse node00_0607Reverse
theorem node01_0303Scan : node01_0303.scanTree (State.two 10000903197450816225 10000903199556259872)=some (State.two 10000906189100799844 10000906195425641721) := scan_node node00_0606Scan node00_0607Scan
theorem node01_0303Size : node01_0303.size=1024 := by
  change node00_0606.size+node00_0607.size=1024
  rw [node00_0606Size,node00_0607Size]

def node01_0304 : RankTree := .node 512 node00_0608 node00_0609
theorem node01_0304Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0304 := ReverseTree.node node00_0608Reverse node00_0609Reverse
theorem node01_0304Scan : node01_0304.scanTree (State.two 10000906189100799844 10000906195425641721)=some (State.two 10000909193400916569 10000909199725759396) := scan_node node00_0608Scan node00_0609Scan
theorem node01_0304Size : node01_0304.size=1024 := by
  change node00_0608.size+node00_0609.size=1024
  rw [node00_0608Size,node00_0609Size]

def node01_0305 : RankTree := .node 512 node00_0610 node00_0611
theorem node01_0305Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0305 := ReverseTree.node node00_0610Reverse node00_0611Reverse
theorem node01_0305Scan : node01_0305.scanTree (State.two 10000909193400916569 10000909199725759396)=some (State.two 10000912172402109456 10000912178726953225) := scan_node node00_0610Scan node00_0611Scan
theorem node01_0305Size : node01_0305.size=1024 := by
  change node00_0610.size+node00_0611.size=1024
  rw [node00_0610Size,node00_0611Size]

def node01_0306 : RankTree := .node 512 node00_0612 node00_0613
theorem node01_0306Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0306 := ReverseTree.node node00_0612Reverse node00_0613Reverse
theorem node01_0306Scan : node01_0306.scanTree (State.two 10000912172402109456 10000912178726953225)=some (State.two 10000915145078901316 10000915146008916327) := scan_node node00_0612Scan node00_0613Scan
theorem node01_0306Size : node01_0306.size=1024 := by
  change node00_0612.size+node00_0613.size=1024
  rw [node00_0612Size,node00_0613Size]

def node01_0307 : RankTree := .node 512 node00_0614 node00_0615
theorem node01_0307Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0307 := ReverseTree.node node00_0614Reverse node00_0615Reverse
theorem node01_0307Scan : node01_0307.scanTree (State.two 10000915145078901316 10000915146008916327)=some (State.two 10000918079807061124 10000918080256386096) := scan_node node00_0614Scan node00_0615Scan
theorem node01_0307Size : node01_0307.size=1024 := by
  change node00_0614.size+node00_0615.size=1024
  rw [node00_0614Size,node00_0615Size]

def node01_0308 : RankTree := .node 512 node00_0616 node00_0617
theorem node01_0308Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0308 := ReverseTree.node node00_0616Reverse node00_0617Reverse
theorem node01_0308Scan : node01_0308.scanTree (State.two 10000918079807061124 10000918080256386096)=some (State.two 10000921071026540232 10000921071459270681) := scan_node node00_0616Scan node00_0617Scan
theorem node01_0308Size : node01_0308.size=1024 := by
  change node00_0616.size+node00_0617.size=1024
  rw [node00_0616Size,node00_0617Size]

def node01_0309 : RankTree := .node 512 node00_0618 node00_0619
theorem node01_0309Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0309 := ReverseTree.node node00_0618Reverse node00_0619Reverse
theorem node01_0309Scan : node01_0309.scanTree (State.two 10000921071026540232 10000921071459270681)=some (State.two 10000924088823635056 10000924091188721388) := scan_node node00_0618Scan node00_0619Scan
theorem node01_0309Size : node01_0309.size=1024 := by
  change node00_0618.size+node00_0619.size=1024
  rw [node00_0618Size,node00_0619Size]

def node01_0310 : RankTree := .node 512 node00_0620 node00_0621
theorem node01_0310Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0310 := ReverseTree.node node00_0620Reverse node00_0621Reverse
theorem node01_0310Scan : node01_0310.scanTree (State.two 10000924088823635056 10000924091188721388)=some (State.two 10000927067414729121 10000927073739577600) := scan_node node00_0620Scan node00_0621Scan
theorem node01_0310Size : node01_0310.size=1024 := by
  change node00_0620.size+node00_0621.size=1024
  rw [node00_0620Size,node00_0621Size]

def node01_0311 : RankTree := .node 512 node00_0622 node00_0623
theorem node01_0311Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0311 := ReverseTree.node node00_0622Reverse node00_0623Reverse
theorem node01_0311Scan : node01_0311.scanTree (State.two 10000927067414729121 10000927073739577600)=some (State.two 10000930030579735408 10000930033601731872) := scan_node node00_0622Scan node00_0623Scan
theorem node01_0311Size : node01_0311.size=1024 := by
  change node00_0622.size+node00_0623.size=1024
  rw [node00_0622Size,node00_0623Size]

def node01_0312 : RankTree := .node 512 node00_0624 node00_0625
theorem node01_0312Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0312 := ReverseTree.node node00_0624Reverse node00_0625Reverse
theorem node01_0312Scan : node01_0312.scanTree (State.two 10000930030579735408 10000930033601731872)=some (State.two 10000933030435862700 10000933031747733124) := scan_node node00_0624Scan node00_0625Scan
theorem node01_0312Size : node01_0312.size=1024 := by
  change node00_0624.size+node00_0625.size=1024
  rw [node00_0624Size,node00_0625Size]

def node01_0313 : RankTree := .node 512 node00_0626 node00_0627
theorem node01_0313Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0313 := ReverseTree.node node00_0626Reverse node00_0627Reverse
theorem node01_0313Scan : node01_0313.scanTree (State.two 10000933030435862700 10000933031747733124)=some (State.two 10000936021140761427 10000936021902400000) := scan_node node00_0626Scan node00_0627Scan
theorem node01_0313Size : node01_0313.size=1024 := by
  change node00_0626.size+node00_0627.size=1024
  rw [node00_0626Size,node00_0627Size]

def node01_0314 : RankTree := .node 512 node00_0628 node00_0629
theorem node01_0314Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0314 := ReverseTree.node node00_0628Reverse node00_0629Reverse
theorem node01_0314Scan : node01_0314.scanTree (State.two 10000936021140761427 10000936021902400000)=some (State.two 10000938960402172232 10000938964458254400) := scan_node node00_0628Scan node00_0629Scan
theorem node01_0314Size : node01_0314.size=1024 := by
  change node00_0628.size+node00_0629.size=1024
  rw [node00_0628Size,node00_0629Size]

def node01_0315 : RankTree := .node 512 node00_0630 node00_0631
theorem node01_0315Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0315 := ReverseTree.node node00_0630Reverse node00_0631Reverse
theorem node01_0315Scan : node01_0315.scanTree (State.two 10000938960402172232 10000938964458254400)=some (State.two 10000941949788734464 10000941950736768375) := scan_node node00_0630Scan node00_0631Scan
theorem node01_0315Size : node01_0315.size=1024 := by
  change node00_0630.size+node00_0631.size=1024
  rw [node00_0630Size,node00_0631Size]

def node01_0316 : RankTree := .node 512 node00_0632 node00_0633
theorem node01_0316Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0316 := ReverseTree.node node00_0632Reverse node00_0633Reverse
theorem node01_0316Scan : node01_0316.scanTree (State.two 10000941949788734464 10000941950736768375)=some (State.two 10000944928794805969 10000944935119660096) := scan_node node00_0632Scan node00_0633Scan
theorem node01_0316Size : node01_0316.size=1024 := by
  change node00_0632.size+node00_0633.size=1024
  rw [node00_0632Size,node00_0633Size]

def node01_0317 : RankTree := .node 512 node00_0634 node00_0635
theorem node01_0317Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0317 := ReverseTree.node node00_0634Reverse node00_0635Reverse
theorem node01_0317Scan : node01_0317.scanTree (State.two 10000944928794805969 10000944935119660096)=some (State.two 10000947900498851736 10000947901476466089) := scan_node node00_0634Scan node00_0635Scan
theorem node01_0317Size : node01_0317.size=1024 := by
  change node00_0634.size+node00_0635.size=1024
  rw [node00_0634Size,node00_0635Size]

def node01_0318 : RankTree := .node 512 node00_0636 node00_0637
theorem node01_0318Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0318 := ReverseTree.node node00_0636Reverse node00_0637Reverse
theorem node01_0318Scan : node01_0318.scanTree (State.two 10000947900498851736 10000947901476466089)=some (State.two 10000950908942130732 10000950910514008200) := scan_node node00_0636Scan node00_0637Scan
theorem node01_0318Size : node01_0318.size=1024 := by
  change node00_0636.size+node00_0637.size=1024
  rw [node00_0636Size,node00_0637Size]

def node01_0319 : RankTree := .node 512 node00_0638 node00_0639
theorem node01_0319Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0319 := ReverseTree.node node00_0638Reverse node00_0639Reverse
theorem node01_0319Scan : node01_0319.scanTree (State.two 10000950908942130732 10000950910514008200)=some (State.two 10000953922191430464 10000953922710131275) := scan_node node00_0638Scan node00_0639Scan
theorem node01_0319Size : node01_0319.size=1024 := by
  change node00_0638.size+node00_0639.size=1024
  rw [node00_0638Size,node00_0639Size]

end Erdos938Finite.Data
