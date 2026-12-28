import Lean938Data.TreeL00G006
import Lean938Data.TreeL00G007

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node01_0192 : RankTree := .node 512 node00_0384 node00_0385
theorem node01_0192Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0192 := ReverseTree.node node00_0384Reverse node00_0385Reverse
theorem node01_0192Scan : node01_0192.scanTree (State.two 10000572306856204500 10000572308693959212)=some (State.two 10000575326206580000 10000575326709127876) := scan_node node00_0384Scan node00_0385Scan
theorem node01_0192Size : node01_0192.size=1024 := by
  change node00_0384.size+node00_0385.size=1024
  rw [node00_0384Size,node00_0385Size]

def node01_0193 : RankTree := .node 512 node00_0386 node00_0387
theorem node01_0193Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0193 := ReverseTree.node node00_0386Reverse node00_0387Reverse
theorem node01_0193Scan : node01_0193.scanTree (State.two 10000575326206580000 10000575326709127876)=some (State.two 10000578313679555912 10000578315010455171) := scan_node node00_0386Scan node00_0387Scan
theorem node01_0193Size : node01_0193.size=1024 := by
  change node00_0386.size+node00_0387.size=1024
  rw [node00_0386Size,node00_0387Size]

def node01_0194 : RankTree := .node 512 node00_0388 node00_0389
theorem node01_0194Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0194 := ReverseTree.node node00_0388Reverse node00_0389Reverse
theorem node01_0194Scan : node01_0194.scanTree (State.two 10000578313679555912 10000578315010455171)=some (State.two 10000581297261984900 10000581301152978048) := scan_node node00_0388Scan node00_0389Scan
theorem node01_0194Size : node01_0194.size=1024 := by
  change node00_0388.size+node00_0389.size=1024
  rw [node00_0388Size,node00_0389Size]

def node01_0195 : RankTree := .node 512 node00_0390 node00_0391
theorem node01_0195Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0195 := ReverseTree.node node00_0390Reverse node00_0391Reverse
theorem node01_0195Scan : node01_0195.scanTree (State.two 10000581297261984900 10000581301152978048)=some (State.two 10000584257306328125 10000584259910365464) := scan_node node00_0390Scan node00_0391Scan
theorem node01_0195Size : node01_0195.size=1024 := by
  change node00_0390.size+node00_0391.size=1024
  rw [node00_0390Size,node00_0391Size]

def node01_0196 : RankTree := .node 512 node00_0392 node00_0393
theorem node01_0196Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0196 := ReverseTree.node node00_0392Reverse node00_0393Reverse
theorem node01_0196Scan : node01_0196.scanTree (State.two 10000584257306328125 10000584259910365464)=some (State.two 10000587236192919081 10000587239646194368) := scan_node node00_0392Scan node00_0393Scan
theorem node01_0196Size : node01_0196.size=1024 := by
  change node00_0392.size+node00_0393.size=1024
  rw [node00_0392Size,node00_0393Size]

def node01_0197 : RankTree := .node 512 node00_0394 node00_0395
theorem node01_0197Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0197 := ReverseTree.node node00_0394Reverse node00_0395Reverse
theorem node01_0197Scan : node01_0197.scanTree (State.two 10000587236192919081 10000587239646194368)=some (State.two 10000590227797778312 10000590234120386289) := scan_node node00_0394Scan node00_0395Scan
theorem node01_0197Size : node01_0197.size=1024 := by
  change node00_0394.size+node00_0395.size=1024
  rw [node00_0394Size,node00_0395Size]

def node01_0198 : RankTree := .node 512 node00_0396 node00_0397
theorem node01_0198Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0198 := ReverseTree.node node00_0396Reverse node00_0397Reverse
theorem node01_0198Scan : node01_0198.scanTree (State.two 10000590227797778312 10000590234120386289)=some (State.two 10000593233162054408 10000593237826800500) := scan_node node00_0396Scan node00_0397Scan
theorem node01_0198Size : node01_0198.size=1024 := by
  change node00_0396.size+node00_0397.size=1024
  rw [node00_0396Size,node00_0397Size]

def node01_0199 : RankTree := .node 512 node00_0398 node00_0399
theorem node01_0199Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0199 := ReverseTree.node node00_0398Reverse node00_0399Reverse
theorem node01_0199Scan : node01_0199.scanTree (State.two 10000593233162054408 10000593237826800500)=some (State.two 10000596208085693056 10000596208886361000) := scan_node node00_0398Scan node00_0399Scan
theorem node01_0199Size : node01_0199.size=1024 := by
  change node00_0398.size+node00_0399.size=1024
  rw [node00_0398Size,node00_0399Size]

def node01_0200 : RankTree := .node 512 node00_0400 node00_0401
theorem node01_0200Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0200 := ReverseTree.node node00_0400Reverse node00_0401Reverse
theorem node01_0200Scan : node01_0200.scanTree (State.two 10000596208085693056 10000596208886361000)=some (State.two 10000599189957015201 10000599190224722048) := scan_node node00_0400Scan node00_0401Scan
theorem node01_0200Size : node01_0200.size=1024 := by
  change node00_0400.size+node00_0401.size=1024
  rw [node00_0400Size,node00_0401Size]

def node01_0201 : RankTree := .node 512 node00_0402 node00_0403
theorem node01_0201Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0201 := ReverseTree.node node00_0402Reverse node00_0403Reverse
theorem node01_0201Scan : node01_0201.scanTree (State.two 10000599189957015201 10000599190224722048)=some (State.two 10000602164423598175 10000602167025610744) := scan_node node00_0402Scan node00_0403Scan
theorem node01_0201Size : node01_0201.size=1024 := by
  change node00_0402.size+node00_0403.size=1024
  rw [node00_0402Size,node00_0403Size]

def node01_0202 : RankTree := .node 512 node00_0404 node00_0405
theorem node01_0202Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0202 := ReverseTree.node node00_0404Reverse node00_0405Reverse
theorem node01_0202Scan : node01_0202.scanTree (State.two 10000602164423598175 10000602167025610744)=some (State.two 10000605107286099648 10000605109919022225) := scan_node node00_0404Scan node00_0405Scan
theorem node01_0202Size : node01_0202.size=1024 := by
  change node00_0404.size+node00_0405.size=1024
  rw [node00_0404Size,node00_0405Size]

def node01_0203 : RankTree := .node 512 node00_0406 node00_0407
theorem node01_0203Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0203 := ReverseTree.node node00_0406Reverse node00_0407Reverse
theorem node01_0203Scan : node01_0203.scanTree (State.two 10000605107286099648 10000605109919022225)=some (State.two 10000608088874925636 10000608095199673249) := scan_node node00_0406Scan node00_0407Scan
theorem node01_0203Size : node01_0203.size=1024 := by
  change node00_0406.size+node00_0407.size=1024
  rw [node00_0406Size,node00_0407Size]

def node01_0204 : RankTree := .node 512 node00_0408 node00_0409
theorem node01_0204Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0204 := ReverseTree.node node00_0408Reverse node00_0409Reverse
theorem node01_0204Scan : node01_0204.scanTree (State.two 10000608088874925636 10000608095199673249)=some (State.two 10000611086466289608 10000611086805518400) := scan_node node00_0408Scan node00_0409Scan
theorem node01_0204Size : node01_0204.size=1024 := by
  change node00_0408.size+node00_0409.size=1024
  rw [node00_0408Size,node00_0409Size]

def node01_0205 : RankTree := .node 512 node00_0410 node00_0411
theorem node01_0205Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0205 := ReverseTree.node node00_0410Reverse node00_0411Reverse
theorem node01_0205Scan : node01_0205.scanTree (State.two 10000611086466289608 10000611086805518400)=some (State.two 10000614038166420768 10000614040463314009) := scan_node node00_0410Scan node00_0411Scan
theorem node01_0205Size : node01_0205.size=1024 := by
  change node00_0410.size+node00_0411.size=1024
  rw [node00_0410Size,node00_0411Size]

def node01_0206 : RankTree := .node 512 node00_0412 node00_0413
theorem node01_0206Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0206 := ReverseTree.node node00_0412Reverse node00_0413Reverse
theorem node01_0206Scan : node01_0206.scanTree (State.two 10000614038166420768 10000614040463314009)=some (State.two 10000617012603544912 10000617013095797089) := scan_node node00_0412Scan node00_0413Scan
theorem node01_0206Size : node01_0206.size=1024 := by
  change node00_0412.size+node00_0413.size=1024
  rw [node00_0412Size,node00_0413Size]

def node01_0207 : RankTree := .node 512 node00_0414 node00_0415
theorem node01_0207Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0207 := ReverseTree.node node00_0414Reverse node00_0415Reverse
theorem node01_0207Scan : node01_0207.scanTree (State.two 10000617012603544912 10000617013095797089)=some (State.two 10000619947780213761 10000619954104965124) := scan_node node00_0414Scan node00_0415Scan
theorem node01_0207Size : node01_0207.size=1024 := by
  change node00_0414.size+node00_0415.size=1024
  rw [node00_0414Size,node00_0415Size]

def node01_0208 : RankTree := .node 512 node00_0416 node00_0417
theorem node01_0208Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0208 := ReverseTree.node node00_0416Reverse node00_0417Reverse
theorem node01_0208Scan : node01_0208.scanTree (State.two 10000619947780213761 10000619954104965124)=some (State.two 10000622994553683973 10000622996310602569) := scan_node node00_0416Scan node00_0417Scan
theorem node01_0208Size : node01_0208.size=1024 := by
  change node00_0416.size+node00_0417.size=1024
  rw [node00_0416Size,node00_0417Size]

def node01_0209 : RankTree := .node 512 node00_0418 node00_0419
theorem node01_0209Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0209 := ReverseTree.node node00_0418Reverse node00_0419Reverse
theorem node01_0209Scan : node01_0209.scanTree (State.two 10000622994553683973 10000622996310602569)=some (State.two 10000625996441644416 10000626000568183044) := scan_node node00_0418Scan node00_0419Scan
theorem node01_0209Size : node01_0209.size=1024 := by
  change node00_0418.size+node00_0419.size=1024
  rw [node00_0418Size,node00_0419Size]

def node01_0210 : RankTree := .node 512 node00_0420 node00_0421
theorem node01_0210Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0210 := ReverseTree.node node00_0420Reverse node00_0421Reverse
theorem node01_0210Scan : node01_0210.scanTree (State.two 10000625996441644416 10000626000568183044)=some (State.two 10000628992176706321 10000628993453780000) := scan_node node00_0420Scan node00_0421Scan
theorem node01_0210Size : node01_0210.size=1024 := by
  change node00_0420.size+node00_0421.size=1024
  rw [node00_0420Size,node00_0421Size]

def node01_0211 : RankTree := .node 512 node00_0422 node00_0423
theorem node01_0211Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0211 := ReverseTree.node node00_0422Reverse node00_0423Reverse
theorem node01_0211Scan : node01_0211.scanTree (State.two 10000628992176706321 10000628993453780000)=some (State.two 10000631988465312500 10000631990110432225) := scan_node node00_0422Scan node00_0423Scan
theorem node01_0211Size : node01_0211.size=1024 := by
  change node00_0422.size+node00_0423.size=1024
  rw [node00_0422Size,node00_0423Size]

def node01_0212 : RankTree := .node 512 node00_0424 node00_0425
theorem node01_0212Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0212 := ReverseTree.node node00_0424Reverse node00_0425Reverse
theorem node01_0212Scan : node01_0212.scanTree (State.two 10000631988465312500 10000631990110432225)=some (State.two 10000634950527098312 10000634953803932691) := scan_node node00_0424Scan node00_0425Scan
theorem node01_0212Size : node01_0212.size=1024 := by
  change node00_0424.size+node00_0425.size=1024
  rw [node00_0424Size,node00_0425Size]

def node01_0213 : RankTree := .node 512 node00_0426 node00_0427
theorem node01_0213Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0213 := ReverseTree.node node00_0426Reverse node00_0427Reverse
theorem node01_0213Scan : node01_0213.scanTree (State.two 10000634950527098312 10000634953803932691)=some (State.two 10000637955898094408 10000637960680203841) := scan_node node00_0426Scan node00_0427Scan
theorem node01_0213Size : node01_0213.size=1024 := by
  change node00_0426.size+node00_0427.size=1024
  rw [node00_0426Size,node00_0427Size]

def node01_0214 : RankTree := .node 512 node00_0428 node00_0429
theorem node01_0214Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0214 := ReverseTree.node node00_0428Reverse node00_0429Reverse
theorem node01_0214Scan : node01_0214.scanTree (State.two 10000637955898094408 10000637960680203841)=some (State.two 10000640936454110208 10000640939641000000) := scan_node node00_0428Scan node00_0429Scan
theorem node01_0214Size : node01_0214.size=1024 := by
  change node00_0428.size+node00_0429.size=1024
  rw [node00_0428Size,node00_0429Size]

def node01_0215 : RankTree := .node 512 node00_0430 node00_0431
theorem node01_0215Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0215 := ReverseTree.node node00_0430Reverse node00_0431Reverse
theorem node01_0215Scan : node01_0215.scanTree (State.two 10000640936454110208 10000640939641000000)=some (State.two 10000643880653686225 10000643886978445156) := scan_node node00_0430Scan node00_0431Scan
theorem node01_0215Size : node01_0215.size=1024 := by
  change node00_0430.size+node00_0431.size=1024
  rw [node00_0430Size,node00_0431Size]

def node01_0216 : RankTree := .node 512 node00_0432 node00_0433
theorem node01_0216Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0216 := ReverseTree.node node00_0432Reverse node00_0433Reverse
theorem node01_0216Scan : node01_0216.scanTree (State.two 10000643880653686225 10000643886978445156)=some (State.two 10000646827991564761 10000646828900812872) := scan_node node00_0432Scan node00_0433Scan
theorem node01_0216Size : node01_0216.size=1024 := by
  change node00_0432.size+node00_0433.size=1024
  rw [node00_0432Size,node00_0433Size]

def node01_0217 : RankTree := .node 512 node00_0434 node00_0435
theorem node01_0217Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0217 := ReverseTree.node node00_0434Reverse node00_0435Reverse
theorem node01_0217Scan : node01_0217.scanTree (State.two 10000646827991564761 10000646828900812872)=some (State.two 10000649825927964025 10000649832252724836) := scan_node node00_0434Scan node00_0435Scan
theorem node01_0217Size : node01_0217.size=1024 := by
  change node00_0434.size+node00_0435.size=1024
  rw [node00_0434Size,node00_0435Size]

def node01_0218 : RankTree := .node 512 node00_0436 node00_0437
theorem node01_0218Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0218 := ReverseTree.node node00_0436Reverse node00_0437Reverse
theorem node01_0218Scan : node01_0218.scanTree (State.two 10000649825927964025 10000649832252724836)=some (State.two 10000652817540050884 10000652821757698592) := scan_node node00_0436Scan node00_0437Scan
theorem node01_0218Size : node01_0218.size=1024 := by
  change node00_0436.size+node00_0437.size=1024
  rw [node00_0436Size,node00_0437Size]

def node01_0219 : RankTree := .node 512 node00_0438 node00_0439
theorem node01_0219Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0219 := ReverseTree.node node00_0438Reverse node00_0439Reverse
theorem node01_0219Scan : node01_0219.scanTree (State.two 10000652817540050884 10000652821757698592)=some (State.two 10000655821802110609 10000655827131380000) := scan_node node00_0438Scan node00_0439Scan
theorem node01_0219Size : node01_0219.size=1024 := by
  change node00_0438.size+node00_0439.size=1024
  rw [node00_0438Size,node00_0439Size]

def node01_0220 : RankTree := .node 512 node00_0440 node00_0441
theorem node01_0220Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0220 := ReverseTree.node node00_0440Reverse node00_0441Reverse
theorem node01_0220Scan : node01_0220.scanTree (State.two 10000655821802110609 10000655827131380000)=some (State.two 10000658794440803329 10000658794725668168) := scan_node node00_0440Scan node00_0441Scan
theorem node01_0220Size : node01_0220.size=1024 := by
  change node00_0440.size+node00_0441.size=1024
  rw [node00_0440Size,node00_0441Size]

def node01_0221 : RankTree := .node 512 node00_0442 node00_0443
theorem node01_0221Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0221 := ReverseTree.node node00_0442Reverse node00_0443Reverse
theorem node01_0221Scan : node01_0221.scanTree (State.two 10000658794440803329 10000658794725668168)=some (State.two 10000661765501831472 10000661766323554592) := scan_node node00_0442Scan node00_0443Scan
theorem node01_0221Size : node01_0221.size=1024 := by
  change node00_0442.size+node00_0443.size=1024
  rw [node00_0442Size,node00_0443Size]

def node01_0222 : RankTree := .node 512 node00_0444 node00_0445
theorem node01_0222Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0222 := ReverseTree.node node00_0444Reverse node00_0445Reverse
theorem node01_0222Scan : node01_0222.scanTree (State.two 10000661765501831472 10000661766323554592)=some (State.two 10000664746044279696 10000664750313381375) := scan_node node00_0444Scan node00_0445Scan
theorem node01_0222Size : node01_0222.size=1024 := by
  change node00_0444.size+node00_0445.size=1024
  rw [node00_0444Size,node00_0445Size]

def node01_0223 : RankTree := .node 512 node00_0446 node00_0447
theorem node01_0223Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0223 := ReverseTree.node node00_0446Reverse node00_0447Reverse
theorem node01_0223Scan : node01_0223.scanTree (State.two 10000664746044279696 10000664750313381375)=some (State.two 10000667718684298756 10000667719659377651) := scan_node node00_0446Scan node00_0447Scan
theorem node01_0223Size : node01_0223.size=1024 := by
  change node00_0446.size+node00_0447.size=1024
  rw [node00_0446Size,node00_0447Size]

def node01_0224 : RankTree := .node 512 node00_0448 node00_0449
theorem node01_0224Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0224 := ReverseTree.node node00_0448Reverse node00_0449Reverse
theorem node01_0224Scan : node01_0224.scanTree (State.two 10000667718684298756 10000667719659377651)=some (State.two 10000670710299061849 10000670710893410592) := scan_node node00_0448Scan node00_0449Scan
theorem node01_0224Size : node01_0224.size=1024 := by
  change node00_0448.size+node00_0449.size=1024
  rw [node00_0448Size,node00_0449Size]

def node01_0225 : RankTree := .node 512 node00_0450 node00_0451
theorem node01_0225Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0225 := ReverseTree.node node00_0450Reverse node00_0451Reverse
theorem node01_0225Scan : node01_0225.scanTree (State.two 10000670710299061849 10000670710893410592)=some (State.two 10000673682161930136 10000673682939967329) := scan_node node00_0450Scan node00_0451Scan
theorem node01_0225Size : node01_0225.size=1024 := by
  change node00_0450.size+node00_0451.size=1024
  rw [node00_0450Size,node00_0451Size]

def node01_0226 : RankTree := .node 512 node00_0452 node00_0453
theorem node01_0226Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0226 := ReverseTree.node node00_0452Reverse node00_0453Reverse
theorem node01_0226Scan : node01_0226.scanTree (State.two 10000673682161930136 10000673682939967329)=some (State.two 10000676653099065387 10000676655581314609) := scan_node node00_0452Scan node00_0453Scan
theorem node01_0226Size : node01_0226.size=1024 := by
  change node00_0452.size+node00_0453.size=1024
  rw [node00_0452Size,node00_0453Size]

def node01_0227 : RankTree := .node 512 node00_0454 node00_0455
theorem node01_0227Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0227 := ReverseTree.node node00_0454Reverse node00_0455Reverse
theorem node01_0227Scan : node01_0227.scanTree (State.two 10000676653099065387 10000676655581314609)=some (State.two 10000679643765630000 10000679647197414400) := scan_node node00_0454Scan node00_0455Scan
theorem node01_0227Size : node01_0227.size=1024 := by
  change node00_0454.size+node00_0455.size=1024
  rw [node00_0454Size,node00_0455Size]

def node01_0228 : RankTree := .node 512 node00_0456 node00_0457
theorem node01_0228Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0228 := ReverseTree.node node00_0456Reverse node00_0457Reverse
theorem node01_0228Scan : node01_0228.scanTree (State.two 10000679643765630000 10000679647197414400)=some (State.two 10000682636969606512 10000682638813961649) := scan_node node00_0456Scan node00_0457Scan
theorem node01_0228Size : node01_0228.size=1024 := by
  change node00_0456.size+node00_0457.size=1024
  rw [node00_0456Size,node00_0457Size]

def node01_0229 : RankTree := .node 512 node00_0458 node00_0459
theorem node01_0229Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0229 := ReverseTree.node node00_0458Reverse node00_0459Reverse
theorem node01_0229Scan : node01_0229.scanTree (State.two 10000682636969606512 10000682638813961649)=some (State.two 10000685612555673800 10000685613012562367) := scan_node node00_0458Scan node00_0459Scan
theorem node01_0229Size : node01_0229.size=1024 := by
  change node00_0458.size+node00_0459.size=1024
  rw [node00_0458Size,node00_0459Size]

def node01_0230 : RankTree := .node 512 node00_0460 node00_0461
theorem node01_0230Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0230 := ReverseTree.node node00_0460Reverse node00_0461Reverse
theorem node01_0230Scan : node01_0230.scanTree (State.two 10000685612555673800 10000685613012562367)=some (State.two 10000688565125440900 10000688571450213961) := scan_node node00_0460Scan node00_0461Scan
theorem node01_0230Size : node01_0230.size=1024 := by
  change node00_0460.size+node00_0461.size=1024
  rw [node00_0460Size,node00_0461Size]

def node01_0231 : RankTree := .node 512 node00_0462 node00_0463
theorem node01_0231Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0231 := ReverseTree.node node00_0462Reverse node00_0463Reverse
theorem node01_0231Scan : node01_0231.scanTree (State.two 10000688565125440900 10000688571450213961)=some (State.two 10000691531444226001 10000691533867530528) := scan_node node00_0462Scan node00_0463Scan
theorem node01_0231Size : node01_0231.size=1024 := by
  change node00_0462.size+node00_0463.size=1024
  rw [node00_0462Size,node00_0463Size]

def node01_0232 : RankTree := .node 512 node00_0464 node00_0465
theorem node01_0232Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0232 := ReverseTree.node node00_0464Reverse node00_0465Reverse
theorem node01_0232Scan : node01_0232.scanTree (State.two 10000691531444226001 10000691533867530528)=some (State.two 10000694486172673899 10000694491438676089) := scan_node node00_0464Scan node00_0465Scan
theorem node01_0232Size : node01_0232.size=1024 := by
  change node00_0464.size+node00_0465.size=1024
  rw [node00_0464Size,node00_0465Size]

def node01_0233 : RankTree := .node 512 node00_0466 node00_0467
theorem node01_0233Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0233 := ReverseTree.node node00_0466Reverse node00_0467Reverse
theorem node01_0233Scan : node01_0233.scanTree (State.two 10000694486172673899 10000694491438676089)=some (State.two 10000697473070307872 10000697476732667721) := scan_node node00_0466Scan node00_0467Scan
theorem node01_0233Size : node01_0233.size=1024 := by
  change node00_0466.size+node00_0467.size=1024
  rw [node00_0466Size,node00_0467Size]

def node01_0234 : RankTree := .node 512 node00_0468 node00_0469
theorem node01_0234Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0234 := ReverseTree.node node00_0468Reverse node00_0469Reverse
theorem node01_0234Scan : node01_0234.scanTree (State.two 10000697473070307872 10000697476732667721)=some (State.two 10000700474676658569 10000700477926889472) := scan_node node00_0468Scan node00_0469Scan
theorem node01_0234Size : node01_0234.size=1024 := by
  change node00_0468.size+node00_0469.size=1024
  rw [node00_0468Size,node00_0469Size]

def node01_0235 : RankTree := .node 512 node00_0470 node00_0471
theorem node01_0235Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0235 := ReverseTree.node node00_0470Reverse node00_0471Reverse
theorem node01_0235Scan : node01_0235.scanTree (State.two 10000700474676658569 10000700477926889472)=some (State.two 10000703483831540768 10000703485267086636) := scan_node node00_0470Scan node00_0471Scan
theorem node01_0235Size : node01_0235.size=1024 := by
  change node00_0470.size+node00_0471.size=1024
  rw [node00_0470Size,node00_0471Size]

def node01_0236 : RankTree := .node 512 node00_0472 node00_0473
theorem node01_0236Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0236 := ReverseTree.node node00_0472Reverse node00_0473Reverse
theorem node01_0236Scan : node01_0236.scanTree (State.two 10000703483831540768 10000703485267086636)=some (State.two 10000706471323658888 10000706476890767044) := scan_node node00_0472Scan node00_0473Scan
theorem node01_0236Size : node01_0236.size=1024 := by
  change node00_0472.size+node00_0473.size=1024
  rw [node00_0472Size,node00_0473Size]

def node01_0237 : RankTree := .node 512 node00_0474 node00_0475
theorem node01_0237Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0237 := ReverseTree.node node00_0474Reverse node00_0475Reverse
theorem node01_0237Scan : node01_0237.scanTree (State.two 10000706471323658888 10000706476890767044)=some (State.two 10000709458816223232 10000709461223558343) := scan_node node00_0474Scan node00_0475Scan
theorem node01_0237Size : node01_0237.size=1024 := by
  change node00_0474.size+node00_0475.size=1024
  rw [node00_0474Size,node00_0475Size]

def node01_0238 : RankTree := .node 512 node00_0476 node00_0477
theorem node01_0238Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0238 := ReverseTree.node node00_0476Reverse node00_0477Reverse
theorem node01_0238Scan : node01_0238.scanTree (State.two 10000709458816223232 10000709461223558343)=some (State.two 10000712428420052768 10000712428508431809) := scan_node node00_0476Scan node00_0477Scan
theorem node01_0238Size : node01_0238.size=1024 := by
  change node00_0476.size+node00_0477.size=1024
  rw [node00_0476Size,node00_0477Size]

def node01_0239 : RankTree := .node 512 node00_0478 node00_0479
theorem node01_0239Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0239 := ReverseTree.node node00_0478Reverse node00_0479Reverse
theorem node01_0239Scan : node01_0239.scanTree (State.two 10000712428420052768 10000712428508431809)=some (State.two 10000715375856411361 10000715380135139528) := scan_node node00_0478Scan node00_0479Scan
theorem node01_0239Size : node01_0239.size=1024 := by
  change node00_0478.size+node00_0479.size=1024
  rw [node00_0478Size,node00_0479Size]

def node01_0240 : RankTree := .node 512 node00_0480 node00_0481
theorem node01_0240Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0240 := ReverseTree.node node00_0480Reverse node00_0481Reverse
theorem node01_0240Scan : node01_0240.scanTree (State.two 10000715375856411361 10000715380135139528)=some (State.two 10000718346738726064 10000718348503955121) := scan_node node00_0480Scan node00_0481Scan
theorem node01_0240Size : node01_0240.size=1024 := by
  change node00_0480.size+node00_0481.size=1024
  rw [node00_0480Size,node00_0481Size]

def node01_0241 : RankTree := .node 512 node00_0482 node00_0483
theorem node01_0241Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0241 := ReverseTree.node node00_0482Reverse node00_0483Reverse
theorem node01_0241Scan : node01_0241.scanTree (State.two 10000718346738726064 10000718348503955121)=some (State.two 10000721337999246144 10000721340126290944) := scan_node node00_0482Scan node00_0483Scan
theorem node01_0241Size : node01_0241.size=1024 := by
  change node00_0482.size+node00_0483.size=1024
  rw [node00_0482Size,node00_0483Size]

def node01_0242 : RankTree := .node 512 node00_0484 node00_0485
theorem node01_0242Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0242 := ReverseTree.node node00_0484Reverse node00_0485Reverse
theorem node01_0242Scan : node01_0242.scanTree (State.two 10000721337999246144 10000721340126290944)=some (State.two 10000724339742242000 10000724342554617696) := scan_node node00_0484Scan node00_0485Scan
theorem node01_0242Size : node01_0242.size=1024 := by
  change node00_0484.size+node00_0485.size=1024
  rw [node00_0484Size,node00_0485Size]

def node01_0243 : RankTree := .node 512 node00_0486 node00_0487
theorem node01_0243Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0243 := ReverseTree.node node00_0486Reverse node00_0487Reverse
theorem node01_0243Scan : node01_0243.scanTree (State.two 10000724339742242000 10000724342554617696)=some (State.two 10000727301483568800 10000727304397949025) := scan_node node00_0486Scan node00_0487Scan
theorem node01_0243Size : node01_0243.size=1024 := by
  change node00_0486.size+node00_0487.size=1024
  rw [node00_0486Size,node00_0487Size]

def node01_0244 : RankTree := .node 512 node00_0488 node00_0489
theorem node01_0244Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0244 := ReverseTree.node node00_0488Reverse node00_0489Reverse
theorem node01_0244Scan : node01_0244.scanTree (State.two 10000727301483568800 10000727304397949025)=some (State.two 10000730283372051876 10000730287978324587) := scan_node node00_0488Scan node00_0489Scan
theorem node01_0244Size : node01_0244.size=1024 := by
  change node00_0488.size+node00_0489.size=1024
  rw [node00_0488Size,node00_0489Size]

def node01_0245 : RankTree := .node 512 node00_0490 node00_0491
theorem node01_0245Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0245 := ReverseTree.node node00_0490Reverse node00_0491Reverse
theorem node01_0245Scan : node01_0245.scanTree (State.two 10000730283372051876 10000730287978324587)=some (State.two 10000733266233410400 10000733268671385604) := scan_node node00_0490Scan node00_0491Scan
theorem node01_0245Size : node01_0245.size=1024 := by
  change node00_0490.size+node00_0491.size=1024
  rw [node00_0490Size,node00_0491Size]

def node01_0246 : RankTree := .node 512 node00_0492 node00_0493
theorem node01_0246Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0246 := ReverseTree.node node00_0492Reverse node00_0493Reverse
theorem node01_0246Scan : node01_0246.scanTree (State.two 10000733266233410400 10000733268671385604)=some (State.two 10000736285513484700 10000736285595105625) := scan_node node00_0492Scan node00_0493Scan
theorem node01_0246Size : node01_0246.size=1024 := by
  change node00_0492.size+node00_0493.size=1024
  rw [node00_0492Size,node00_0493Size]

def node01_0247 : RankTree := .node 512 node00_0494 node00_0495
theorem node01_0247Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0247 := ReverseTree.node node00_0494Reverse node00_0495Reverse
theorem node01_0247Scan : node01_0247.scanTree (State.two 10000736285513484700 10000736285595105625)=some (State.two 10000739283544913401 10000739289869702500) := scan_node node00_0494Scan node00_0495Scan
theorem node01_0247Size : node01_0247.size=1024 := by
  change node00_0494.size+node00_0495.size=1024
  rw [node00_0494Size,node00_0495Size]

def node01_0248 : RankTree := .node 512 node00_0496 node00_0497
theorem node01_0248Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0248 := ReverseTree.node node00_0496Reverse node00_0497Reverse
theorem node01_0248Scan : node01_0248.scanTree (State.two 10000739283544913401 10000739289869702500)=some (State.two 10000742267526642144 10000742267596258592) := scan_node node00_0496Scan node00_0497Scan
theorem node01_0248Size : node01_0248.size=1024 := by
  change node00_0496.size+node00_0497.size=1024
  rw [node00_0496Size,node00_0497Size]

def node01_0249 : RankTree := .node 512 node00_0498 node00_0499
theorem node01_0249Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0249 := ReverseTree.node node00_0498Reverse node00_0499Reverse
theorem node01_0249Scan : node01_0249.scanTree (State.two 10000742267526642144 10000742267596258592)=some (State.two 10000745222522758144 10000745228847549121) := scan_node node00_0498Scan node00_0499Scan
theorem node01_0249Size : node01_0249.size=1024 := by
  change node00_0498.size+node00_0499.size=1024
  rw [node00_0498Size,node00_0499Size]

def node01_0250 : RankTree := .node 512 node00_0500 node00_0501
theorem node01_0250Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0250 := ReverseTree.node node00_0500Reverse node00_0501Reverse
theorem node01_0250Scan : node01_0250.scanTree (State.two 10000745222522758144 10000745228847549121)=some (State.two 10000748240831304500 10000748242592526848) := scan_node node00_0500Scan node00_0501Scan
theorem node01_0250Size : node01_0250.size=1024 := by
  change node00_0500.size+node00_0501.size=1024
  rw [node00_0500Size,node00_0501Size]

def node01_0251 : RankTree := .node 512 node00_0502 node00_0503
theorem node01_0251Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0251 := ReverseTree.node node00_0502Reverse node00_0503Reverse
theorem node01_0251Scan : node01_0251.scanTree (State.two 10000748240831304500 10000748242592526848)=some (State.two 10000751189845217283 10000751192074883783) := scan_node node00_0502Scan node00_0503Scan
theorem node01_0251Size : node01_0251.size=1024 := by
  change node00_0502.size+node00_0503.size=1024
  rw [node00_0502Size,node00_0503Size]

def node01_0252 : RankTree := .node 512 node00_0504 node00_0505
theorem node01_0252Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0252 := ReverseTree.node node00_0504Reverse node00_0505Reverse
theorem node01_0252Scan : node01_0252.scanTree (State.two 10000751189845217283 10000751192074883783)=some (State.two 10000754178428785216 10000754180522926848) := scan_node node00_0504Scan node00_0505Scan
theorem node01_0252Size : node01_0252.size=1024 := by
  change node00_0504.size+node00_0505.size=1024
  rw [node00_0504Size,node00_0505Size]

def node01_0253 : RankTree := .node 512 node00_0506 node00_0507
theorem node01_0253Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0253 := ReverseTree.node node00_0506Reverse node00_0507Reverse
theorem node01_0253Scan : node01_0253.scanTree (State.two 10000754178428785216 10000754180522926848)=some (State.two 10000757151082095876 10000757151422612768) := scan_node node00_0506Scan node00_0507Scan
theorem node01_0253Size : node01_0253.size=1024 := by
  change node00_0506.size+node00_0507.size=1024
  rw [node00_0506Size,node00_0507Size]

def node01_0254 : RankTree := .node 512 node00_0508 node00_0509
theorem node01_0254Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0254 := ReverseTree.node node00_0508Reverse node00_0509Reverse
theorem node01_0254Scan : node01_0254.scanTree (State.two 10000757151082095876 10000757151422612768)=some (State.two 10000760121033523200 10000760123735848336) := scan_node node00_0508Scan node00_0509Scan
theorem node01_0254Size : node01_0254.size=1024 := by
  change node00_0508.size+node00_0509.size=1024
  rw [node00_0508Size,node00_0509Size]

def node01_0255 : RankTree := .node 512 node00_0510 node00_0511
theorem node01_0255Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0255 := ReverseTree.node node00_0510Reverse node00_0511Reverse
theorem node01_0255Scan : node01_0255.scanTree (State.two 10000760121033523200 10000760123735848336)=some (State.two 10000763108534100872 10000763108843203125) := scan_node node00_0510Scan node00_0511Scan
theorem node01_0255Size : node01_0255.size=1024 := by
  change node00_0510.size+node00_0511.size=1024
  rw [node00_0510Size,node00_0511Size]

end Erdos938Finite.Data
