import Lean938Data.TreeL01G004
import Lean938Data.TreeL01G005
import Lean938Data.TreeL00G010

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node02_0128 : RankTree := .node 1024 node01_0256 node01_0257
theorem node02_0128Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0128 := ReverseTree.node node01_0256Reverse node01_0257Reverse
theorem node02_0128Scan : node02_0128.scanTree (State.two 10000763108534100872 10000763108843203125)=some (State.two 10000769060674152049 10000769065647363200) := scan_node node01_0256Scan node01_0257Scan
theorem node02_0128Size : node02_0128.size=2048 := by
  change node01_0256.size+node01_0257.size=2048
  rw [node01_0256Size,node01_0257Size]

def node02_0129 : RankTree := .node 1024 node01_0258 node01_0259
theorem node02_0129Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0129 := ReverseTree.node node01_0258Reverse node01_0259Reverse
theorem node02_0129Scan : node02_0129.scanTree (State.two 10000769060674152049 10000769065647363200)=some (State.two 10000775018635239601 10000775022762399752) := scan_node node01_0258Scan node01_0259Scan
theorem node02_0129Size : node02_0129.size=2048 := by
  change node01_0258.size+node01_0259.size=2048
  rw [node01_0258Size,node01_0259Size]

def node02_0130 : RankTree := .node 1024 node01_0260 node01_0261
theorem node02_0130Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0130 := ReverseTree.node node01_0260Reverse node01_0261Reverse
theorem node02_0130Scan : node02_0130.scanTree (State.two 10000775018635239601 10000775022762399752)=some (State.two 10000780944974090496 10000780947121258368) := scan_node node01_0260Scan node01_0261Scan
theorem node02_0130Size : node02_0130.size=2048 := by
  change node01_0260.size+node01_0261.size=2048
  rw [node01_0260Size,node01_0261Size]

def node02_0131 : RankTree := .node 1024 node01_0262 node01_0263
theorem node02_0131Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0131 := ReverseTree.node node01_0262Reverse node01_0263Reverse
theorem node02_0131Scan : node02_0131.scanTree (State.two 10000780944974090496 10000780947121258368)=some (State.two 10000786925421087732 10000786927161414475) := scan_node node01_0262Scan node01_0263Scan
theorem node02_0131Size : node02_0131.size=2048 := by
  change node01_0262.size+node01_0263.size=2048
  rw [node01_0262Size,node01_0263Size]

def node02_0132 : RankTree := .node 1024 node01_0264 node01_0265
theorem node02_0132Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0132 := ReverseTree.node node01_0264Reverse node01_0265Reverse
theorem node02_0132Scan : node02_0132.scanTree (State.two 10000786925421087732 10000786927161414475)=some (State.two 10000792872581575400 10000792873554732484) := scan_node node01_0264Scan node01_0265Scan
theorem node02_0132Size : node02_0132.size=2048 := by
  change node01_0264.size+node01_0265.size=2048
  rw [node01_0264Size,node01_0265Size]

def node02_0133 : RankTree := .node 1024 node01_0266 node01_0267
theorem node02_0133Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0133 := ReverseTree.node node01_0266Reverse node01_0267Reverse
theorem node02_0133Scan : node02_0133.scanTree (State.two 10000792872581575400 10000792873554732484)=some (State.two 10000798844172529156 10000798844914969616) := scan_node node01_0266Scan node01_0267Scan
theorem node02_0133Size : node02_0133.size=2048 := by
  change node01_0266.size+node01_0267.size=2048
  rw [node01_0266Size,node01_0267Size]

def node02_0134 : RankTree := .node 1024 node01_0268 node01_0269
theorem node02_0134Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0134 := ReverseTree.node node01_0268Reverse node01_0269Reverse
theorem node02_0134Scan : node02_0134.scanTree (State.two 10000798844172529156 10000798844914969616)=some (State.two 10000804846416157225 10000804852740967056) := scan_node node01_0268Scan node01_0269Scan
theorem node02_0134Size : node02_0134.size=2048 := by
  change node01_0268.size+node01_0269.size=2048
  rw [node01_0268Size,node01_0269Size]

def node02_0135 : RankTree := .node 1024 node01_0270 node01_0271
theorem node02_0135Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0135 := ReverseTree.node node01_0270Reverse node01_0271Reverse
theorem node02_0135Scan : node02_0135.scanTree (State.two 10000804846416157225 10000804852740967056)=some (State.two 10000810783379146752 10000810784603462908) := scan_node node01_0270Scan node01_0271Scan
theorem node02_0135Size : node02_0135.size=2048 := by
  change node01_0270.size+node01_0271.size=2048
  rw [node01_0270Size,node01_0271Size]

def node02_0136 : RankTree := .node 1024 node01_0272 node01_0273
theorem node02_0136Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0136 := ReverseTree.node node01_0272Reverse node01_0273Reverse
theorem node02_0136Scan : node02_0136.scanTree (State.two 10000810783379146752 10000810784603462908)=some (State.two 10000816758599110927 10000816762159146125) := scan_node node01_0272Scan node01_0273Scan
theorem node02_0136Size : node02_0136.size=2048 := by
  change node01_0272.size+node01_0273.size=2048
  rw [node01_0272Size,node01_0273Size]

def node02_0137 : RankTree := .node 1024 node01_0274 node01_0275
theorem node02_0137Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0137 := ReverseTree.node node01_0274Reverse node01_0275Reverse
theorem node02_0137Scan : node02_0137.scanTree (State.two 10000816758599110927 10000816762159146125)=some (State.two 10000822745635985025 10000822751303682888) := scan_node node01_0274Scan node01_0275Scan
theorem node02_0137Size : node02_0137.size=2048 := by
  change node01_0274.size+node01_0275.size=2048
  rw [node01_0274Size,node01_0275Size]

def node02_0138 : RankTree := .node 1024 node01_0276 node01_0277
theorem node02_0138Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0138 := ReverseTree.node node01_0276Reverse node01_0277Reverse
theorem node02_0138Scan : node02_0138.scanTree (State.two 10000822745635985025 10000822751303682888)=some (State.two 10000828684638611856 10000828684693275075) := scan_node node01_0276Scan node01_0277Scan
theorem node02_0138Size : node02_0138.size=2048 := by
  change node01_0276.size+node01_0277.size=2048
  rw [node01_0276Size,node01_0277Size]

def node02_0139 : RankTree := .node 1024 node01_0278 node01_0279
theorem node02_0139Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0139 := ReverseTree.node node01_0278Reverse node01_0279Reverse
theorem node02_0139Scan : node02_0139.scanTree (State.two 10000828684638611856 10000828684693275075)=some (State.two 10000834656326771816 10000834658320935375) := scan_node node01_0278Scan node01_0279Scan
theorem node02_0139Size : node02_0139.size=2048 := by
  change node01_0278.size+node01_0279.size=2048
  rw [node01_0278Size,node01_0279Size]

def node02_0140 : RankTree := .node 1024 node01_0280 node01_0281
theorem node02_0140Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0140 := ReverseTree.node node01_0280Reverse node01_0281Reverse
theorem node02_0140Scan : node02_0140.scanTree (State.two 10000834656326771816 10000834658320935375)=some (State.two 10000840629555984600 10000840632222188329) := scan_node node01_0280Scan node01_0281Scan
theorem node02_0140Size : node02_0140.size=2048 := by
  change node01_0280.size+node01_0281.size=2048
  rw [node01_0280Size,node01_0281Size]

def node02_0141 : RankTree := .node 1024 node01_0282 node01_0283
theorem node02_0141Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0141 := ReverseTree.node node01_0282Reverse node01_0283Reverse
theorem node02_0141Scan : node02_0141.scanTree (State.two 10000840629555984600 10000840632222188329)=some (State.two 10000846595971018800 10000846596529418256) := scan_node node01_0282Scan node01_0283Scan
theorem node02_0141Size : node02_0141.size=2048 := by
  change node01_0282.size+node01_0283.size=2048
  rw [node01_0282Size,node01_0283Size]

def node02_0142 : RankTree := .node 1024 node01_0284 node01_0285
theorem node02_0142Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0142 := ReverseTree.node node01_0284Reverse node01_0285Reverse
theorem node02_0142Scan : node02_0142.scanTree (State.two 10000846595971018800 10000846596529418256)=some (State.two 10000852547778904064 10000852548188776849) := scan_node node01_0284Scan node01_0285Scan
theorem node02_0142Size : node02_0142.size=2048 := by
  change node01_0284.size+node01_0285.size=2048
  rw [node01_0284Size,node01_0285Size]

def node02_0143 : RankTree := .node 1024 node01_0286 node01_0287
theorem node02_0143Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0143 := ReverseTree.node node01_0286Reverse node01_0287Reverse
theorem node02_0143Scan : node02_0143.scanTree (State.two 10000852547778904064 10000852548188776849)=some (State.two 10000858529895074888 10000858531474040409) := scan_node node01_0286Scan node01_0287Scan
theorem node02_0143Size : node02_0143.size=2048 := by
  change node01_0286.size+node01_0287.size=2048
  rw [node01_0286Size,node01_0287Size]

def node02_0144 : RankTree := .node 1024 node01_0288 node01_0289
theorem node02_0144Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0144 := ReverseTree.node node01_0288Reverse node01_0289Reverse
theorem node02_0144Scan : node02_0144.scanTree (State.two 10000858529895074888 10000858531474040409)=some (State.two 10000864509136986908 10000864514761093801) := scan_node node01_0288Scan node01_0289Scan
theorem node02_0144Size : node02_0144.size=2048 := by
  change node01_0288.size+node01_0289.size=2048
  rw [node01_0288Size,node01_0289Size]

def node02_0145 : RankTree := .node 1024 node01_0290 node01_0291
theorem node02_0145Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0145 := ReverseTree.node node01_0290Reverse node01_0291Reverse
theorem node02_0145Scan : node02_0145.scanTree (State.two 10000864509136986908 10000864514761093801)=some (State.two 10000870453776122944 10000870455789771372) := scan_node node01_0290Scan node01_0291Scan
theorem node02_0145Size : node02_0145.size=2048 := by
  change node01_0290.size+node01_0291.size=2048
  rw [node01_0290Size,node01_0291Size]

def node02_0146 : RankTree := .node 1024 node01_0292 node01_0293
theorem node02_0146Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0146 := ReverseTree.node node01_0292Reverse node01_0293Reverse
theorem node02_0146Scan : node02_0146.scanTree (State.two 10000870453776122944 10000870455789771372)=some (State.two 10000876424417077824 10000876425231777012) := scan_node node01_0292Scan node01_0293Scan
theorem node02_0146Size : node02_0146.size=2048 := by
  change node01_0292.size+node01_0293.size=2048
  rw [node01_0292Size,node01_0293Size]

def node02_0147 : RankTree := .node 1024 node01_0294 node01_0295
theorem node02_0147Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0147 := ReverseTree.node node01_0294Reverse node01_0295Reverse
theorem node02_0147Scan : node02_0147.scanTree (State.two 10000876424417077824 10000876425231777012)=some (State.two 10000882366622227296 10000882369009015096) := scan_node node01_0294Scan node01_0295Scan
theorem node02_0147Size : node02_0147.size=2048 := by
  change node01_0294.size+node01_0295.size=2048
  rw [node01_0294Size,node01_0295Size]

def node02_0148 : RankTree := .node 1024 node01_0296 node01_0297
theorem node02_0148Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0148 := ReverseTree.node node01_0296Reverse node01_0297Reverse
theorem node02_0148Scan : node02_0148.scanTree (State.two 10000882366622227296 10000882369009015096)=some (State.two 10000888329548454912 10000888333510564872) := scan_node node01_0296Scan node01_0297Scan
theorem node02_0148Size : node02_0148.size=2048 := by
  change node01_0296.size+node01_0297.size=2048
  rw [node01_0296Size,node01_0297Size]

def node02_0149 : RankTree := .node 1024 node01_0298 node01_0299
theorem node02_0149Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0149 := ReverseTree.node node01_0298Reverse node01_0299Reverse
theorem node02_0149Scan : node02_0149.scanTree (State.two 10000888329548454912 10000888333510564872)=some (State.two 10000894290661123200 10000894292076769249) := scan_node node01_0298Scan node01_0299Scan
theorem node02_0149Size : node02_0149.size=2048 := by
  change node01_0298.size+node01_0299.size=2048
  rw [node01_0298Size,node01_0299Size]

def node02_0150 : RankTree := .node 1024 node01_0300 node01_0301
theorem node02_0150Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0150 := ReverseTree.node node01_0300Reverse node01_0301Reverse
theorem node02_0150Scan : node02_0150.scanTree (State.two 10000894290661123200 10000894292076769249)=some (State.two 10000900229243734800 10000900229924106752) := scan_node node01_0300Scan node01_0301Scan
theorem node02_0150Size : node02_0150.size=2048 := by
  change node01_0300.size+node01_0301.size=2048
  rw [node01_0300Size,node01_0301Size]

def node02_0151 : RankTree := .node 1024 node01_0302 node01_0303
theorem node02_0151Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0151 := ReverseTree.node node01_0302Reverse node01_0303Reverse
theorem node02_0151Scan : node02_0151.scanTree (State.two 10000900229243734800 10000900229924106752)=some (State.two 10000906189100799844 10000906195425641721) := scan_node node01_0302Scan node01_0303Scan
theorem node02_0151Size : node02_0151.size=2048 := by
  change node01_0302.size+node01_0303.size=2048
  rw [node01_0302Size,node01_0303Size]

def node02_0152 : RankTree := .node 1024 node01_0304 node01_0305
theorem node02_0152Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0152 := ReverseTree.node node01_0304Reverse node01_0305Reverse
theorem node02_0152Scan : node02_0152.scanTree (State.two 10000906189100799844 10000906195425641721)=some (State.two 10000912172402109456 10000912178726953225) := scan_node node01_0304Scan node01_0305Scan
theorem node02_0152Size : node02_0152.size=2048 := by
  change node01_0304.size+node01_0305.size=2048
  rw [node01_0304Size,node01_0305Size]

def node02_0153 : RankTree := .node 1024 node01_0306 node01_0307
theorem node02_0153Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0153 := ReverseTree.node node01_0306Reverse node01_0307Reverse
theorem node02_0153Scan : node02_0153.scanTree (State.two 10000912172402109456 10000912178726953225)=some (State.two 10000918079807061124 10000918080256386096) := scan_node node01_0306Scan node01_0307Scan
theorem node02_0153Size : node02_0153.size=2048 := by
  change node01_0306.size+node01_0307.size=2048
  rw [node01_0306Size,node01_0307Size]

def node02_0154 : RankTree := .node 1024 node01_0308 node01_0309
theorem node02_0154Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0154 := ReverseTree.node node01_0308Reverse node01_0309Reverse
theorem node02_0154Scan : node02_0154.scanTree (State.two 10000918079807061124 10000918080256386096)=some (State.two 10000924088823635056 10000924091188721388) := scan_node node01_0308Scan node01_0309Scan
theorem node02_0154Size : node02_0154.size=2048 := by
  change node01_0308.size+node01_0309.size=2048
  rw [node01_0308Size,node01_0309Size]

def node02_0155 : RankTree := .node 1024 node01_0310 node01_0311
theorem node02_0155Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0155 := ReverseTree.node node01_0310Reverse node01_0311Reverse
theorem node02_0155Scan : node02_0155.scanTree (State.two 10000924088823635056 10000924091188721388)=some (State.two 10000930030579735408 10000930033601731872) := scan_node node01_0310Scan node01_0311Scan
theorem node02_0155Size : node02_0155.size=2048 := by
  change node01_0310.size+node01_0311.size=2048
  rw [node01_0310Size,node01_0311Size]

def node02_0156 : RankTree := .node 1024 node01_0312 node01_0313
theorem node02_0156Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0156 := ReverseTree.node node01_0312Reverse node01_0313Reverse
theorem node02_0156Scan : node02_0156.scanTree (State.two 10000930030579735408 10000930033601731872)=some (State.two 10000936021140761427 10000936021902400000) := scan_node node01_0312Scan node01_0313Scan
theorem node02_0156Size : node02_0156.size=2048 := by
  change node01_0312.size+node01_0313.size=2048
  rw [node01_0312Size,node01_0313Size]

def node02_0157 : RankTree := .node 1024 node01_0314 node01_0315
theorem node02_0157Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0157 := ReverseTree.node node01_0314Reverse node01_0315Reverse
theorem node02_0157Scan : node02_0157.scanTree (State.two 10000936021140761427 10000936021902400000)=some (State.two 10000941949788734464 10000941950736768375) := scan_node node01_0314Scan node01_0315Scan
theorem node02_0157Size : node02_0157.size=2048 := by
  change node01_0314.size+node01_0315.size=2048
  rw [node01_0314Size,node01_0315Size]

def node02_0158 : RankTree := .node 1024 node01_0316 node01_0317
theorem node02_0158Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0158 := ReverseTree.node node01_0316Reverse node01_0317Reverse
theorem node02_0158Scan : node02_0158.scanTree (State.two 10000941949788734464 10000941950736768375)=some (State.two 10000947900498851736 10000947901476466089) := scan_node node01_0316Scan node01_0317Scan
theorem node02_0158Size : node02_0158.size=2048 := by
  change node01_0316.size+node01_0317.size=2048
  rw [node01_0316Size,node01_0317Size]

def node02_0159 : RankTree := .node 1024 node01_0318 node01_0319
theorem node02_0159Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0159 := ReverseTree.node node01_0318Reverse node01_0319Reverse
theorem node02_0159Scan : node02_0159.scanTree (State.two 10000947900498851736 10000947901476466089)=some (State.two 10000953922191430464 10000953922710131275) := scan_node node01_0318Scan node01_0319Scan
theorem node02_0159Size : node02_0159.size=2048 := by
  change node01_0318.size+node01_0319.size=2048
  rw [node01_0318Size,node01_0319Size]

def node02_0160 : RankTree := .node 1024 node01_0320 node01_0321
theorem node02_0160Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0160 := ReverseTree.node node01_0320Reverse node01_0321Reverse
theorem node02_0160Scan : node02_0160.scanTree (State.two 10000953922191430464 10000953922710131275)=some (State.two 10000959823831818724 10000959830156677561) := scan_node node01_0320Scan node01_0321Scan
theorem node02_0160Size : node02_0160.size=2048 := by
  change node01_0320.size+node01_0321.size=2048
  rw [node01_0320Size,node01_0321Size]

def node02_0161 : RankTree := .node 1024 node01_0322 node01_0323
theorem node02_0161Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0161 := ReverseTree.node node01_0322Reverse node01_0323Reverse
theorem node02_0161Scan : node02_0161.scanTree (State.two 10000959823831818724 10000959830156677561)=some (State.two 10000965775524868881 10000965776606212608) := scan_node node01_0322Scan node01_0323Scan
theorem node02_0161Size : node02_0161.size=2048 := by
  change node01_0322.size+node01_0323.size=2048
  rw [node01_0322Size,node01_0323Size]

def node02_0162 : RankTree := .node 1024 node01_0324 node01_0325
theorem node02_0162Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0162 := ReverseTree.node node01_0324Reverse node01_0325Reverse
theorem node02_0162Scan : node02_0162.scanTree (State.two 10000965775524868881 10000965776606212608)=some (State.two 10000971751669248800 10000971752519140416) := scan_node node01_0324Scan node01_0325Scan
theorem node02_0162Size : node02_0162.size=2048 := by
  change node01_0324.size+node01_0325.size=2048
  rw [node01_0324Size,node01_0325Size]

def node02_0163 : RankTree := .node 1024 node01_0326 node01_0327
theorem node02_0163Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0163 := ReverseTree.node node01_0326Reverse node01_0327Reverse
theorem node02_0163Scan : node02_0163.scanTree (State.two 10000971751669248800 10000971752519140416)=some (State.two 10000977708844651592 10000977710540604516) := scan_node node01_0326Scan node01_0327Scan
theorem node02_0163Size : node02_0163.size=2048 := by
  change node01_0326.size+node01_0327.size=2048
  rw [node01_0326Size,node01_0327Size]

def node02_0164 : RankTree := .node 1024 node01_0328 node01_0329
theorem node02_0164Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0164 := ReverseTree.node node01_0328Reverse node01_0329Reverse
theorem node02_0164Scan : node02_0164.scanTree (State.two 10000977708844651592 10000977710540604516)=some (State.two 10000983706513041636 10000983708155107008) := scan_node node01_0328Scan node01_0329Scan
theorem node02_0164Size : node02_0164.size=2048 := by
  change node01_0328.size+node01_0329.size=2048
  rw [node01_0328Size,node01_0329Size]

def node02_0165 : RankTree := .node 1024 node01_0330 node01_0331
theorem node02_0165Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0165 := ReverseTree.node node01_0330Reverse node01_0331Reverse
theorem node02_0165Scan : node02_0165.scanTree (State.two 10000983706513041636 10000983708155107008)=some (State.two 10000989594964515625 10000989596767994100) := scan_node node01_0330Scan node01_0331Scan
theorem node02_0165Size : node02_0165.size=2048 := by
  change node01_0330.size+node01_0331.size=2048
  rw [node01_0330Size,node01_0331Size]

def node02_0166 : RankTree := .node 1024 node01_0332 node01_0333
theorem node02_0166Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0166 := ReverseTree.node node01_0332Reverse node01_0333Reverse
theorem node02_0166Scan : node02_0166.scanTree (State.two 10000989594964515625 10000989596767994100)=some (State.two 10000995559316164624 10000995562492071048) := scan_node node01_0332Scan node01_0333Scan
theorem node02_0166Size : node02_0166.size=2048 := by
  change node01_0332.size+node01_0333.size=2048
  rw [node01_0332Size,node01_0333Size]

def node02_0167 : RankTree := .node 1024 node01_0334 node00_0670
theorem node02_0167Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0167 := ReverseTree.node node01_0334Reverse node00_0670Reverse
theorem node02_0167Scan : node02_0167.scanTree (State.two 10000995559316164624 10000995562492071048)=some (State.two 10000999999072258568 10000999999375492900) := scan_node node01_0334Scan node00_0670Scan
theorem node02_0167Size : node02_0167.size=1520 := by
  change node01_0334.size+node00_0670.size=1520
  rw [node01_0334Size,node00_0670Size]

end Erdos938Finite.Data
