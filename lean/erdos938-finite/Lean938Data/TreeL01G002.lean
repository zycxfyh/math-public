import Lean938Data.TreeL00G004
import Lean938Data.TreeL00G005

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node01_0128 : RankTree := .node 512 node00_0256 node00_0257
theorem node01_0128Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0128 := ReverseTree.node node00_0256Reverse node00_0257Reverse
theorem node01_0128Scan : node01_0128.scanTree (State.two 10000381534660490391 10000381534975763912)=some (State.two 10000384522419794048 10000384522945817764) := scan_node node00_0256Scan node00_0257Scan
theorem node01_0128Size : node01_0128.size=1024 := by
  change node00_0256.size+node00_0257.size=1024
  rw [node00_0256Size,node00_0257Size]

def node01_0129 : RankTree := .node 512 node00_0258 node00_0259
theorem node01_0129Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0129 := ReverseTree.node node00_0258Reverse node00_0259Reverse
theorem node01_0129Scan : node01_0129.scanTree (State.two 10000384522419794048 10000384522945817764)=some (State.two 10000387513623408867 10000387514518222761) := scan_node node00_0258Scan node00_0259Scan
theorem node01_0129Size : node01_0129.size=1024 := by
  change node00_0258.size+node00_0259.size=1024
  rw [node00_0258Size,node00_0259Size]

def node01_0130 : RankTree := .node 512 node00_0260 node00_0261
theorem node01_0130Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0130 := ReverseTree.node node00_0260Reverse node00_0261Reverse
theorem node01_0130Scan : node01_0130.scanTree (State.two 10000387513623408867 10000387514518222761)=some (State.two 10000390458918032000 10000390461531406848) := scan_node node00_0260Scan node00_0261Scan
theorem node01_0130Size : node01_0130.size=1024 := by
  change node00_0260.size+node00_0261.size=1024
  rw [node00_0260Size,node00_0261Size]

def node01_0131 : RankTree := .node 512 node00_0262 node00_0263
theorem node01_0131Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0131 := ReverseTree.node node00_0262Reverse node00_0263Reverse
theorem node01_0131Scan : node01_0131.scanTree (State.two 10000390458918032000 10000390461531406848)=some (State.two 10000393448976770312 10000393453391616900) := scan_node node00_0262Scan node00_0263Scan
theorem node01_0131Size : node01_0131.size=1024 := by
  change node00_0262.size+node00_0263.size=1024
  rw [node00_0262Size,node00_0263Size]

def node01_0132 : RankTree := .node 512 node00_0264 node00_0265
theorem node01_0132Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0132 := ReverseTree.node node00_0264Reverse node00_0265Reverse
theorem node01_0132Scan : node01_0132.scanTree (State.two 10000393448976770312 10000393453391616900)=some (State.two 10000396451414227375 10000396452630739203) := scan_node node00_0264Scan node00_0265Scan
theorem node01_0132Size : node01_0132.size=1024 := by
  change node00_0264.size+node00_0265.size=1024
  rw [node00_0264Size,node00_0265Size]

def node01_0133 : RankTree := .node 512 node00_0266 node00_0267
theorem node01_0133Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0133 := ReverseTree.node node00_0266Reverse node00_0267Reverse
theorem node01_0133Scan : node01_0133.scanTree (State.two 10000396451414227375 10000396452630739203)=some (State.two 10000399423890182596 10000399430214864225) := scan_node node00_0266Scan node00_0267Scan
theorem node01_0133Size : node01_0133.size=1024 := by
  change node00_0266.size+node00_0267.size=1024
  rw [node00_0266Size,node00_0267Size]

def node01_0134 : RankTree := .node 512 node00_0268 node00_0269
theorem node01_0134Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0134 := ReverseTree.node node00_0268Reverse node00_0269Reverse
theorem node01_0134Scan : node01_0134.scanTree (State.two 10000399423890182596 10000399430214864225)=some (State.two 10000402411315538048 10000402411743839925) := scan_node node00_0268Scan node00_0269Scan
theorem node01_0134Size : node01_0134.size=1024 := by
  change node00_0268.size+node00_0269.size=1024
  rw [node00_0268Size,node00_0269Size]

def node01_0135 : RankTree := .node 512 node00_0270 node00_0271
theorem node01_0135Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0135 := ReverseTree.node node00_0270Reverse node00_0271Reverse
theorem node01_0135Scan : node01_0135.scanTree (State.two 10000402411315538048 10000402411743839925)=some (State.two 10000405362767113009 10000405362984873608) := scan_node node00_0270Scan node00_0271Scan
theorem node01_0135Size : node01_0135.size=1024 := by
  change node00_0270.size+node00_0271.size=1024
  rw [node00_0270Size,node00_0271Size]

def node01_0136 : RankTree := .node 512 node00_0272 node00_0273
theorem node01_0136Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0136 := ReverseTree.node node00_0272Reverse node00_0273Reverse
theorem node01_0136Scan : node01_0136.scanTree (State.two 10000405362767113009 10000405362984873608)=some (State.two 10000408316540020272 10000408322719212841) := scan_node node00_0272Scan node00_0273Scan
theorem node01_0136Size : node01_0136.size=1024 := by
  change node00_0272.size+node00_0273.size=1024
  rw [node00_0272Size,node00_0273Size]

def node01_0137 : RankTree := .node 512 node00_0274 node00_0275
theorem node01_0137Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0137 := ReverseTree.node node00_0274Reverse node00_0275Reverse
theorem node01_0137Scan : node01_0137.scanTree (State.two 10000408316540020272 10000408322719212841)=some (State.two 10000411307970492249 10000411314295177636) := scan_node node00_0274Scan node00_0275Scan
theorem node01_0137Size : node01_0137.size=1024 := by
  change node00_0274.size+node00_0275.size=1024
  rw [node00_0274Size,node00_0275Size]

def node01_0138 : RankTree := .node 512 node00_0276 node00_0277
theorem node01_0138Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0138 := ReverseTree.node node00_0276Reverse node00_0277Reverse
theorem node01_0138Scan : node01_0138.scanTree (State.two 10000411307970492249 10000411314295177636)=some (State.two 10000414267923471921 10000414271662236872) := scan_node node00_0276Scan node00_0277Scan
theorem node01_0138Size : node01_0138.size=1024 := by
  change node00_0276.size+node00_0277.size=1024
  rw [node00_0276Size,node00_0277Size]

def node01_0139 : RankTree := .node 512 node00_0278 node00_0279
theorem node01_0139Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0139 := ReverseTree.node node00_0278Reverse node00_0279Reverse
theorem node01_0139Scan : node01_0139.scanTree (State.two 10000414267923471921 10000414271662236872)=some (State.two 10000417272149700496 10000417277000073800) := scan_node node00_0278Scan node00_0279Scan
theorem node01_0139Size : node01_0139.size=1024 := by
  change node00_0278.size+node00_0279.size=1024
  rw [node00_0278Size,node00_0279Size]

def node01_0140 : RankTree := .node 512 node00_0280 node00_0281
theorem node01_0140Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0140 := ReverseTree.node node00_0280Reverse node00_0281Reverse
theorem node01_0140Scan : node01_0140.scanTree (State.two 10000417272149700496 10000417277000073800)=some (State.two 10000420228671603200 10000420232103562816) := scan_node node00_0280Scan node00_0281Scan
theorem node01_0140Size : node01_0140.size=1024 := by
  change node00_0280.size+node00_0281.size=1024
  rw [node00_0280Size,node00_0281Size]

def node01_0141 : RankTree := .node 512 node00_0282 node00_0283
theorem node01_0141Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0141 := ReverseTree.node node00_0282Reverse node00_0283Reverse
theorem node01_0141Scan : node01_0141.scanTree (State.two 10000420228671603200 10000420232103562816)=some (State.two 10000423236812652108 10000423242655376400) := scan_node node00_0282Scan node00_0283Scan
theorem node01_0141Size : node01_0141.size=1024 := by
  change node00_0282.size+node00_0283.size=1024
  rw [node00_0282Size,node00_0283Size]

def node01_0142 : RankTree := .node 512 node00_0284 node00_0285
theorem node01_0142Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0142 := ReverseTree.node node00_0284Reverse node00_0285Reverse
theorem node01_0142Scan : node01_0142.scanTree (State.two 10000423236812652108 10000423242655376400)=some (State.two 10000426227030081927 10000426227441324867) := scan_node node00_0284Scan node00_0285Scan
theorem node01_0142Size : node01_0142.size=1024 := by
  change node00_0284.size+node00_0285.size=1024
  rw [node00_0284Size,node00_0285Size]

def node01_0143 : RankTree := .node 512 node00_0286 node00_0287
theorem node01_0143Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0143 := ReverseTree.node node00_0286Reverse node00_0287Reverse
theorem node01_0143Scan : node01_0143.scanTree (State.two 10000426227030081927 10000426227441324867)=some (State.two 10000429173133443200 10000429175214688324) := scan_node node00_0286Scan node00_0287Scan
theorem node01_0143Size : node01_0143.size=1024 := by
  change node00_0286.size+node00_0287.size=1024
  rw [node00_0286Size,node00_0287Size]

def node01_0144 : RankTree := .node 512 node00_0288 node00_0289
theorem node01_0144Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0144 := ReverseTree.node node00_0288Reverse node00_0289Reverse
theorem node01_0144Scan : node01_0144.scanTree (State.two 10000429173133443200 10000429175214688324)=some (State.two 10000432185767848036 10000432187228062296) := scan_node node00_0288Scan node00_0289Scan
theorem node01_0144Size : node01_0144.size=1024 := by
  change node00_0288.size+node00_0289.size=1024
  rw [node00_0288Size,node00_0289Size]

def node01_0145 : RankTree := .node 512 node00_0290 node00_0291
theorem node01_0145Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0145 := ReverseTree.node node00_0290Reverse node00_0291Reverse
theorem node01_0145Scan : node01_0145.scanTree (State.two 10000432185767848036 10000432187228062296)=some (State.two 10000435152048610369 10000435158373303296) := scan_node node00_0290Scan node00_0291Scan
theorem node01_0145Size : node01_0145.size=1024 := by
  change node00_0290.size+node00_0291.size=1024
  rw [node00_0290Size,node00_0291Size]

def node01_0146 : RankTree := .node 512 node00_0292 node00_0293
theorem node01_0146Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0146 := ReverseTree.node node00_0292Reverse node00_0293Reverse
theorem node01_0146Scan : node01_0146.scanTree (State.two 10000435152048610369 10000435158373303296)=some (State.two 10000438117599283200 10000438118329812624) := scan_node node00_0292Scan node00_0293Scan
theorem node01_0146Size : node01_0146.size=1024 := by
  change node00_0292.size+node00_0293.size=1024
  rw [node00_0292Size,node00_0293Size]

def node01_0147 : RankTree := .node 512 node00_0294 node00_0295
theorem node01_0147Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0147 := ReverseTree.node node00_0294Reverse node00_0295Reverse
theorem node01_0147Scan : node01_0147.scanTree (State.two 10000438117599283200 10000438118329812624)=some (State.two 10000441109910234025 10000441110776508504) := scan_node node00_0294Scan node00_0295Scan
theorem node01_0147Size : node01_0147.size=1024 := by
  change node00_0294.size+node00_0295.size=1024
  rw [node00_0294Size,node00_0295Size]

def node01_0148 : RankTree := .node 512 node00_0296 node00_0297
theorem node01_0148Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0148 := ReverseTree.node node00_0296Reverse node00_0297Reverse
theorem node01_0148Scan : node01_0148.scanTree (State.two 10000441109910234025 10000441110776508504)=some (State.two 10000444081798024803 10000444082517015625) := scan_node node00_0296Scan node00_0297Scan
theorem node01_0148Size : node01_0148.size=1024 := by
  change node00_0296.size+node00_0297.size=1024
  rw [node00_0296Size,node00_0297Size]

def node01_0149 : RankTree := .node 512 node00_0298 node00_0299
theorem node01_0149Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0149 := ReverseTree.node node00_0298Reverse node00_0299Reverse
theorem node01_0149Scan : node01_0149.scanTree (State.two 10000444081798024803 10000444082517015625)=some (State.two 10000447062069123200 10000447062358840704) := scan_node node00_0298Scan node00_0299Scan
theorem node01_0149Size : node01_0149.size=1024 := by
  change node00_0298.size+node00_0299.size=1024
  rw [node00_0298Size,node00_0299Size]

def node01_0150 : RankTree := .node 512 node00_0300 node00_0301
theorem node01_0150Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0150 := ReverseTree.node node00_0300Reverse node00_0301Reverse
theorem node01_0150Scan : node01_0150.scanTree (State.two 10000447062069123200 10000447062358840704)=some (State.two 10000450072004787684 10000450078329485329) := scan_node node00_0300Scan node00_0301Scan
theorem node01_0150Size : node01_0150.size=1024 := by
  change node00_0300.size+node00_0301.size=1024
  rw [node00_0300Size,node00_0301Size]

def node01_0151 : RankTree := .node 512 node00_0302 node00_0303
theorem node01_0151Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0151 := ReverseTree.node node00_0302Reverse node00_0303Reverse
theorem node01_0151Scan : node01_0151.scanTree (State.two 10000450072004787684 10000450078329485329)=some (State.two 10000453011663110832 10000453012633649124) := scan_node node00_0302Scan node00_0303Scan
theorem node01_0151Size : node01_0151.size=1024 := by
  change node00_0302.size+node00_0303.size=1024
  rw [node00_0302Size,node00_0303Size]

def node01_0152 : RankTree := .node 512 node00_0304 node00_0305
theorem node01_0152Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0152 := ReverseTree.node node00_0304Reverse node00_0305Reverse
theorem node01_0152Scan : node01_0152.scanTree (State.two 10000453011663110832 10000453012633649124)=some (State.two 10000456005198400000 10000456006542963200) := scan_node node00_0304Scan node00_0305Scan
theorem node01_0152Size : node01_0152.size=1024 := by
  change node00_0304.size+node00_0305.size=1024
  rw [node00_0304Size,node00_0305Size]

def node01_0153 : RankTree := .node 512 node00_0306 node00_0307
theorem node01_0153Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0153 := ReverseTree.node node00_0306Reverse node00_0307Reverse
theorem node01_0153Scan : node01_0153.scanTree (State.two 10000456005198400000 10000456006542963200)=some (State.two 10000458993998116872 10000458996155154289) := scan_node node00_0306Scan node00_0307Scan
theorem node01_0153Size : node01_0153.size=1024 := by
  change node00_0306.size+node00_0307.size=1024
  rw [node00_0306Size,node00_0307Size]

def node01_0154 : RankTree := .node 512 node00_0308 node00_0309
theorem node01_0154Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0154 := ReverseTree.node node00_0308Reverse node00_0309Reverse
theorem node01_0154Scan : node01_0154.scanTree (State.two 10000458993998116872 10000458996155154289)=some (State.two 10000461962410978500 10000461962439892804) := scan_node node00_0308Scan node00_0309Scan
theorem node01_0154Size : node01_0154.size=1024 := by
  change node00_0308.size+node00_0309.size=1024
  rw [node00_0308Size,node00_0309Size]

def node01_0155 : RankTree := .node 512 node00_0310 node00_0311
theorem node01_0155Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0155 := ReverseTree.node node00_0310Reverse node00_0311Reverse
theorem node01_0155Scan : node01_0155.scanTree (State.two 10000461962410978500 10000461962439892804)=some (State.two 10000464926853103425 10000464928725071241) := scan_node node00_0310Scan node00_0311Scan
theorem node01_0155Size : node01_0155.size=1024 := by
  change node00_0310.size+node00_0311.size=1024
  rw [node00_0310Size,node00_0311Size]

def node01_0156 : RankTree := .node 512 node00_0312 node00_0313
theorem node01_0156Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0156 := ReverseTree.node node00_0312Reverse node00_0313Reverse
theorem node01_0156Scan : node01_0156.scanTree (State.two 10000464926853103425 10000464928725071241)=some (State.two 10000467927097930303 10000467927916731992) := scan_node node00_0312Scan node00_0313Scan
theorem node01_0156Size : node01_0156.size=1024 := by
  change node00_0312.size+node00_0313.size=1024
  rw [node00_0312Size,node00_0313Size]

def node01_0157 : RankTree := .node 512 node00_0314 node00_0315
theorem node01_0157Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0157 := ReverseTree.node node00_0314Reverse node00_0315Reverse
theorem node01_0157Scan : node01_0157.scanTree (State.two 10000467927097930303 10000467927916731992)=some (State.two 10000470890156298752 10000470891011755608) := scan_node node00_0314Scan node00_0315Scan
theorem node01_0157Size : node01_0157.size=1024 := by
  change node00_0314.size+node00_0315.size=1024
  rw [node00_0314Size,node00_0315Size]

def node01_0158 : RankTree := .node 512 node00_0316 node00_0317
theorem node01_0158Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0158 := ReverseTree.node node00_0316Reverse node00_0317Reverse
theorem node01_0158Scan : node01_0158.scanTree (State.two 10000470890156298752 10000470891011755608)=some (State.two 10000473847511978988 10000473852882066724) := scan_node node00_0316Scan node00_0317Scan
theorem node01_0158Size : node01_0158.size=1024 := by
  change node00_0316.size+node00_0317.size=1024
  rw [node00_0316Size,node00_0317Size]

def node01_0159 : RankTree := .node 512 node00_0318 node00_0319
theorem node01_0159Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0159 := ReverseTree.node node00_0318Reverse node00_0319Reverse
theorem node01_0159Scan : node01_0159.scanTree (State.two 10000473847511978988 10000473852882066724)=some (State.two 10000476817203119768 10000476819169008601) := scan_node node00_0318Scan node00_0319Scan
theorem node01_0159Size : node01_0159.size=1024 := by
  change node00_0318.size+node00_0319.size=1024
  rw [node00_0318Size,node00_0319Size]

def node01_0160 : RankTree := .node 512 node00_0320 node00_0321
theorem node01_0160Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0160 := ReverseTree.node node00_0320Reverse node00_0321Reverse
theorem node01_0160Scan : node01_0160.scanTree (State.two 10000476817203119768 10000476819169008601)=some (State.two 10000479795920764947 10000479798105804484) := scan_node node00_0320Scan node00_0321Scan
theorem node01_0160Size : node01_0160.size=1024 := by
  change node00_0320.size+node00_0321.size=1024
  rw [node00_0320Size,node00_0321Size]

def node01_0161 : RankTree := .node 512 node00_0322 node00_0323
theorem node01_0161Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0161 := ReverseTree.node node00_0322Reverse node00_0323Reverse
theorem node01_0161Scan : node01_0161.scanTree (State.two 10000479795920764947 10000479798105804484)=some (State.two 10000482803266770108 10000482804210531872) := scan_node node00_0322Scan node00_0323Scan
theorem node01_0161Size : node01_0161.size=1024 := by
  change node00_0322.size+node00_0323.size=1024
  rw [node00_0322Size,node00_0323Size]

def node01_0162 : RankTree := .node 512 node00_0324 node00_0325
theorem node01_0162Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0162 := ReverseTree.node node00_0324Reverse node00_0325Reverse
theorem node01_0162Scan : node01_0162.scanTree (State.two 10000482803266770108 10000482804210531872)=some (State.two 10000485800253689841 10000485805900041000) := scan_node node00_0324Scan node00_0325Scan
theorem node01_0162Size : node01_0162.size=1024 := by
  change node00_0324.size+node00_0325.size=1024
  rw [node00_0324Size,node00_0325Size]

def node01_0163 : RankTree := .node 512 node00_0326 node00_0327
theorem node01_0163Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0163 := ReverseTree.node node00_0326Reverse node00_0327Reverse
theorem node01_0163Scan : node01_0163.scanTree (State.two 10000485800253689841 10000485805900041000)=some (State.two 10000488825794147373 10000488829789502500) := scan_node node00_0326Scan node00_0327Scan
theorem node01_0163Size : node01_0163.size=1024 := by
  change node00_0326.size+node00_0327.size=1024
  rw [node00_0326Size,node00_0327Size]

def node01_0164 : RankTree := .node 512 node00_0328 node00_0329
theorem node01_0164Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0164 := ReverseTree.node node00_0328Reverse node00_0329Reverse
theorem node01_0164Scan : node01_0164.scanTree (State.two 10000488825794147373 10000488829789502500)=some (State.two 10000491790954840000 10000491791336128512) := scan_node node00_0328Scan node00_0329Scan
theorem node01_0164Size : node01_0164.size=1024 := by
  change node00_0328.size+node00_0329.size=1024
  rw [node00_0328Size,node00_0329Size]

def node01_0165 : RankTree := .node 512 node00_0330 node00_0331
theorem node01_0165Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0165 := ReverseTree.node node00_0330Reverse node00_0331Reverse
theorem node01_0165Scan : node01_0165.scanTree (State.two 10000491790954840000 10000491791336128512)=some (State.two 10000494760380850964 10000494762368268544) := scan_node node00_0330Scan node00_0331Scan
theorem node01_0165Size : node01_0165.size=1024 := by
  change node00_0330.size+node00_0331.size=1024
  rw [node00_0330Size,node00_0331Size]

def node01_0166 : RankTree := .node 512 node00_0332 node00_0333
theorem node01_0166Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0166 := ReverseTree.node node00_0332Reverse node00_0333Reverse
theorem node01_0166Scan : node01_0166.scanTree (State.two 10000494760380850964 10000494762368268544)=some (State.two 10000497763056938400 10000497766606587769) := scan_node node00_0332Scan node00_0333Scan
theorem node01_0166Size : node01_0166.size=1024 := by
  change node00_0332.size+node00_0333.size=1024
  rw [node00_0332Size,node00_0333Size]

def node01_0167 : RankTree := .node 512 node00_0334 node00_0335
theorem node01_0167Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0167 := ReverseTree.node node00_0334Reverse node00_0335Reverse
theorem node01_0167Scan : node01_0167.scanTree (State.two 10000497763056938400 10000497766606587769)=some (State.two 10000500714216615328 10000500720247648900) := scan_node node00_0334Scan node00_0335Scan
theorem node01_0167Size : node01_0167.size=1024 := by
  change node00_0334.size+node00_0335.size=1024
  rw [node00_0334Size,node00_0335Size]

def node01_0168 : RankTree := .node 512 node00_0336 node00_0337
theorem node01_0168Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0168 := ReverseTree.node node00_0336Reverse node00_0337Reverse
theorem node01_0168Scan : node01_0168.scanTree (State.two 10000500714216615328 10000500720247648900)=some (State.two 10000503724486863025 10000503730811577636) := scan_node node00_0336Scan node00_0337Scan
theorem node01_0168Size : node01_0168.size=1024 := by
  change node00_0336.size+node00_0337.size=1024
  rw [node00_0336Size,node00_0337Size]

def node01_0169 : RankTree := .node 512 node00_0338 node00_0339
theorem node01_0169Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0169 := ReverseTree.node node00_0338Reverse node00_0339Reverse
theorem node01_0169Scan : node01_0169.scanTree (State.two 10000503724486863025 10000503730811577636)=some (State.two 10000506744535217067 10000506747700675089) := scan_node node00_0338Scan node00_0339Scan
theorem node01_0169Size : node01_0169.size=1024 := by
  change node00_0338.size+node00_0339.size=1024
  rw [node00_0338Size,node00_0339Size]

def node01_0170 : RankTree := .node 512 node00_0340 node00_0341
theorem node01_0170Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0170 := ReverseTree.node node00_0340Reverse node00_0341Reverse
theorem node01_0170Scan : node01_0170.scanTree (State.two 10000506744535217067 10000506747700675089)=some (State.two 10000509695018346001 10000509695980650000) := scan_node node00_0340Scan node00_0341Scan
theorem node01_0170Size : node01_0170.size=1024 := by
  change node00_0340.size+node00_0341.size=1024
  rw [node00_0340Size,node00_0341Size]

def node01_0171 : RankTree := .node 512 node00_0342 node00_0343
theorem node01_0171Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0171 := ReverseTree.node node00_0342Reverse node00_0343Reverse
theorem node01_0171Scan : node01_0171.scanTree (State.two 10000509695018346001 10000509695980650000)=some (State.two 10000512680284755841 10000512685215370584) := scan_node node00_0342Scan node00_0343Scan
theorem node01_0171Size : node01_0171.size=1024 := by
  change node00_0342.size+node00_0343.size=1024
  rw [node00_0342Size,node00_0343Size]

def node01_0172 : RankTree := .node 512 node00_0344 node00_0345
theorem node01_0172Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0172 := ReverseTree.node node00_0344Reverse node00_0345Reverse
theorem node01_0172Scan : node01_0172.scanTree (State.two 10000512680284755841 10000512685215370584)=some (State.two 10000515678187848957 10000515678201048025) := scan_node node00_0344Scan node00_0345Scan
theorem node01_0172Size : node01_0172.size=1024 := by
  change node00_0344.size+node00_0345.size=1024
  rw [node00_0344Size,node00_0345Size]

def node01_0173 : RankTree := .node 512 node00_0346 node00_0347
theorem node01_0173Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0173 := ReverseTree.node node00_0346Reverse node00_0347Reverse
theorem node01_0173Scan : node01_0173.scanTree (State.two 10000515678187848957 10000515678201048025)=some (State.two 10000518642720608197 10000518644408565875) := scan_node node00_0346Scan node00_0347Scan
theorem node01_0173Size : node01_0173.size=1024 := by
  change node00_0346.size+node00_0347.size=1024
  rw [node00_0346Size,node00_0347Size]

def node01_0174 : RankTree := .node 512 node00_0348 node00_0349
theorem node01_0174Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0174 := ReverseTree.node node00_0348Reverse node00_0349Reverse
theorem node01_0174Scan : node01_0174.scanTree (State.two 10000518642720608197 10000518644408565875)=some (State.two 10000521610787777689 10000521617112497956) := scan_node node00_0348Scan node00_0349Scan
theorem node01_0174Size : node01_0174.size=1024 := by
  change node00_0348.size+node00_0349.size=1024
  rw [node00_0348Size,node00_0349Size]

def node01_0175 : RankTree := .node 512 node00_0350 node00_0351
theorem node01_0175Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0175 := ReverseTree.node node00_0350Reverse node00_0351Reverse
theorem node01_0175Scan : node01_0175.scanTree (State.two 10000521610787777689 10000521617112497956)=some (State.two 10000524570757081201 10000524571784975125) := scan_node node00_0350Scan node00_0351Scan
theorem node01_0175Size : node01_0175.size=1024 := by
  change node00_0350.size+node00_0351.size=1024
  rw [node00_0350Size,node00_0351Size]

def node01_0176 : RankTree := .node 512 node00_0352 node00_0353
theorem node01_0176Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0176 := ReverseTree.node node00_0352Reverse node00_0353Reverse
theorem node01_0176Scan : node01_0176.scanTree (State.two 10000524570757081201 10000524571784975125)=some (State.two 10000527562477683200 10000527562946419775) := scan_node node00_0352Scan node00_0353Scan
theorem node01_0176Size : node01_0176.size=1024 := by
  change node00_0352.size+node00_0353.size=1024
  rw [node00_0352Size,node00_0353Size]

def node01_0177 : RankTree := .node 512 node00_0354 node00_0355
theorem node01_0177Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0177 := ReverseTree.node node00_0354Reverse node00_0355Reverse
theorem node01_0177Scan : node01_0177.scanTree (State.two 10000527562477683200 10000527562946419775)=some (State.two 10000530567832543232 10000530571084335792) := scan_node node00_0354Scan node00_0355Scan
theorem node01_0177Size : node01_0177.size=1024 := by
  change node00_0354.size+node00_0355.size=1024
  rw [node00_0354Size,node00_0355Size]

def node01_0178 : RankTree := .node 512 node00_0356 node00_0357
theorem node01_0178Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0178 := ReverseTree.node node00_0356Reverse node00_0357Reverse
theorem node01_0178Scan : node01_0178.scanTree (State.two 10000530567832543232 10000530571084335792)=some (State.two 10000533537409812768 10000533539213756361) := scan_node node00_0356Scan node00_0357Scan
theorem node01_0178Size : node01_0178.size=1024 := by
  change node00_0356.size+node00_0357.size=1024
  rw [node00_0356Size,node00_0357Size]

def node01_0179 : RankTree := .node 512 node00_0358 node00_0359
theorem node01_0179Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0179 := ReverseTree.node node00_0358Reverse node00_0359Reverse
theorem node01_0179Scan : node01_0179.scanTree (State.two 10000533537409812768 10000533539213756361)=some (State.two 10000536537133175049 10000536542765570592) := scan_node node00_0358Scan node00_0359Scan
theorem node01_0179Size : node01_0179.size=1024 := by
  change node00_0358.size+node00_0359.size=1024
  rw [node00_0358Size,node00_0359Size]

def node01_0180 : RankTree := .node 512 node00_0360 node00_0361
theorem node01_0180Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0180 := ReverseTree.node node00_0360Reverse node00_0361Reverse
theorem node01_0180Scan : node01_0180.scanTree (State.two 10000536537133175049 10000536542765570592)=some (State.two 10000539536807655000 10000539541377769024) := scan_node node00_0360Scan node00_0361Scan
theorem node01_0180Size : node01_0180.size=1024 := by
  change node00_0360.size+node00_0361.size=1024
  rw [node00_0360Size,node00_0361Size]

def node01_0181 : RankTree := .node 512 node00_0362 node00_0363
theorem node01_0181Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0181 := ReverseTree.node node00_0362Reverse node00_0363Reverse
theorem node01_0181Scan : node01_0181.scanTree (State.two 10000539536807655000 10000539541377769024)=some (State.two 10000542507674452969 10000542513742947000) := scan_node node00_0362Scan node00_0363Scan
theorem node01_0181Size : node01_0181.size=1024 := by
  change node00_0362.size+node00_0363.size=1024
  rw [node00_0362Size,node00_0363Size]

def node01_0182 : RankTree := .node 512 node00_0364 node00_0365
theorem node01_0182Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0182 := ReverseTree.node node00_0364Reverse node00_0365Reverse
theorem node01_0182Scan : node01_0182.scanTree (State.two 10000542507674452969 10000542513742947000)=some (State.two 10000545491448167148 10000545492945760281) := scan_node node00_0364Scan node00_0365Scan
theorem node01_0182Size : node01_0182.size=1024 := by
  change node00_0364.size+node00_0365.size=1024
  rw [node00_0364Size,node00_0365Size]

def node01_0183 : RankTree := .node 512 node00_0366 node00_0367
theorem node01_0183Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0183 := ReverseTree.node node00_0366Reverse node00_0367Reverse
theorem node01_0183Scan : node01_0183.scanTree (State.two 10000545491448167148 10000545492945760281)=some (State.two 10000548459243326884 10000548465568055641) := scan_node node00_0366Scan node00_0367Scan
theorem node01_0183Size : node01_0183.size=1024 := by
  change node00_0366.size+node00_0367.size=1024
  rw [node00_0366Size,node00_0367Size]

def node01_0184 : RankTree := .node 512 node00_0368 node00_0369
theorem node01_0184Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0184 := ReverseTree.node node00_0368Reverse node00_0369Reverse
theorem node01_0184Scan : node01_0184.scanTree (State.two 10000548459243326884 10000548465568055641)=some (State.two 10000551424189932419 10000551425541333409) := scan_node node00_0368Scan node00_0369Scan
theorem node01_0184Size : node01_0184.size=1024 := by
  change node00_0368.size+node00_0369.size=1024
  rw [node00_0368Size,node00_0369Size]

def node01_0185 : RankTree := .node 512 node00_0370 node00_0371
theorem node01_0185Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0185 := ReverseTree.node node00_0370Reverse node00_0371Reverse
theorem node01_0185Scan : node01_0185.scanTree (State.two 10000551424189932419 10000551425541333409)=some (State.two 10000554421597294176 10000554423463433041) := scan_node node00_0370Scan node00_0371Scan
theorem node01_0185Size : node01_0185.size=1024 := by
  change node00_0370.size+node00_0371.size=1024
  rw [node00_0370Size,node00_0371Size]

def node01_0186 : RankTree := .node 512 node00_0372 node00_0373
theorem node01_0186Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0186 := ReverseTree.node node00_0372Reverse node00_0373Reverse
theorem node01_0186Scan : node01_0186.scanTree (State.two 10000554421597294176 10000554423463433041)=some (State.two 10000557440360176804 10000557443470691475) := scan_node node00_0372Scan node00_0373Scan
theorem node01_0186Size : node01_0186.size=1024 := by
  change node00_0372.size+node00_0373.size=1024
  rw [node00_0372Size,node00_0373Size]

def node01_0187 : RankTree := .node 512 node00_0374 node00_0375
theorem node01_0187Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0187 := ReverseTree.node node00_0374Reverse node00_0375Reverse
theorem node01_0187Scan : node01_0187.scanTree (State.two 10000557440360176804 10000557443470691475)=some (State.two 10000560394010050225 10000560400334782756) := scan_node node00_0374Scan node00_0375Scan
theorem node01_0187Size : node01_0187.size=1024 := by
  change node00_0374.size+node00_0375.size=1024
  rw [node00_0374Size,node00_0375Size]

def node01_0188 : RankTree := .node 512 node00_0376 node00_0377
theorem node01_0188Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0188 := ReverseTree.node node00_0376Reverse node00_0377Reverse
theorem node01_0188Scan : node01_0188.scanTree (State.two 10000560394010050225 10000560400334782756)=some (State.two 10000563303879475200 10000563304762947872) := scan_node node00_0376Scan node00_0377Scan
theorem node01_0188Size : node01_0188.size=1024 := by
  change node00_0376.size+node00_0377.size=1024
  rw [node00_0376Size,node00_0377Size]

def node01_0189 : RankTree := .node 512 node00_0378 node00_0379
theorem node01_0189Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0189 := ReverseTree.node node00_0378Reverse node00_0379Reverse
theorem node01_0189Scan : node01_0189.scanTree (State.two 10000563303879475200 10000563304762947872)=some (State.two 10000566345901279232 10000566351908980849) := scan_node node00_0378Scan node00_0379Scan
theorem node01_0189Size : node01_0189.size=1024 := by
  change node00_0378.size+node00_0379.size=1024
  rw [node00_0378Size,node00_0379Size]

def node01_0190 : RankTree := .node 512 node00_0380 node00_0381
theorem node01_0190Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0190 := ReverseTree.node node00_0380Reverse node00_0381Reverse
theorem node01_0190Scan : node01_0190.scanTree (State.two 10000566345901279232 10000566351908980849)=some (State.two 10000569311884905625 10000569313252932616) := scan_node node00_0380Scan node00_0381Scan
theorem node01_0190Size : node01_0190.size=1024 := by
  change node00_0380.size+node00_0381.size=1024
  rw [node00_0380Size,node00_0381Size]

def node01_0191 : RankTree := .node 512 node00_0382 node00_0383
theorem node01_0191Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0191 := ReverseTree.node node00_0382Reverse node00_0383Reverse
theorem node01_0191Scan : node01_0191.scanTree (State.two 10000569311884905625 10000569313252932616)=some (State.two 10000572306856204500 10000572308693959212) := scan_node node00_0382Scan node00_0383Scan
theorem node01_0191Size : node01_0191.size=1024 := by
  change node00_0382.size+node00_0383.size=1024
  rw [node00_0382Size,node00_0383Size]

end Erdos938Finite.Data
