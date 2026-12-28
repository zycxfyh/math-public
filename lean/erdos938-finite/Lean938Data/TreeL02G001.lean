import Lean938Data.TreeL01G002
import Lean938Data.TreeL01G003

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node02_0064 : RankTree := .node 1024 node01_0128 node01_0129
theorem node02_0064Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0064 := ReverseTree.node node01_0128Reverse node01_0129Reverse
theorem node02_0064Scan : node02_0064.scanTree (State.two 10000381534660490391 10000381534975763912)=some (State.two 10000387513623408867 10000387514518222761) := scan_node node01_0128Scan node01_0129Scan
theorem node02_0064Size : node02_0064.size=2048 := by
  change node01_0128.size+node01_0129.size=2048
  rw [node01_0128Size,node01_0129Size]

def node02_0065 : RankTree := .node 1024 node01_0130 node01_0131
theorem node02_0065Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0065 := ReverseTree.node node01_0130Reverse node01_0131Reverse
theorem node02_0065Scan : node02_0065.scanTree (State.two 10000387513623408867 10000387514518222761)=some (State.two 10000393448976770312 10000393453391616900) := scan_node node01_0130Scan node01_0131Scan
theorem node02_0065Size : node02_0065.size=2048 := by
  change node01_0130.size+node01_0131.size=2048
  rw [node01_0130Size,node01_0131Size]

def node02_0066 : RankTree := .node 1024 node01_0132 node01_0133
theorem node02_0066Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0066 := ReverseTree.node node01_0132Reverse node01_0133Reverse
theorem node02_0066Scan : node02_0066.scanTree (State.two 10000393448976770312 10000393453391616900)=some (State.two 10000399423890182596 10000399430214864225) := scan_node node01_0132Scan node01_0133Scan
theorem node02_0066Size : node02_0066.size=2048 := by
  change node01_0132.size+node01_0133.size=2048
  rw [node01_0132Size,node01_0133Size]

def node02_0067 : RankTree := .node 1024 node01_0134 node01_0135
theorem node02_0067Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0067 := ReverseTree.node node01_0134Reverse node01_0135Reverse
theorem node02_0067Scan : node02_0067.scanTree (State.two 10000399423890182596 10000399430214864225)=some (State.two 10000405362767113009 10000405362984873608) := scan_node node01_0134Scan node01_0135Scan
theorem node02_0067Size : node02_0067.size=2048 := by
  change node01_0134.size+node01_0135.size=2048
  rw [node01_0134Size,node01_0135Size]

def node02_0068 : RankTree := .node 1024 node01_0136 node01_0137
theorem node02_0068Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0068 := ReverseTree.node node01_0136Reverse node01_0137Reverse
theorem node02_0068Scan : node02_0068.scanTree (State.two 10000405362767113009 10000405362984873608)=some (State.two 10000411307970492249 10000411314295177636) := scan_node node01_0136Scan node01_0137Scan
theorem node02_0068Size : node02_0068.size=2048 := by
  change node01_0136.size+node01_0137.size=2048
  rw [node01_0136Size,node01_0137Size]

def node02_0069 : RankTree := .node 1024 node01_0138 node01_0139
theorem node02_0069Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0069 := ReverseTree.node node01_0138Reverse node01_0139Reverse
theorem node02_0069Scan : node02_0069.scanTree (State.two 10000411307970492249 10000411314295177636)=some (State.two 10000417272149700496 10000417277000073800) := scan_node node01_0138Scan node01_0139Scan
theorem node02_0069Size : node02_0069.size=2048 := by
  change node01_0138.size+node01_0139.size=2048
  rw [node01_0138Size,node01_0139Size]

def node02_0070 : RankTree := .node 1024 node01_0140 node01_0141
theorem node02_0070Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0070 := ReverseTree.node node01_0140Reverse node01_0141Reverse
theorem node02_0070Scan : node02_0070.scanTree (State.two 10000417272149700496 10000417277000073800)=some (State.two 10000423236812652108 10000423242655376400) := scan_node node01_0140Scan node01_0141Scan
theorem node02_0070Size : node02_0070.size=2048 := by
  change node01_0140.size+node01_0141.size=2048
  rw [node01_0140Size,node01_0141Size]

def node02_0071 : RankTree := .node 1024 node01_0142 node01_0143
theorem node02_0071Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0071 := ReverseTree.node node01_0142Reverse node01_0143Reverse
theorem node02_0071Scan : node02_0071.scanTree (State.two 10000423236812652108 10000423242655376400)=some (State.two 10000429173133443200 10000429175214688324) := scan_node node01_0142Scan node01_0143Scan
theorem node02_0071Size : node02_0071.size=2048 := by
  change node01_0142.size+node01_0143.size=2048
  rw [node01_0142Size,node01_0143Size]

def node02_0072 : RankTree := .node 1024 node01_0144 node01_0145
theorem node02_0072Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0072 := ReverseTree.node node01_0144Reverse node01_0145Reverse
theorem node02_0072Scan : node02_0072.scanTree (State.two 10000429173133443200 10000429175214688324)=some (State.two 10000435152048610369 10000435158373303296) := scan_node node01_0144Scan node01_0145Scan
theorem node02_0072Size : node02_0072.size=2048 := by
  change node01_0144.size+node01_0145.size=2048
  rw [node01_0144Size,node01_0145Size]

def node02_0073 : RankTree := .node 1024 node01_0146 node01_0147
theorem node02_0073Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0073 := ReverseTree.node node01_0146Reverse node01_0147Reverse
theorem node02_0073Scan : node02_0073.scanTree (State.two 10000435152048610369 10000435158373303296)=some (State.two 10000441109910234025 10000441110776508504) := scan_node node01_0146Scan node01_0147Scan
theorem node02_0073Size : node02_0073.size=2048 := by
  change node01_0146.size+node01_0147.size=2048
  rw [node01_0146Size,node01_0147Size]

def node02_0074 : RankTree := .node 1024 node01_0148 node01_0149
theorem node02_0074Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0074 := ReverseTree.node node01_0148Reverse node01_0149Reverse
theorem node02_0074Scan : node02_0074.scanTree (State.two 10000441109910234025 10000441110776508504)=some (State.two 10000447062069123200 10000447062358840704) := scan_node node01_0148Scan node01_0149Scan
theorem node02_0074Size : node02_0074.size=2048 := by
  change node01_0148.size+node01_0149.size=2048
  rw [node01_0148Size,node01_0149Size]

def node02_0075 : RankTree := .node 1024 node01_0150 node01_0151
theorem node02_0075Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0075 := ReverseTree.node node01_0150Reverse node01_0151Reverse
theorem node02_0075Scan : node02_0075.scanTree (State.two 10000447062069123200 10000447062358840704)=some (State.two 10000453011663110832 10000453012633649124) := scan_node node01_0150Scan node01_0151Scan
theorem node02_0075Size : node02_0075.size=2048 := by
  change node01_0150.size+node01_0151.size=2048
  rw [node01_0150Size,node01_0151Size]

def node02_0076 : RankTree := .node 1024 node01_0152 node01_0153
theorem node02_0076Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0076 := ReverseTree.node node01_0152Reverse node01_0153Reverse
theorem node02_0076Scan : node02_0076.scanTree (State.two 10000453011663110832 10000453012633649124)=some (State.two 10000458993998116872 10000458996155154289) := scan_node node01_0152Scan node01_0153Scan
theorem node02_0076Size : node02_0076.size=2048 := by
  change node01_0152.size+node01_0153.size=2048
  rw [node01_0152Size,node01_0153Size]

def node02_0077 : RankTree := .node 1024 node01_0154 node01_0155
theorem node02_0077Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0077 := ReverseTree.node node01_0154Reverse node01_0155Reverse
theorem node02_0077Scan : node02_0077.scanTree (State.two 10000458993998116872 10000458996155154289)=some (State.two 10000464926853103425 10000464928725071241) := scan_node node01_0154Scan node01_0155Scan
theorem node02_0077Size : node02_0077.size=2048 := by
  change node01_0154.size+node01_0155.size=2048
  rw [node01_0154Size,node01_0155Size]

def node02_0078 : RankTree := .node 1024 node01_0156 node01_0157
theorem node02_0078Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0078 := ReverseTree.node node01_0156Reverse node01_0157Reverse
theorem node02_0078Scan : node02_0078.scanTree (State.two 10000464926853103425 10000464928725071241)=some (State.two 10000470890156298752 10000470891011755608) := scan_node node01_0156Scan node01_0157Scan
theorem node02_0078Size : node02_0078.size=2048 := by
  change node01_0156.size+node01_0157.size=2048
  rw [node01_0156Size,node01_0157Size]

def node02_0079 : RankTree := .node 1024 node01_0158 node01_0159
theorem node02_0079Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0079 := ReverseTree.node node01_0158Reverse node01_0159Reverse
theorem node02_0079Scan : node02_0079.scanTree (State.two 10000470890156298752 10000470891011755608)=some (State.two 10000476817203119768 10000476819169008601) := scan_node node01_0158Scan node01_0159Scan
theorem node02_0079Size : node02_0079.size=2048 := by
  change node01_0158.size+node01_0159.size=2048
  rw [node01_0158Size,node01_0159Size]

def node02_0080 : RankTree := .node 1024 node01_0160 node01_0161
theorem node02_0080Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0080 := ReverseTree.node node01_0160Reverse node01_0161Reverse
theorem node02_0080Scan : node02_0080.scanTree (State.two 10000476817203119768 10000476819169008601)=some (State.two 10000482803266770108 10000482804210531872) := scan_node node01_0160Scan node01_0161Scan
theorem node02_0080Size : node02_0080.size=2048 := by
  change node01_0160.size+node01_0161.size=2048
  rw [node01_0160Size,node01_0161Size]

def node02_0081 : RankTree := .node 1024 node01_0162 node01_0163
theorem node02_0081Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0081 := ReverseTree.node node01_0162Reverse node01_0163Reverse
theorem node02_0081Scan : node02_0081.scanTree (State.two 10000482803266770108 10000482804210531872)=some (State.two 10000488825794147373 10000488829789502500) := scan_node node01_0162Scan node01_0163Scan
theorem node02_0081Size : node02_0081.size=2048 := by
  change node01_0162.size+node01_0163.size=2048
  rw [node01_0162Size,node01_0163Size]

def node02_0082 : RankTree := .node 1024 node01_0164 node01_0165
theorem node02_0082Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0082 := ReverseTree.node node01_0164Reverse node01_0165Reverse
theorem node02_0082Scan : node02_0082.scanTree (State.two 10000488825794147373 10000488829789502500)=some (State.two 10000494760380850964 10000494762368268544) := scan_node node01_0164Scan node01_0165Scan
theorem node02_0082Size : node02_0082.size=2048 := by
  change node01_0164.size+node01_0165.size=2048
  rw [node01_0164Size,node01_0165Size]

def node02_0083 : RankTree := .node 1024 node01_0166 node01_0167
theorem node02_0083Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0083 := ReverseTree.node node01_0166Reverse node01_0167Reverse
theorem node02_0083Scan : node02_0083.scanTree (State.two 10000494760380850964 10000494762368268544)=some (State.two 10000500714216615328 10000500720247648900) := scan_node node01_0166Scan node01_0167Scan
theorem node02_0083Size : node02_0083.size=2048 := by
  change node01_0166.size+node01_0167.size=2048
  rw [node01_0166Size,node01_0167Size]

def node02_0084 : RankTree := .node 1024 node01_0168 node01_0169
theorem node02_0084Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0084 := ReverseTree.node node01_0168Reverse node01_0169Reverse
theorem node02_0084Scan : node02_0084.scanTree (State.two 10000500714216615328 10000500720247648900)=some (State.two 10000506744535217067 10000506747700675089) := scan_node node01_0168Scan node01_0169Scan
theorem node02_0084Size : node02_0084.size=2048 := by
  change node01_0168.size+node01_0169.size=2048
  rw [node01_0168Size,node01_0169Size]

def node02_0085 : RankTree := .node 1024 node01_0170 node01_0171
theorem node02_0085Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0085 := ReverseTree.node node01_0170Reverse node01_0171Reverse
theorem node02_0085Scan : node02_0085.scanTree (State.two 10000506744535217067 10000506747700675089)=some (State.two 10000512680284755841 10000512685215370584) := scan_node node01_0170Scan node01_0171Scan
theorem node02_0085Size : node02_0085.size=2048 := by
  change node01_0170.size+node01_0171.size=2048
  rw [node01_0170Size,node01_0171Size]

def node02_0086 : RankTree := .node 1024 node01_0172 node01_0173
theorem node02_0086Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0086 := ReverseTree.node node01_0172Reverse node01_0173Reverse
theorem node02_0086Scan : node02_0086.scanTree (State.two 10000512680284755841 10000512685215370584)=some (State.two 10000518642720608197 10000518644408565875) := scan_node node01_0172Scan node01_0173Scan
theorem node02_0086Size : node02_0086.size=2048 := by
  change node01_0172.size+node01_0173.size=2048
  rw [node01_0172Size,node01_0173Size]

def node02_0087 : RankTree := .node 1024 node01_0174 node01_0175
theorem node02_0087Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0087 := ReverseTree.node node01_0174Reverse node01_0175Reverse
theorem node02_0087Scan : node02_0087.scanTree (State.two 10000518642720608197 10000518644408565875)=some (State.two 10000524570757081201 10000524571784975125) := scan_node node01_0174Scan node01_0175Scan
theorem node02_0087Size : node02_0087.size=2048 := by
  change node01_0174.size+node01_0175.size=2048
  rw [node01_0174Size,node01_0175Size]

def node02_0088 : RankTree := .node 1024 node01_0176 node01_0177
theorem node02_0088Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0088 := ReverseTree.node node01_0176Reverse node01_0177Reverse
theorem node02_0088Scan : node02_0088.scanTree (State.two 10000524570757081201 10000524571784975125)=some (State.two 10000530567832543232 10000530571084335792) := scan_node node01_0176Scan node01_0177Scan
theorem node02_0088Size : node02_0088.size=2048 := by
  change node01_0176.size+node01_0177.size=2048
  rw [node01_0176Size,node01_0177Size]

def node02_0089 : RankTree := .node 1024 node01_0178 node01_0179
theorem node02_0089Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0089 := ReverseTree.node node01_0178Reverse node01_0179Reverse
theorem node02_0089Scan : node02_0089.scanTree (State.two 10000530567832543232 10000530571084335792)=some (State.two 10000536537133175049 10000536542765570592) := scan_node node01_0178Scan node01_0179Scan
theorem node02_0089Size : node02_0089.size=2048 := by
  change node01_0178.size+node01_0179.size=2048
  rw [node01_0178Size,node01_0179Size]

def node02_0090 : RankTree := .node 1024 node01_0180 node01_0181
theorem node02_0090Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0090 := ReverseTree.node node01_0180Reverse node01_0181Reverse
theorem node02_0090Scan : node02_0090.scanTree (State.two 10000536537133175049 10000536542765570592)=some (State.two 10000542507674452969 10000542513742947000) := scan_node node01_0180Scan node01_0181Scan
theorem node02_0090Size : node02_0090.size=2048 := by
  change node01_0180.size+node01_0181.size=2048
  rw [node01_0180Size,node01_0181Size]

def node02_0091 : RankTree := .node 1024 node01_0182 node01_0183
theorem node02_0091Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0091 := ReverseTree.node node01_0182Reverse node01_0183Reverse
theorem node02_0091Scan : node02_0091.scanTree (State.two 10000542507674452969 10000542513742947000)=some (State.two 10000548459243326884 10000548465568055641) := scan_node node01_0182Scan node01_0183Scan
theorem node02_0091Size : node02_0091.size=2048 := by
  change node01_0182.size+node01_0183.size=2048
  rw [node01_0182Size,node01_0183Size]

def node02_0092 : RankTree := .node 1024 node01_0184 node01_0185
theorem node02_0092Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0092 := ReverseTree.node node01_0184Reverse node01_0185Reverse
theorem node02_0092Scan : node02_0092.scanTree (State.two 10000548459243326884 10000548465568055641)=some (State.two 10000554421597294176 10000554423463433041) := scan_node node01_0184Scan node01_0185Scan
theorem node02_0092Size : node02_0092.size=2048 := by
  change node01_0184.size+node01_0185.size=2048
  rw [node01_0184Size,node01_0185Size]

def node02_0093 : RankTree := .node 1024 node01_0186 node01_0187
theorem node02_0093Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0093 := ReverseTree.node node01_0186Reverse node01_0187Reverse
theorem node02_0093Scan : node02_0093.scanTree (State.two 10000554421597294176 10000554423463433041)=some (State.two 10000560394010050225 10000560400334782756) := scan_node node01_0186Scan node01_0187Scan
theorem node02_0093Size : node02_0093.size=2048 := by
  change node01_0186.size+node01_0187.size=2048
  rw [node01_0186Size,node01_0187Size]

def node02_0094 : RankTree := .node 1024 node01_0188 node01_0189
theorem node02_0094Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0094 := ReverseTree.node node01_0188Reverse node01_0189Reverse
theorem node02_0094Scan : node02_0094.scanTree (State.two 10000560394010050225 10000560400334782756)=some (State.two 10000566345901279232 10000566351908980849) := scan_node node01_0188Scan node01_0189Scan
theorem node02_0094Size : node02_0094.size=2048 := by
  change node01_0188.size+node01_0189.size=2048
  rw [node01_0188Size,node01_0189Size]

def node02_0095 : RankTree := .node 1024 node01_0190 node01_0191
theorem node02_0095Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0095 := ReverseTree.node node01_0190Reverse node01_0191Reverse
theorem node02_0095Scan : node02_0095.scanTree (State.two 10000566345901279232 10000566351908980849)=some (State.two 10000572306856204500 10000572308693959212) := scan_node node01_0190Scan node01_0191Scan
theorem node02_0095Size : node02_0095.size=2048 := by
  change node01_0190.size+node01_0191.size=2048
  rw [node01_0190Size,node01_0191Size]

def node02_0096 : RankTree := .node 1024 node01_0192 node01_0193
theorem node02_0096Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0096 := ReverseTree.node node01_0192Reverse node01_0193Reverse
theorem node02_0096Scan : node02_0096.scanTree (State.two 10000572306856204500 10000572308693959212)=some (State.two 10000578313679555912 10000578315010455171) := scan_node node01_0192Scan node01_0193Scan
theorem node02_0096Size : node02_0096.size=2048 := by
  change node01_0192.size+node01_0193.size=2048
  rw [node01_0192Size,node01_0193Size]

def node02_0097 : RankTree := .node 1024 node01_0194 node01_0195
theorem node02_0097Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0097 := ReverseTree.node node01_0194Reverse node01_0195Reverse
theorem node02_0097Scan : node02_0097.scanTree (State.two 10000578313679555912 10000578315010455171)=some (State.two 10000584257306328125 10000584259910365464) := scan_node node01_0194Scan node01_0195Scan
theorem node02_0097Size : node02_0097.size=2048 := by
  change node01_0194.size+node01_0195.size=2048
  rw [node01_0194Size,node01_0195Size]

def node02_0098 : RankTree := .node 1024 node01_0196 node01_0197
theorem node02_0098Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0098 := ReverseTree.node node01_0196Reverse node01_0197Reverse
theorem node02_0098Scan : node02_0098.scanTree (State.two 10000584257306328125 10000584259910365464)=some (State.two 10000590227797778312 10000590234120386289) := scan_node node01_0196Scan node01_0197Scan
theorem node02_0098Size : node02_0098.size=2048 := by
  change node01_0196.size+node01_0197.size=2048
  rw [node01_0196Size,node01_0197Size]

def node02_0099 : RankTree := .node 1024 node01_0198 node01_0199
theorem node02_0099Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0099 := ReverseTree.node node01_0198Reverse node01_0199Reverse
theorem node02_0099Scan : node02_0099.scanTree (State.two 10000590227797778312 10000590234120386289)=some (State.two 10000596208085693056 10000596208886361000) := scan_node node01_0198Scan node01_0199Scan
theorem node02_0099Size : node02_0099.size=2048 := by
  change node01_0198.size+node01_0199.size=2048
  rw [node01_0198Size,node01_0199Size]

def node02_0100 : RankTree := .node 1024 node01_0200 node01_0201
theorem node02_0100Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0100 := ReverseTree.node node01_0200Reverse node01_0201Reverse
theorem node02_0100Scan : node02_0100.scanTree (State.two 10000596208085693056 10000596208886361000)=some (State.two 10000602164423598175 10000602167025610744) := scan_node node01_0200Scan node01_0201Scan
theorem node02_0100Size : node02_0100.size=2048 := by
  change node01_0200.size+node01_0201.size=2048
  rw [node01_0200Size,node01_0201Size]

def node02_0101 : RankTree := .node 1024 node01_0202 node01_0203
theorem node02_0101Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0101 := ReverseTree.node node01_0202Reverse node01_0203Reverse
theorem node02_0101Scan : node02_0101.scanTree (State.two 10000602164423598175 10000602167025610744)=some (State.two 10000608088874925636 10000608095199673249) := scan_node node01_0202Scan node01_0203Scan
theorem node02_0101Size : node02_0101.size=2048 := by
  change node01_0202.size+node01_0203.size=2048
  rw [node01_0202Size,node01_0203Size]

def node02_0102 : RankTree := .node 1024 node01_0204 node01_0205
theorem node02_0102Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0102 := ReverseTree.node node01_0204Reverse node01_0205Reverse
theorem node02_0102Scan : node02_0102.scanTree (State.two 10000608088874925636 10000608095199673249)=some (State.two 10000614038166420768 10000614040463314009) := scan_node node01_0204Scan node01_0205Scan
theorem node02_0102Size : node02_0102.size=2048 := by
  change node01_0204.size+node01_0205.size=2048
  rw [node01_0204Size,node01_0205Size]

def node02_0103 : RankTree := .node 1024 node01_0206 node01_0207
theorem node02_0103Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0103 := ReverseTree.node node01_0206Reverse node01_0207Reverse
theorem node02_0103Scan : node02_0103.scanTree (State.two 10000614038166420768 10000614040463314009)=some (State.two 10000619947780213761 10000619954104965124) := scan_node node01_0206Scan node01_0207Scan
theorem node02_0103Size : node02_0103.size=2048 := by
  change node01_0206.size+node01_0207.size=2048
  rw [node01_0206Size,node01_0207Size]

def node02_0104 : RankTree := .node 1024 node01_0208 node01_0209
theorem node02_0104Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0104 := ReverseTree.node node01_0208Reverse node01_0209Reverse
theorem node02_0104Scan : node02_0104.scanTree (State.two 10000619947780213761 10000619954104965124)=some (State.two 10000625996441644416 10000626000568183044) := scan_node node01_0208Scan node01_0209Scan
theorem node02_0104Size : node02_0104.size=2048 := by
  change node01_0208.size+node01_0209.size=2048
  rw [node01_0208Size,node01_0209Size]

def node02_0105 : RankTree := .node 1024 node01_0210 node01_0211
theorem node02_0105Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0105 := ReverseTree.node node01_0210Reverse node01_0211Reverse
theorem node02_0105Scan : node02_0105.scanTree (State.two 10000625996441644416 10000626000568183044)=some (State.two 10000631988465312500 10000631990110432225) := scan_node node01_0210Scan node01_0211Scan
theorem node02_0105Size : node02_0105.size=2048 := by
  change node01_0210.size+node01_0211.size=2048
  rw [node01_0210Size,node01_0211Size]

def node02_0106 : RankTree := .node 1024 node01_0212 node01_0213
theorem node02_0106Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0106 := ReverseTree.node node01_0212Reverse node01_0213Reverse
theorem node02_0106Scan : node02_0106.scanTree (State.two 10000631988465312500 10000631990110432225)=some (State.two 10000637955898094408 10000637960680203841) := scan_node node01_0212Scan node01_0213Scan
theorem node02_0106Size : node02_0106.size=2048 := by
  change node01_0212.size+node01_0213.size=2048
  rw [node01_0212Size,node01_0213Size]

def node02_0107 : RankTree := .node 1024 node01_0214 node01_0215
theorem node02_0107Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0107 := ReverseTree.node node01_0214Reverse node01_0215Reverse
theorem node02_0107Scan : node02_0107.scanTree (State.two 10000637955898094408 10000637960680203841)=some (State.two 10000643880653686225 10000643886978445156) := scan_node node01_0214Scan node01_0215Scan
theorem node02_0107Size : node02_0107.size=2048 := by
  change node01_0214.size+node01_0215.size=2048
  rw [node01_0214Size,node01_0215Size]

def node02_0108 : RankTree := .node 1024 node01_0216 node01_0217
theorem node02_0108Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0108 := ReverseTree.node node01_0216Reverse node01_0217Reverse
theorem node02_0108Scan : node02_0108.scanTree (State.two 10000643880653686225 10000643886978445156)=some (State.two 10000649825927964025 10000649832252724836) := scan_node node01_0216Scan node01_0217Scan
theorem node02_0108Size : node02_0108.size=2048 := by
  change node01_0216.size+node01_0217.size=2048
  rw [node01_0216Size,node01_0217Size]

def node02_0109 : RankTree := .node 1024 node01_0218 node01_0219
theorem node02_0109Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0109 := ReverseTree.node node01_0218Reverse node01_0219Reverse
theorem node02_0109Scan : node02_0109.scanTree (State.two 10000649825927964025 10000649832252724836)=some (State.two 10000655821802110609 10000655827131380000) := scan_node node01_0218Scan node01_0219Scan
theorem node02_0109Size : node02_0109.size=2048 := by
  change node01_0218.size+node01_0219.size=2048
  rw [node01_0218Size,node01_0219Size]

def node02_0110 : RankTree := .node 1024 node01_0220 node01_0221
theorem node02_0110Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0110 := ReverseTree.node node01_0220Reverse node01_0221Reverse
theorem node02_0110Scan : node02_0110.scanTree (State.two 10000655821802110609 10000655827131380000)=some (State.two 10000661765501831472 10000661766323554592) := scan_node node01_0220Scan node01_0221Scan
theorem node02_0110Size : node02_0110.size=2048 := by
  change node01_0220.size+node01_0221.size=2048
  rw [node01_0220Size,node01_0221Size]

def node02_0111 : RankTree := .node 1024 node01_0222 node01_0223
theorem node02_0111Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0111 := ReverseTree.node node01_0222Reverse node01_0223Reverse
theorem node02_0111Scan : node02_0111.scanTree (State.two 10000661765501831472 10000661766323554592)=some (State.two 10000667718684298756 10000667719659377651) := scan_node node01_0222Scan node01_0223Scan
theorem node02_0111Size : node02_0111.size=2048 := by
  change node01_0222.size+node01_0223.size=2048
  rw [node01_0222Size,node01_0223Size]

def node02_0112 : RankTree := .node 1024 node01_0224 node01_0225
theorem node02_0112Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0112 := ReverseTree.node node01_0224Reverse node01_0225Reverse
theorem node02_0112Scan : node02_0112.scanTree (State.two 10000667718684298756 10000667719659377651)=some (State.two 10000673682161930136 10000673682939967329) := scan_node node01_0224Scan node01_0225Scan
theorem node02_0112Size : node02_0112.size=2048 := by
  change node01_0224.size+node01_0225.size=2048
  rw [node01_0224Size,node01_0225Size]

def node02_0113 : RankTree := .node 1024 node01_0226 node01_0227
theorem node02_0113Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0113 := ReverseTree.node node01_0226Reverse node01_0227Reverse
theorem node02_0113Scan : node02_0113.scanTree (State.two 10000673682161930136 10000673682939967329)=some (State.two 10000679643765630000 10000679647197414400) := scan_node node01_0226Scan node01_0227Scan
theorem node02_0113Size : node02_0113.size=2048 := by
  change node01_0226.size+node01_0227.size=2048
  rw [node01_0226Size,node01_0227Size]

def node02_0114 : RankTree := .node 1024 node01_0228 node01_0229
theorem node02_0114Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0114 := ReverseTree.node node01_0228Reverse node01_0229Reverse
theorem node02_0114Scan : node02_0114.scanTree (State.two 10000679643765630000 10000679647197414400)=some (State.two 10000685612555673800 10000685613012562367) := scan_node node01_0228Scan node01_0229Scan
theorem node02_0114Size : node02_0114.size=2048 := by
  change node01_0228.size+node01_0229.size=2048
  rw [node01_0228Size,node01_0229Size]

def node02_0115 : RankTree := .node 1024 node01_0230 node01_0231
theorem node02_0115Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0115 := ReverseTree.node node01_0230Reverse node01_0231Reverse
theorem node02_0115Scan : node02_0115.scanTree (State.two 10000685612555673800 10000685613012562367)=some (State.two 10000691531444226001 10000691533867530528) := scan_node node01_0230Scan node01_0231Scan
theorem node02_0115Size : node02_0115.size=2048 := by
  change node01_0230.size+node01_0231.size=2048
  rw [node01_0230Size,node01_0231Size]

def node02_0116 : RankTree := .node 1024 node01_0232 node01_0233
theorem node02_0116Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0116 := ReverseTree.node node01_0232Reverse node01_0233Reverse
theorem node02_0116Scan : node02_0116.scanTree (State.two 10000691531444226001 10000691533867530528)=some (State.two 10000697473070307872 10000697476732667721) := scan_node node01_0232Scan node01_0233Scan
theorem node02_0116Size : node02_0116.size=2048 := by
  change node01_0232.size+node01_0233.size=2048
  rw [node01_0232Size,node01_0233Size]

def node02_0117 : RankTree := .node 1024 node01_0234 node01_0235
theorem node02_0117Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0117 := ReverseTree.node node01_0234Reverse node01_0235Reverse
theorem node02_0117Scan : node02_0117.scanTree (State.two 10000697473070307872 10000697476732667721)=some (State.two 10000703483831540768 10000703485267086636) := scan_node node01_0234Scan node01_0235Scan
theorem node02_0117Size : node02_0117.size=2048 := by
  change node01_0234.size+node01_0235.size=2048
  rw [node01_0234Size,node01_0235Size]

def node02_0118 : RankTree := .node 1024 node01_0236 node01_0237
theorem node02_0118Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0118 := ReverseTree.node node01_0236Reverse node01_0237Reverse
theorem node02_0118Scan : node02_0118.scanTree (State.two 10000703483831540768 10000703485267086636)=some (State.two 10000709458816223232 10000709461223558343) := scan_node node01_0236Scan node01_0237Scan
theorem node02_0118Size : node02_0118.size=2048 := by
  change node01_0236.size+node01_0237.size=2048
  rw [node01_0236Size,node01_0237Size]

def node02_0119 : RankTree := .node 1024 node01_0238 node01_0239
theorem node02_0119Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0119 := ReverseTree.node node01_0238Reverse node01_0239Reverse
theorem node02_0119Scan : node02_0119.scanTree (State.two 10000709458816223232 10000709461223558343)=some (State.two 10000715375856411361 10000715380135139528) := scan_node node01_0238Scan node01_0239Scan
theorem node02_0119Size : node02_0119.size=2048 := by
  change node01_0238.size+node01_0239.size=2048
  rw [node01_0238Size,node01_0239Size]

def node02_0120 : RankTree := .node 1024 node01_0240 node01_0241
theorem node02_0120Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0120 := ReverseTree.node node01_0240Reverse node01_0241Reverse
theorem node02_0120Scan : node02_0120.scanTree (State.two 10000715375856411361 10000715380135139528)=some (State.two 10000721337999246144 10000721340126290944) := scan_node node01_0240Scan node01_0241Scan
theorem node02_0120Size : node02_0120.size=2048 := by
  change node01_0240.size+node01_0241.size=2048
  rw [node01_0240Size,node01_0241Size]

def node02_0121 : RankTree := .node 1024 node01_0242 node01_0243
theorem node02_0121Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0121 := ReverseTree.node node01_0242Reverse node01_0243Reverse
theorem node02_0121Scan : node02_0121.scanTree (State.two 10000721337999246144 10000721340126290944)=some (State.two 10000727301483568800 10000727304397949025) := scan_node node01_0242Scan node01_0243Scan
theorem node02_0121Size : node02_0121.size=2048 := by
  change node01_0242.size+node01_0243.size=2048
  rw [node01_0242Size,node01_0243Size]

def node02_0122 : RankTree := .node 1024 node01_0244 node01_0245
theorem node02_0122Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0122 := ReverseTree.node node01_0244Reverse node01_0245Reverse
theorem node02_0122Scan : node02_0122.scanTree (State.two 10000727301483568800 10000727304397949025)=some (State.two 10000733266233410400 10000733268671385604) := scan_node node01_0244Scan node01_0245Scan
theorem node02_0122Size : node02_0122.size=2048 := by
  change node01_0244.size+node01_0245.size=2048
  rw [node01_0244Size,node01_0245Size]

def node02_0123 : RankTree := .node 1024 node01_0246 node01_0247
theorem node02_0123Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0123 := ReverseTree.node node01_0246Reverse node01_0247Reverse
theorem node02_0123Scan : node02_0123.scanTree (State.two 10000733266233410400 10000733268671385604)=some (State.two 10000739283544913401 10000739289869702500) := scan_node node01_0246Scan node01_0247Scan
theorem node02_0123Size : node02_0123.size=2048 := by
  change node01_0246.size+node01_0247.size=2048
  rw [node01_0246Size,node01_0247Size]

def node02_0124 : RankTree := .node 1024 node01_0248 node01_0249
theorem node02_0124Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0124 := ReverseTree.node node01_0248Reverse node01_0249Reverse
theorem node02_0124Scan : node02_0124.scanTree (State.two 10000739283544913401 10000739289869702500)=some (State.two 10000745222522758144 10000745228847549121) := scan_node node01_0248Scan node01_0249Scan
theorem node02_0124Size : node02_0124.size=2048 := by
  change node01_0248.size+node01_0249.size=2048
  rw [node01_0248Size,node01_0249Size]

def node02_0125 : RankTree := .node 1024 node01_0250 node01_0251
theorem node02_0125Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0125 := ReverseTree.node node01_0250Reverse node01_0251Reverse
theorem node02_0125Scan : node02_0125.scanTree (State.two 10000745222522758144 10000745228847549121)=some (State.two 10000751189845217283 10000751192074883783) := scan_node node01_0250Scan node01_0251Scan
theorem node02_0125Size : node02_0125.size=2048 := by
  change node01_0250.size+node01_0251.size=2048
  rw [node01_0250Size,node01_0251Size]

def node02_0126 : RankTree := .node 1024 node01_0252 node01_0253
theorem node02_0126Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0126 := ReverseTree.node node01_0252Reverse node01_0253Reverse
theorem node02_0126Scan : node02_0126.scanTree (State.two 10000751189845217283 10000751192074883783)=some (State.two 10000757151082095876 10000757151422612768) := scan_node node01_0252Scan node01_0253Scan
theorem node02_0126Size : node02_0126.size=2048 := by
  change node01_0252.size+node01_0253.size=2048
  rw [node01_0252Size,node01_0253Size]

def node02_0127 : RankTree := .node 1024 node01_0254 node01_0255
theorem node02_0127Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0127 := ReverseTree.node node01_0254Reverse node01_0255Reverse
theorem node02_0127Scan : node02_0127.scanTree (State.two 10000757151082095876 10000757151422612768)=some (State.two 10000763108534100872 10000763108843203125) := scan_node node01_0254Scan node01_0255Scan
theorem node02_0127Size : node02_0127.size=2048 := by
  change node01_0254.size+node01_0255.size=2048
  rw [node01_0254Size,node01_0255Size]

end Erdos938Finite.Data
