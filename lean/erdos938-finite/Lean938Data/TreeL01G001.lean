import Lean938Data.TreeL00G002
import Lean938Data.TreeL00G003

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node01_0064 : RankTree := .node 512 node00_0128 node00_0129
theorem node01_0064Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0064 := ReverseTree.node node00_0128Reverse node00_0129Reverse
theorem node01_0064Scan : node01_0064.scanTree (State.two 10000190748433152400 10000190750926408832)=some (State.two 10000193727327340681 10000193727528989568) := scan_node node00_0128Scan node00_0129Scan
theorem node01_0064Size : node01_0064.size=1024 := by
  change node00_0128.size+node00_0129.size=1024
  rw [node00_0128Size,node00_0129Size]

def node01_0065 : RankTree := .node 512 node00_0130 node00_0131
theorem node01_0065Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0065 := ReverseTree.node node00_0130Reverse node00_0131Reverse
theorem node01_0065Scan : node01_0065.scanTree (State.two 10000193727327340681 10000193727528989568)=some (State.two 10000196654203042592 10000196655625032516) := scan_node node00_0130Scan node00_0131Scan
theorem node01_0065Size : node01_0065.size=1024 := by
  change node00_0130.size+node00_0131.size=1024
  rw [node00_0130Size,node00_0131Size]

def node01_0066 : RankTree := .node 512 node00_0132 node00_0133
theorem node01_0066Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0066 := ReverseTree.node node00_0132Reverse node00_0133Reverse
theorem node01_0066Scan : node01_0066.scanTree (State.two 10000196654203042592 10000196655625032516)=some (State.two 10000199659508180000 10000199659818574441) := scan_node node00_0132Scan node00_0133Scan
theorem node01_0066Size : node01_0066.size=1024 := by
  change node00_0132.size+node00_0133.size=1024
  rw [node00_0132Size,node00_0133Size]

def node01_0067 : RankTree := .node 512 node00_0134 node00_0135
theorem node01_0067Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0067 := ReverseTree.node node00_0134Reverse node00_0135Reverse
theorem node01_0067Scan : node01_0067.scanTree (State.two 10000199659508180000 10000199659818574441)=some (State.two 10000202671937193283 10000202673578565375) := scan_node node00_0134Scan node00_0135Scan
theorem node01_0067Size : node01_0067.size=1024 := by
  change node00_0134.size+node00_0135.size=1024
  rw [node00_0134Size,node00_0135Size]

def node01_0068 : RankTree := .node 512 node00_0136 node00_0137
theorem node01_0068Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0068 := ReverseTree.node node00_0136Reverse node00_0137Reverse
theorem node01_0068Scan : node01_0068.scanTree (State.two 10000202671937193283 10000202673578565375)=some (State.two 10000205670119809568 10000205674531632400) := scan_node node00_0136Scan node00_0137Scan
theorem node01_0068Size : node01_0068.size=1024 := by
  change node00_0136.size+node00_0137.size=1024
  rw [node00_0136Size,node00_0137Size]

def node01_0069 : RankTree := .node 512 node00_0138 node00_0139
theorem node01_0069Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0069 := ReverseTree.node node00_0138Reverse node00_0139Reverse
theorem node01_0069Scan : node01_0069.scanTree (State.two 10000205670119809568 10000205674531632400)=some (State.two 10000208635047978336 10000208635724691648) := scan_node node00_0138Scan node00_0139Scan
theorem node01_0069Size : node01_0069.size=1024 := by
  change node00_0138.size+node00_0139.size=1024
  rw [node00_0138Size,node00_0139Size]

def node01_0070 : RankTree := .node 512 node00_0140 node00_0141
theorem node01_0070Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0070 := ReverseTree.node node00_0140Reverse node00_0141Reverse
theorem node01_0070Scan : node01_0070.scanTree (State.two 10000208635047978336 10000208635724691648)=some (State.two 10000211637044580343 10000211638649521129) := scan_node node00_0140Scan node00_0141Scan
theorem node01_0070Size : node01_0070.size=1024 := by
  change node00_0140.size+node00_0141.size=1024
  rw [node00_0140Size,node00_0141Size]

def node01_0071 : RankTree := .node 512 node00_0142 node00_0143
theorem node01_0071Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0071 := ReverseTree.node node00_0142Reverse node00_0143Reverse
theorem node01_0071Scan : node01_0071.scanTree (State.two 10000211637044580343 10000211638649521129)=some (State.two 10000214623871444025 10000214630196067216) := scan_node node00_0142Scan node00_0143Scan
theorem node01_0071Size : node01_0071.size=1024 := by
  change node00_0142.size+node00_0143.size=1024
  rw [node00_0142Size,node00_0143Size]

def node01_0072 : RankTree := .node 512 node00_0144 node00_0145
theorem node01_0072Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0072 := ReverseTree.node node00_0144Reverse node00_0145Reverse
theorem node01_0072Scan : node01_0072.scanTree (State.two 10000214623871444025 10000214630196067216)=some (State.two 10000217634392309041 10000217637682272200) := scan_node node00_0144Scan node00_0145Scan
theorem node01_0072Size : node01_0072.size=1024 := by
  change node00_0144.size+node00_0145.size=1024
  rw [node00_0144Size,node00_0145Size]

def node01_0073 : RankTree := .node 512 node00_0146 node00_0147
theorem node01_0073Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0073 := ReverseTree.node node00_0146Reverse node00_0147Reverse
theorem node01_0073Scan : node01_0073.scanTree (State.two 10000217634392309041 10000217637682272200)=some (State.two 10000220642990562632 10000220643195271875) := scan_node node00_0146Scan node00_0147Scan
theorem node01_0073Size : node01_0073.size=1024 := by
  change node00_0146.size+node00_0147.size=1024
  rw [node00_0146Size,node00_0147Size]

def node01_0074 : RankTree := .node 512 node00_0148 node00_0149
theorem node01_0074Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0074 := ReverseTree.node node00_0148Reverse node00_0149Reverse
theorem node01_0074Scan : node01_0074.scanTree (State.two 10000220642990562632 10000220643195271875)=some (State.two 10000223612521816968 10000223613872655632) := scan_node node00_0148Scan node00_0149Scan
theorem node01_0074Size : node01_0074.size=1024 := by
  change node00_0148.size+node00_0149.size=1024
  rw [node00_0148Size,node00_0149Size]

def node01_0075 : RankTree := .node 512 node00_0150 node00_0151
theorem node01_0075Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0075 := ReverseTree.node node00_0150Reverse node00_0151Reverse
theorem node01_0075Scan : node01_0075.scanTree (State.two 10000223612521816968 10000223613872655632)=some (State.two 10000226578527866709 10000226579310905292) := scan_node node00_0150Scan node00_0151Scan
theorem node01_0075Size : node01_0075.size=1024 := by
  change node00_0150.size+node00_0151.size=1024
  rw [node00_0150Size,node00_0151Size]

def node01_0076 : RankTree := .node 512 node00_0152 node00_0153
theorem node01_0076Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0076 := ReverseTree.node node00_0152Reverse node00_0153Reverse
theorem node01_0076Scan : node01_0076.scanTree (State.two 10000226578527866709 10000226579310905292)=some (State.two 10000229562085288000 10000229562636997849) := scan_node node00_0152Scan node00_0153Scan
theorem node01_0076Size : node01_0076.size=1024 := by
  change node00_0152.size+node00_0153.size=1024
  rw [node00_0152Size,node00_0153Size]

def node01_0077 : RankTree := .node 512 node00_0154 node00_0155
theorem node01_0077Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0077 := ReverseTree.node node00_0154Reverse node00_0155Reverse
theorem node01_0077Scan : node01_0077.scanTree (State.two 10000229562085288000 10000229562636997849)=some (State.two 10000232535211500125 10000232535212338329) := scan_node node00_0154Scan node00_0155Scan
theorem node01_0077Size : node01_0077.size=1024 := by
  change node00_0154.size+node00_0155.size=1024
  rw [node00_0154Size,node00_0155Size]

def node01_0078 : RankTree := .node 512 node00_0156 node00_0157
theorem node01_0078Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0078 := ReverseTree.node node00_0156Reverse node00_0157Reverse
theorem node01_0078Scan : node01_0078.scanTree (State.two 10000232535211500125 10000232535212338329)=some (State.two 10000235457191082321 10000235463515712100) := scan_node node00_0156Scan node00_0157Scan
theorem node01_0078Size : node01_0078.size=1024 := by
  change node00_0156.size+node00_0157.size=1024
  rw [node00_0156Size,node00_0157Size]

def node01_0079 : RankTree := .node 512 node00_0158 node00_0159
theorem node01_0079Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0079 := ReverseTree.node node00_0158Reverse node00_0159Reverse
theorem node01_0079Scan : node01_0079.scanTree (State.two 10000235457191082321 10000235463515712100)=some (State.two 10000238478073459200 10000238480364344689) := scan_node node00_0158Scan node00_0159Scan
theorem node01_0079Size : node01_0079.size=1024 := by
  change node00_0158.size+node00_0159.size=1024
  rw [node00_0158Size,node00_0159Size]

def node01_0080 : RankTree := .node 512 node00_0160 node00_0161
theorem node01_0080Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0080 := ReverseTree.node node00_0160Reverse node00_0161Reverse
theorem node01_0080Scan : node01_0080.scanTree (State.two 10000238478073459200 10000238480364344689)=some (State.two 10000241446616378896 10000241447332086936) := scan_node node00_0160Scan node00_0161Scan
theorem node01_0080Size : node01_0080.size=1024 := by
  change node00_0160.size+node00_0161.size=1024
  rw [node00_0160Size,node00_0161Size]

def node01_0081 : RankTree := .node 512 node00_0162 node00_0163
theorem node01_0081Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0081 := ReverseTree.node node00_0162Reverse node00_0163Reverse
theorem node01_0081Scan : node01_0081.scanTree (State.two 10000241446616378896 10000241447332086936)=some (State.two 10000244419193485636 10000244421819426456) := scan_node node00_0162Scan node00_0163Scan
theorem node01_0081Size : node01_0081.size=1024 := by
  change node00_0162.size+node00_0163.size=1024
  rw [node00_0162Size,node00_0163Size]

def node01_0082 : RankTree := .node 512 node00_0164 node00_0165
theorem node01_0082Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0082 := ReverseTree.node node00_0164Reverse node00_0165Reverse
theorem node01_0082Scan : node01_0082.scanTree (State.two 10000244419193485636 10000244421819426456)=some (State.two 10000247372797133529 10000247374062483669) := scan_node node00_0164Scan node00_0165Scan
theorem node01_0082Size : node01_0082.size=1024 := by
  change node00_0164.size+node00_0165.size=1024
  rw [node00_0164Size,node00_0165Size]

def node01_0083 : RankTree := .node 512 node00_0166 node00_0167
theorem node01_0083Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0083 := ReverseTree.node node00_0166Reverse node00_0167Reverse
theorem node01_0083Scan : node01_0083.scanTree (State.two 10000247372797133529 10000247374062483669)=some (State.two 10000250383322928001 10000250387277704116) := scan_node node00_0166Scan node00_0167Scan
theorem node01_0083Size : node01_0083.size=1024 := by
  change node00_0166.size+node00_0167.size=1024
  rw [node00_0166Size,node00_0167Size]

def node01_0084 : RankTree := .node 512 node00_0168 node00_0169
theorem node01_0084Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0084 := ReverseTree.node node00_0168Reverse node00_0169Reverse
theorem node01_0084Scan : node01_0084.scanTree (State.two 10000250383322928001 10000250387277704116)=some (State.two 10000253391111644616 10000253393849175625) := scan_node node00_0168Scan node00_0169Scan
theorem node01_0084Size : node01_0084.size=1024 := by
  change node00_0168.size+node00_0169.size=1024
  rw [node00_0168Size,node00_0169Size]

def node01_0085 : RankTree := .node 512 node00_0170 node00_0171
theorem node01_0085Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0085 := ReverseTree.node node00_0170Reverse node00_0171Reverse
theorem node01_0085Scan : node01_0085.scanTree (State.two 10000253391111644616 10000253393849175625)=some (State.two 10000256374724408793 10000256379077330809) := scan_node node00_0170Scan node00_0171Scan
theorem node01_0085Size : node01_0085.size=1024 := by
  change node00_0170.size+node00_0171.size=1024
  rw [node00_0170Size,node00_0171Size]

def node01_0086 : RankTree := .node 512 node00_0172 node00_0173
theorem node01_0086Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0086 := ReverseTree.node node00_0172Reverse node00_0173Reverse
theorem node01_0086Scan : node01_0086.scanTree (State.two 10000256374724408793 10000256379077330809)=some (State.two 10000259377153524324 10000259377336101888) := scan_node node00_0172Scan node00_0173Scan
theorem node01_0086Size : node01_0086.size=1024 := by
  change node00_0172.size+node00_0173.size=1024
  rw [node00_0172Size,node00_0173Size]

def node01_0087 : RankTree := .node 512 node00_0174 node00_0175
theorem node01_0087Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0087 := ReverseTree.node node00_0174Reverse node00_0175Reverse
theorem node01_0087Scan : node01_0087.scanTree (State.two 10000259377153524324 10000259377336101888)=some (State.two 10000262381158169316 10000262387482807609) := scan_node node00_0174Scan node00_0175Scan
theorem node01_0087Size : node01_0087.size=1024 := by
  change node00_0174.size+node00_0175.size=1024
  rw [node00_0174Size,node00_0175Size]

def node01_0088 : RankTree := .node 512 node00_0176 node00_0177
theorem node01_0088Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0088 := ReverseTree.node node00_0176Reverse node00_0177Reverse
theorem node01_0088Scan : node01_0088.scanTree (State.two 10000262381158169316 10000262387482807609)=some (State.two 10000265391408681675 10000265391686222884) := scan_node node00_0176Scan node00_0177Scan
theorem node01_0088Size : node01_0088.size=1024 := by
  change node00_0176.size+node00_0177.size=1024
  rw [node00_0176Size,node00_0177Size]

def node01_0089 : RankTree := .node 512 node00_0178 node00_0179
theorem node01_0089Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0089 := ReverseTree.node node00_0178Reverse node00_0179Reverse
theorem node01_0089Scan : node01_0089.scanTree (State.two 10000265391408681675 10000265391686222884)=some (State.two 10000268364266888464 10000268364377093913) := scan_node node00_0178Scan node00_0179Scan
theorem node01_0089Size : node01_0089.size=1024 := by
  change node00_0178.size+node00_0179.size=1024
  rw [node00_0178Size,node00_0179Size]

def node01_0090 : RankTree := .node 512 node00_0180 node00_0181
theorem node01_0090Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0090 := ReverseTree.node node00_0180Reverse node00_0181Reverse
theorem node01_0090Scan : node01_0090.scanTree (State.two 10000268364266888464 10000268364377093913)=some (State.two 10000271292575508025 10000271298900149136) := scan_node node00_0180Scan node00_0181Scan
theorem node01_0090Size : node01_0090.size=1024 := by
  change node00_0180.size+node00_0181.size=1024
  rw [node00_0180Size,node00_0181Size]

def node01_0091 : RankTree := .node 512 node00_0182 node00_0183
theorem node01_0091Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0091 := ReverseTree.node node00_0182Reverse node00_0183Reverse
theorem node01_0091Scan : node01_0091.scanTree (State.two 10000271292575508025 10000271298900149136)=some (State.two 10000274322078829156 10000274325751808000) := scan_node node00_0182Scan node00_0183Scan
theorem node01_0091Size : node01_0091.size=1024 := by
  change node00_0182.size+node00_0183.size=1024
  rw [node00_0182Size,node00_0183Size]

def node01_0092 : RankTree := .node 512 node00_0184 node00_0185
theorem node01_0092Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0092 := ReverseTree.node node00_0184Reverse node00_0185Reverse
theorem node01_0092Scan : node01_0092.scanTree (State.two 10000274322078829156 10000274325751808000)=some (State.two 10000277294660822016 10000277295641244500) := scan_node node00_0184Scan node00_0185Scan
theorem node01_0092Size : node01_0092.size=1024 := by
  change node00_0184.size+node00_0185.size=1024
  rw [node00_0184Size,node00_0185Size]

def node01_0093 : RankTree := .node 512 node00_0186 node00_0187
theorem node01_0093Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0093 := ReverseTree.node node00_0186Reverse node00_0187Reverse
theorem node01_0093Scan : node01_0093.scanTree (State.two 10000277294660822016 10000277295641244500)=some (State.two 10000280278710879408 10000280279892544576) := scan_node node00_0186Scan node00_0187Scan
theorem node01_0093Size : node01_0093.size=1024 := by
  change node00_0186.size+node00_0187.size=1024
  rw [node00_0186Size,node00_0187Size]

def node01_0094 : RankTree := .node 512 node00_0188 node00_0189
theorem node01_0094Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0094 := ReverseTree.node node00_0188Reverse node00_0189Reverse
theorem node01_0094Scan : node01_0094.scanTree (State.two 10000280278710879408 10000280279892544576)=some (State.two 10000283253682650632 10000283258800067809) := scan_node node00_0188Scan node00_0189Scan
theorem node01_0094Size : node01_0094.size=1024 := by
  change node00_0188.size+node00_0189.size=1024
  rw [node00_0188Size,node00_0189Size]

def node01_0095 : RankTree := .node 512 node00_0190 node00_0191
theorem node01_0095Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0095 := ReverseTree.node node00_0190Reverse node00_0191Reverse
theorem node01_0095Scan : node01_0095.scanTree (State.two 10000283253682650632 10000283258800067809)=some (State.two 10000286278437065000 10000286281980555625) := scan_node node00_0190Scan node00_0191Scan
theorem node01_0095Size : node01_0095.size=1024 := by
  change node00_0190.size+node00_0191.size=1024
  rw [node00_0190Size,node00_0191Size]

def node01_0096 : RankTree := .node 512 node00_0192 node00_0193
theorem node01_0096Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0096 := ReverseTree.node node00_0192Reverse node00_0193Reverse
theorem node01_0096Scan : node01_0096.scanTree (State.two 10000286278437065000 10000286281980555625)=some (State.two 10000289264319402248 10000289267213619609) := scan_node node00_0192Scan node00_0193Scan
theorem node01_0096Size : node01_0096.size=1024 := by
  change node00_0192.size+node00_0193.size=1024
  rw [node00_0192Size,node00_0193Size]

def node01_0097 : RankTree := .node 512 node00_0194 node00_0195
theorem node01_0097Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0097 := ReverseTree.node node00_0194Reverse node00_0195Reverse
theorem node01_0097Scan : node01_0097.scanTree (State.two 10000289264319402248 10000289267213619609)=some (State.two 10000292276993030429 10000292277745720129) := scan_node node00_0194Scan node00_0195Scan
theorem node01_0097Size : node01_0097.size=1024 := by
  change node00_0194.size+node00_0195.size=1024
  rw [node00_0194Size,node00_0195Size]

def node01_0098 : RankTree := .node 512 node00_0196 node00_0197
theorem node01_0098Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0098 := ReverseTree.node node00_0196Reverse node00_0197Reverse
theorem node01_0098Scan : node01_0098.scanTree (State.two 10000292276993030429 10000292277745720129)=some (State.two 10000295262979679025 10000295264615674032) := scan_node node00_0196Scan node00_0197Scan
theorem node01_0098Size : node01_0098.size=1024 := by
  change node00_0196.size+node00_0197.size=1024
  rw [node00_0196Size,node00_0197Size]

def node01_0099 : RankTree := .node 512 node00_0198 node00_0199
theorem node01_0099Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0099 := ReverseTree.node node00_0198Reverse node00_0199Reverse
theorem node01_0099Scan : node01_0099.scanTree (State.two 10000295262979679025 10000295264615674032)=some (State.two 10000298229240134596 10000298235564784225) := scan_node node00_0198Scan node00_0199Scan
theorem node01_0099Size : node01_0099.size=1024 := by
  change node00_0198.size+node00_0199.size=1024
  rw [node00_0198Size,node00_0199Size]

def node01_0100 : RankTree := .node 512 node00_0200 node00_0201
theorem node01_0100Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0100 := ReverseTree.node node00_0200Reverse node00_0201Reverse
theorem node01_0100Scan : node01_0100.scanTree (State.two 10000298229240134596 10000298235564784225)=some (State.two 10000301193399114857 10000301195501030089) := scan_node node00_0200Scan node00_0201Scan
theorem node01_0100Size : node01_0100.size=1024 := by
  change node00_0200.size+node00_0201.size=1024
  rw [node00_0200Size,node00_0201Size]

def node01_0101 : RankTree := .node 512 node00_0202 node00_0203
theorem node01_0101Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0101 := ReverseTree.node node00_0202Reverse node00_0203Reverse
theorem node01_0101Scan : node01_0101.scanTree (State.two 10000301193399114857 10000301195501030089)=some (State.two 10000304168087017009 10000304170717921875) := scan_node node00_0202Scan node00_0203Scan
theorem node01_0101Size : node01_0101.size=1024 := by
  change node00_0202.size+node00_0203.size=1024
  rw [node00_0202Size,node00_0203Size]

def node01_0102 : RankTree := .node 512 node00_0204 node00_0205
theorem node01_0102Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0102 := ReverseTree.node node00_0204Reverse node00_0205Reverse
theorem node01_0102Scan : node01_0102.scanTree (State.two 10000304168087017009 10000304170717921875)=some (State.two 10000307135241127712 10000307135983392000) := scan_node node00_0204Scan node00_0205Scan
theorem node01_0102Size : node01_0102.size=1024 := by
  change node00_0204.size+node00_0205.size=1024
  rw [node00_0204Size,node00_0205Size]

def node01_0103 : RankTree := .node 512 node00_0206 node00_0207
theorem node01_0103Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0103 := ReverseTree.node node00_0206Reverse node00_0207Reverse
theorem node01_0103Scan : node01_0103.scanTree (State.two 10000307135241127712 10000307135983392000)=some (State.two 10000310110760048625 10000310113260316249) := scan_node node00_0206Scan node00_0207Scan
theorem node01_0103Size : node01_0103.size=1024 := by
  change node00_0206.size+node00_0207.size=1024
  rw [node00_0206Size,node00_0207Size]

def node01_0104 : RankTree := .node 512 node00_0208 node00_0209
theorem node01_0104Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0104 := ReverseTree.node node00_0208Reverse node00_0209Reverse
theorem node01_0104Scan : node01_0104.scanTree (State.two 10000310110760048625 10000310113260316249)=some (State.two 10000313108872579997 10000313109688003443) := scan_node node00_0208Scan node00_0209Scan
theorem node01_0104Size : node01_0104.size=1024 := by
  change node00_0208.size+node00_0209.size=1024
  rw [node00_0208Size,node00_0209Size]

def node01_0105 : RankTree := .node 512 node00_0210 node00_0211
theorem node01_0105Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0105 := ReverseTree.node node00_0210Reverse node00_0211Reverse
theorem node01_0105Scan : node01_0105.scanTree (State.two 10000313108872579997 10000313109688003443)=some (State.two 10000316067436336563 10000316071084693225) := scan_node node00_0210Scan node00_0211Scan
theorem node01_0105Size : node01_0105.size=1024 := by
  change node00_0210.size+node00_0211.size=1024
  rw [node00_0210Size,node00_0211Size]

def node01_0106 : RankTree := .node 512 node00_0212 node00_0213
theorem node01_0106Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0106 := ReverseTree.node node00_0212Reverse node00_0213Reverse
theorem node01_0106Scan : node01_0106.scanTree (State.two 10000316067436336563 10000316071084693225)=some (State.two 10000319018374266201 10000319024698922404) := scan_node node00_0212Scan node00_0213Scan
theorem node01_0106Size : node01_0106.size=1024 := by
  change node00_0212.size+node00_0213.size=1024
  rw [node00_0212Size,node00_0213Size]

def node01_0107 : RankTree := .node 512 node00_0214 node00_0215
theorem node01_0107Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0107 := ReverseTree.node node00_0214Reverse node00_0215Reverse
theorem node01_0107Scan : node01_0107.scanTree (State.two 10000319018374266201 10000319024698922404)=some (State.two 10000321971988930624 10000321977240827407) := scan_node node00_0214Scan node00_0215Scan
theorem node01_0107Size : node01_0107.size=1024 := by
  change node00_0214.size+node00_0215.size=1024
  rw [node00_0214Size,node00_0215Size]

def node01_0108 : RankTree := .node 512 node00_0216 node00_0217
theorem node01_0108Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0108 := ReverseTree.node node00_0216Reverse node00_0217Reverse
theorem node01_0108Scan : node01_0108.scanTree (State.two 10000321971988930624 10000321977240827407)=some (State.two 10000324952512317728 10000324955355858000) := scan_node node00_0216Scan node00_0217Scan
theorem node01_0108Size : node01_0108.size=1024 := by
  change node00_0216.size+node00_0217.size=1024
  rw [node00_0216Size,node00_0217Size]

def node01_0109 : RankTree := .node 512 node00_0218 node00_0219
theorem node01_0109Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0109 := ReverseTree.node node00_0218Reverse node00_0219Reverse
theorem node01_0109Scan : node01_0109.scanTree (State.two 10000324952512317728 10000324955355858000)=some (State.two 10000327964161827627 10000327966641013500) := scan_node node00_0218Scan node00_0219Scan
theorem node01_0109Size : node01_0109.size=1024 := by
  change node00_0218.size+node00_0219.size=1024
  rw [node00_0218Size,node00_0219Size]

def node01_0110 : RankTree := .node 512 node00_0220 node00_0221
theorem node01_0110Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0110 := ReverseTree.node node00_0220Reverse node00_0221Reverse
theorem node01_0110Scan : node01_0110.scanTree (State.two 10000327964161827627 10000327966641013500)=some (State.two 10000330921912357467 10000330927383921152) := scan_node node00_0220Scan node00_0221Scan
theorem node01_0110Size : node01_0110.size=1024 := by
  change node00_0220.size+node00_0221.size=1024
  rw [node00_0220Size,node00_0221Size]

def node01_0111 : RankTree := .node 512 node00_0222 node00_0223
theorem node01_0111Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0111 := ReverseTree.node node00_0222Reverse node00_0223Reverse
theorem node01_0111Scan : node01_0111.scanTree (State.two 10000330921912357467 10000330927383921152)=some (State.two 10000333894949775432 10000333896931549728) := scan_node node00_0222Scan node00_0223Scan
theorem node01_0111Size : node01_0111.size=1024 := by
  change node00_0222.size+node00_0223.size=1024
  rw [node00_0222Size,node00_0223Size]

def node01_0112 : RankTree := .node 512 node00_0224 node00_0225
theorem node01_0112Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0112 := ReverseTree.node node00_0224Reverse node00_0225Reverse
theorem node01_0112Scan : node01_0112.scanTree (State.two 10000333894949775432 10000333896931549728)=some (State.two 10000336847588046400 10000336848590774088) := scan_node node00_0224Scan node00_0225Scan
theorem node01_0112Size : node01_0112.size=1024 := by
  change node00_0224.size+node00_0225.size=1024
  rw [node00_0224Size,node00_0225Size]

def node01_0113 : RankTree := .node 512 node00_0226 node00_0227
theorem node01_0113Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0113 := ReverseTree.node node00_0226Reverse node00_0227Reverse
theorem node01_0113Scan : node01_0113.scanTree (State.two 10000336847588046400 10000336848590774088)=some (State.two 10000339852015206400 10000339853916977352) := scan_node node00_0226Scan node00_0227Scan
theorem node01_0113Size : node01_0113.size=1024 := by
  change node00_0226.size+node00_0227.size=1024
  rw [node00_0226Size,node00_0227Size]

def node01_0114 : RankTree := .node 512 node00_0228 node00_0229
theorem node01_0114Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0114 := ReverseTree.node node00_0228Reverse node00_0229Reverse
theorem node01_0114Scan : node01_0114.scanTree (State.two 10000339852015206400 10000339853916977352)=some (State.two 10000342830006953424 10000342830719041956) := scan_node node00_0228Scan node00_0229Scan
theorem node01_0114Size : node01_0114.size=1024 := by
  change node00_0228.size+node00_0229.size=1024
  rw [node00_0228Size,node00_0229Size]

def node01_0115 : RankTree := .node 512 node00_0230 node00_0231
theorem node01_0115Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0115 := ReverseTree.node node00_0230Reverse node00_0231Reverse
theorem node01_0115Scan : node01_0115.scanTree (State.two 10000342830006953424 10000342830719041956)=some (State.two 10000345803311216896 10000345807021369851) := scan_node node00_0230Scan node00_0231Scan
theorem node01_0115Size : node01_0115.size=1024 := by
  change node00_0230.size+node00_0231.size=1024
  rw [node00_0230Size,node00_0231Size]

def node01_0116 : RankTree := .node 512 node00_0232 node00_0233
theorem node01_0116Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0116 := ReverseTree.node node00_0232Reverse node00_0233Reverse
theorem node01_0116Scan : node01_0116.scanTree (State.two 10000345803311216896 10000345807021369851)=some (State.two 10000348796599303016 10000348798342873352) := scan_node node00_0232Scan node00_0233Scan
theorem node01_0116Size : node01_0116.size=1024 := by
  change node00_0232.size+node00_0233.size=1024
  rw [node00_0232Size,node00_0233Size]

def node01_0117 : RankTree := .node 512 node00_0234 node00_0235
theorem node01_0117Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0117 := ReverseTree.node node00_0234Reverse node00_0235Reverse
theorem node01_0117Scan : node01_0117.scanTree (State.two 10000348796599303016 10000348798342873352)=some (State.two 10000351785782013728 10000351786444891524) := scan_node node00_0234Scan node00_0235Scan
theorem node01_0117Size : node01_0117.size=1024 := by
  change node00_0234.size+node00_0235.size=1024
  rw [node00_0234Size,node00_0235Size]

def node01_0118 : RankTree := .node 512 node00_0236 node00_0237
theorem node01_0118Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0118 := ReverseTree.node node00_0236Reverse node00_0237Reverse
theorem node01_0118Scan : node01_0118.scanTree (State.two 10000351785782013728 10000351786444891524)=some (State.two 10000354773339561088 10000354774868750047) := scan_node node00_0236Scan node00_0237Scan
theorem node01_0118Size : node01_0118.size=1024 := by
  change node00_0236.size+node00_0237.size=1024
  rw [node00_0236Size,node00_0237Size]

def node01_0119 : RankTree := .node 512 node00_0238 node00_0239
theorem node01_0119Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0119 := ReverseTree.node node00_0238Reverse node00_0239Reverse
theorem node01_0119Scan : node01_0119.scanTree (State.two 10000354773339561088 10000354774868750047)=some (State.two 10000357765670498000 10000357769580355984) := scan_node node00_0238Scan node00_0239Scan
theorem node01_0119Size : node01_0119.size=1024 := by
  change node00_0238.size+node00_0239.size=1024
  rw [node00_0238Size,node00_0239Size]

def node01_0120 : RankTree := .node 512 node00_0240 node00_0241
theorem node01_0120Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0120 := ReverseTree.node node00_0240Reverse node00_0241Reverse
theorem node01_0120Scan : node01_0120.scanTree (State.two 10000357765670498000 10000357769580355984)=some (State.two 10000360742174751204 10000360748102112200) := scan_node node00_0240Scan node00_0241Scan
theorem node01_0120Size : node01_0120.size=1024 := by
  change node00_0240.size+node00_0241.size=1024
  rw [node00_0240Size,node00_0241Size]

def node01_0121 : RankTree := .node 512 node00_0242 node00_0243
theorem node01_0121Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0121 := ReverseTree.node node00_0242Reverse node00_0243Reverse
theorem node01_0121Scan : node01_0121.scanTree (State.two 10000360742174751204 10000360748102112200)=some (State.two 10000363740068269584 10000363746392939929) := scan_node node00_0242Scan node00_0243Scan
theorem node01_0121Size : node01_0121.size=1024 := by
  change node00_0242.size+node00_0243.size=1024
  rw [node00_0242Size,node00_0243Size]

def node01_0122 : RankTree := .node 512 node00_0244 node00_0245
theorem node01_0122Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0122 := ReverseTree.node node00_0244Reverse node00_0245Reverse
theorem node01_0122Scan : node01_0122.scanTree (State.two 10000363740068269584 10000363746392939929)=some (State.two 10000366722589429375 10000366722984408968) := scan_node node00_0244Scan node00_0245Scan
theorem node01_0122Size : node01_0122.size=1024 := by
  change node00_0244.size+node00_0245.size=1024
  rw [node00_0244Size,node00_0245Size]

def node01_0123 : RankTree := .node 512 node00_0246 node00_0247
theorem node01_0123Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0123 := ReverseTree.node node00_0246Reverse node00_0247Reverse
theorem node01_0123Scan : node01_0123.scanTree (State.two 10000366722589429375 10000366722984408968)=some (State.two 10000369668484694448 10000369670614492916) := scan_node node00_0246Scan node00_0247Scan
theorem node01_0123Size : node01_0123.size=1024 := by
  change node00_0246.size+node00_0247.size=1024
  rw [node00_0246Size,node00_0247Size]

def node01_0124 : RankTree := .node 512 node00_0248 node00_0249
theorem node01_0124Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0124 := ReverseTree.node node00_0248Reverse node00_0249Reverse
theorem node01_0124Scan : node01_0124.scanTree (State.two 10000369668484694448 10000369670614492916)=some (State.two 10000372626241391628 10000372626312982088) := scan_node node00_0248Scan node00_0249Scan
theorem node01_0124Size : node01_0124.size=1024 := by
  change node00_0248.size+node00_0249.size=1024
  rw [node00_0248Size,node00_0249Size]

def node01_0125 : RankTree := .node 512 node00_0250 node00_0251
theorem node01_0125Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0125 := ReverseTree.node node00_0250Reverse node00_0251Reverse
theorem node01_0125Scan : node01_0125.scanTree (State.two 10000372626241391628 10000372626312982088)=some (State.two 10000375631644561352 10000375636776724809) := scan_node node00_0250Scan node00_0251Scan
theorem node01_0125Size : node01_0125.size=1024 := by
  change node00_0250.size+node00_0251.size=1024
  rw [node00_0250Size,node00_0251Size]

def node01_0126 : RankTree := .node 512 node00_0252 node00_0253
theorem node01_0126Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0126 := ReverseTree.node node00_0252Reverse node00_0253Reverse
theorem node01_0126Scan : node01_0126.scanTree (State.two 10000375631644561352 10000375636776724809)=some (State.two 10000378625749469975 10000378628347800676) := scan_node node00_0252Scan node00_0253Scan
theorem node01_0126Size : node01_0126.size=1024 := by
  change node00_0252.size+node00_0253.size=1024
  rw [node00_0252Size,node00_0253Size]

def node01_0127 : RankTree := .node 512 node00_0254 node00_0255
theorem node01_0127Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0127 := ReverseTree.node node00_0254Reverse node00_0255Reverse
theorem node01_0127Scan : node01_0127.scanTree (State.two 10000378625749469975 10000378628347800676)=some (State.two 10000381534660490391 10000381534975763912) := scan_node node00_0254Scan node00_0255Scan
theorem node01_0127Size : node01_0127.size=1024 := by
  change node00_0254.size+node00_0255.size=1024
  rw [node00_0254Size,node00_0255Size]

end Erdos938Finite.Data
