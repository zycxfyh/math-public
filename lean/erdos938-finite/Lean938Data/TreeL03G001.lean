import Lean938Data.TreeL02G002

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node03_0064 : RankTree := .node 2048 node02_0128 node02_0129
theorem node03_0064Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0064 := ReverseTree.node node02_0128Reverse node02_0129Reverse
theorem node03_0064Scan : node03_0064.scanTree (State.two 10000763108534100872 10000763108843203125)=some (State.two 10000775018635239601 10000775022762399752) := scan_node node02_0128Scan node02_0129Scan
theorem node03_0064Size : node03_0064.size=4096 := by
  change node02_0128.size+node02_0129.size=4096
  rw [node02_0128Size,node02_0129Size]

def node03_0065 : RankTree := .node 2048 node02_0130 node02_0131
theorem node03_0065Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0065 := ReverseTree.node node02_0130Reverse node02_0131Reverse
theorem node03_0065Scan : node03_0065.scanTree (State.two 10000775018635239601 10000775022762399752)=some (State.two 10000786925421087732 10000786927161414475) := scan_node node02_0130Scan node02_0131Scan
theorem node03_0065Size : node03_0065.size=4096 := by
  change node02_0130.size+node02_0131.size=4096
  rw [node02_0130Size,node02_0131Size]

def node03_0066 : RankTree := .node 2048 node02_0132 node02_0133
theorem node03_0066Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0066 := ReverseTree.node node02_0132Reverse node02_0133Reverse
theorem node03_0066Scan : node03_0066.scanTree (State.two 10000786925421087732 10000786927161414475)=some (State.two 10000798844172529156 10000798844914969616) := scan_node node02_0132Scan node02_0133Scan
theorem node03_0066Size : node03_0066.size=4096 := by
  change node02_0132.size+node02_0133.size=4096
  rw [node02_0132Size,node02_0133Size]

def node03_0067 : RankTree := .node 2048 node02_0134 node02_0135
theorem node03_0067Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0067 := ReverseTree.node node02_0134Reverse node02_0135Reverse
theorem node03_0067Scan : node03_0067.scanTree (State.two 10000798844172529156 10000798844914969616)=some (State.two 10000810783379146752 10000810784603462908) := scan_node node02_0134Scan node02_0135Scan
theorem node03_0067Size : node03_0067.size=4096 := by
  change node02_0134.size+node02_0135.size=4096
  rw [node02_0134Size,node02_0135Size]

def node03_0068 : RankTree := .node 2048 node02_0136 node02_0137
theorem node03_0068Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0068 := ReverseTree.node node02_0136Reverse node02_0137Reverse
theorem node03_0068Scan : node03_0068.scanTree (State.two 10000810783379146752 10000810784603462908)=some (State.two 10000822745635985025 10000822751303682888) := scan_node node02_0136Scan node02_0137Scan
theorem node03_0068Size : node03_0068.size=4096 := by
  change node02_0136.size+node02_0137.size=4096
  rw [node02_0136Size,node02_0137Size]

def node03_0069 : RankTree := .node 2048 node02_0138 node02_0139
theorem node03_0069Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0069 := ReverseTree.node node02_0138Reverse node02_0139Reverse
theorem node03_0069Scan : node03_0069.scanTree (State.two 10000822745635985025 10000822751303682888)=some (State.two 10000834656326771816 10000834658320935375) := scan_node node02_0138Scan node02_0139Scan
theorem node03_0069Size : node03_0069.size=4096 := by
  change node02_0138.size+node02_0139.size=4096
  rw [node02_0138Size,node02_0139Size]

def node03_0070 : RankTree := .node 2048 node02_0140 node02_0141
theorem node03_0070Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0070 := ReverseTree.node node02_0140Reverse node02_0141Reverse
theorem node03_0070Scan : node03_0070.scanTree (State.two 10000834656326771816 10000834658320935375)=some (State.two 10000846595971018800 10000846596529418256) := scan_node node02_0140Scan node02_0141Scan
theorem node03_0070Size : node03_0070.size=4096 := by
  change node02_0140.size+node02_0141.size=4096
  rw [node02_0140Size,node02_0141Size]

def node03_0071 : RankTree := .node 2048 node02_0142 node02_0143
theorem node03_0071Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0071 := ReverseTree.node node02_0142Reverse node02_0143Reverse
theorem node03_0071Scan : node03_0071.scanTree (State.two 10000846595971018800 10000846596529418256)=some (State.two 10000858529895074888 10000858531474040409) := scan_node node02_0142Scan node02_0143Scan
theorem node03_0071Size : node03_0071.size=4096 := by
  change node02_0142.size+node02_0143.size=4096
  rw [node02_0142Size,node02_0143Size]

def node03_0072 : RankTree := .node 2048 node02_0144 node02_0145
theorem node03_0072Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0072 := ReverseTree.node node02_0144Reverse node02_0145Reverse
theorem node03_0072Scan : node03_0072.scanTree (State.two 10000858529895074888 10000858531474040409)=some (State.two 10000870453776122944 10000870455789771372) := scan_node node02_0144Scan node02_0145Scan
theorem node03_0072Size : node03_0072.size=4096 := by
  change node02_0144.size+node02_0145.size=4096
  rw [node02_0144Size,node02_0145Size]

def node03_0073 : RankTree := .node 2048 node02_0146 node02_0147
theorem node03_0073Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0073 := ReverseTree.node node02_0146Reverse node02_0147Reverse
theorem node03_0073Scan : node03_0073.scanTree (State.two 10000870453776122944 10000870455789771372)=some (State.two 10000882366622227296 10000882369009015096) := scan_node node02_0146Scan node02_0147Scan
theorem node03_0073Size : node03_0073.size=4096 := by
  change node02_0146.size+node02_0147.size=4096
  rw [node02_0146Size,node02_0147Size]

def node03_0074 : RankTree := .node 2048 node02_0148 node02_0149
theorem node03_0074Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0074 := ReverseTree.node node02_0148Reverse node02_0149Reverse
theorem node03_0074Scan : node03_0074.scanTree (State.two 10000882366622227296 10000882369009015096)=some (State.two 10000894290661123200 10000894292076769249) := scan_node node02_0148Scan node02_0149Scan
theorem node03_0074Size : node03_0074.size=4096 := by
  change node02_0148.size+node02_0149.size=4096
  rw [node02_0148Size,node02_0149Size]

def node03_0075 : RankTree := .node 2048 node02_0150 node02_0151
theorem node03_0075Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0075 := ReverseTree.node node02_0150Reverse node02_0151Reverse
theorem node03_0075Scan : node03_0075.scanTree (State.two 10000894290661123200 10000894292076769249)=some (State.two 10000906189100799844 10000906195425641721) := scan_node node02_0150Scan node02_0151Scan
theorem node03_0075Size : node03_0075.size=4096 := by
  change node02_0150.size+node02_0151.size=4096
  rw [node02_0150Size,node02_0151Size]

def node03_0076 : RankTree := .node 2048 node02_0152 node02_0153
theorem node03_0076Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0076 := ReverseTree.node node02_0152Reverse node02_0153Reverse
theorem node03_0076Scan : node03_0076.scanTree (State.two 10000906189100799844 10000906195425641721)=some (State.two 10000918079807061124 10000918080256386096) := scan_node node02_0152Scan node02_0153Scan
theorem node03_0076Size : node03_0076.size=4096 := by
  change node02_0152.size+node02_0153.size=4096
  rw [node02_0152Size,node02_0153Size]

def node03_0077 : RankTree := .node 2048 node02_0154 node02_0155
theorem node03_0077Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0077 := ReverseTree.node node02_0154Reverse node02_0155Reverse
theorem node03_0077Scan : node03_0077.scanTree (State.two 10000918079807061124 10000918080256386096)=some (State.two 10000930030579735408 10000930033601731872) := scan_node node02_0154Scan node02_0155Scan
theorem node03_0077Size : node03_0077.size=4096 := by
  change node02_0154.size+node02_0155.size=4096
  rw [node02_0154Size,node02_0155Size]

def node03_0078 : RankTree := .node 2048 node02_0156 node02_0157
theorem node03_0078Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0078 := ReverseTree.node node02_0156Reverse node02_0157Reverse
theorem node03_0078Scan : node03_0078.scanTree (State.two 10000930030579735408 10000930033601731872)=some (State.two 10000941949788734464 10000941950736768375) := scan_node node02_0156Scan node02_0157Scan
theorem node03_0078Size : node03_0078.size=4096 := by
  change node02_0156.size+node02_0157.size=4096
  rw [node02_0156Size,node02_0157Size]

def node03_0079 : RankTree := .node 2048 node02_0158 node02_0159
theorem node03_0079Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0079 := ReverseTree.node node02_0158Reverse node02_0159Reverse
theorem node03_0079Scan : node03_0079.scanTree (State.two 10000941949788734464 10000941950736768375)=some (State.two 10000953922191430464 10000953922710131275) := scan_node node02_0158Scan node02_0159Scan
theorem node03_0079Size : node03_0079.size=4096 := by
  change node02_0158.size+node02_0159.size=4096
  rw [node02_0158Size,node02_0159Size]

def node03_0080 : RankTree := .node 2048 node02_0160 node02_0161
theorem node03_0080Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0080 := ReverseTree.node node02_0160Reverse node02_0161Reverse
theorem node03_0080Scan : node03_0080.scanTree (State.two 10000953922191430464 10000953922710131275)=some (State.two 10000965775524868881 10000965776606212608) := scan_node node02_0160Scan node02_0161Scan
theorem node03_0080Size : node03_0080.size=4096 := by
  change node02_0160.size+node02_0161.size=4096
  rw [node02_0160Size,node02_0161Size]

def node03_0081 : RankTree := .node 2048 node02_0162 node02_0163
theorem node03_0081Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0081 := ReverseTree.node node02_0162Reverse node02_0163Reverse
theorem node03_0081Scan : node03_0081.scanTree (State.two 10000965775524868881 10000965776606212608)=some (State.two 10000977708844651592 10000977710540604516) := scan_node node02_0162Scan node02_0163Scan
theorem node03_0081Size : node03_0081.size=4096 := by
  change node02_0162.size+node02_0163.size=4096
  rw [node02_0162Size,node02_0163Size]

def node03_0082 : RankTree := .node 2048 node02_0164 node02_0165
theorem node03_0082Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0082 := ReverseTree.node node02_0164Reverse node02_0165Reverse
theorem node03_0082Scan : node03_0082.scanTree (State.two 10000977708844651592 10000977710540604516)=some (State.two 10000989594964515625 10000989596767994100) := scan_node node02_0164Scan node02_0165Scan
theorem node03_0082Size : node03_0082.size=4096 := by
  change node02_0164.size+node02_0165.size=4096
  rw [node02_0164Size,node02_0165Size]

def node03_0083 : RankTree := .node 2048 node02_0166 node02_0167
theorem node03_0083Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0083 := ReverseTree.node node02_0166Reverse node02_0167Reverse
theorem node03_0083Scan : node03_0083.scanTree (State.two 10000989594964515625 10000989596767994100)=some (State.two 10000999999072258568 10000999999375492900) := scan_node node02_0166Scan node02_0167Scan
theorem node03_0083Size : node03_0083.size=3568 := by
  change node02_0166.size+node02_0167.size=3568
  rw [node02_0166Size,node02_0167Size]

end Erdos938Finite.Data
