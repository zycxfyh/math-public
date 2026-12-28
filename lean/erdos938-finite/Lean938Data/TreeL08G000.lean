import Lean938Data.TreeL07G000
import Lean938Data.TreeL05G000

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node08_0000 : RankTree := .node 65536 node07_0000 node07_0001
theorem node08_0000Reverse : ReverseTree 10000000000000000001 10001000000000000000 node08_0000 := ReverseTree.node node07_0000Reverse node07_0001Reverse
theorem node08_0000Scan : node08_0000.scanTree State.empty=some (State.two 10000381534660490391 10000381534975763912) := scan_node node07_0000Scan node07_0001Scan
theorem node08_0000Size : node08_0000.size=131072 := by
  change node07_0000.size+node07_0001.size=131072
  rw [node07_0000Size,node07_0001Size]

def node08_0001 : RankTree := .node 65536 node07_0002 node07_0003
theorem node08_0001Reverse : ReverseTree 10000000000000000001 10001000000000000000 node08_0001 := ReverseTree.node node07_0002Reverse node07_0003Reverse
theorem node08_0001Scan : node08_0001.scanTree (State.two 10000381534660490391 10000381534975763912)=some (State.two 10000763108534100872 10000763108843203125) := scan_node node07_0002Scan node07_0003Scan
theorem node08_0001Size : node08_0001.size=131072 := by
  change node07_0002.size+node07_0003.size=131072
  rw [node07_0002Size,node07_0003Size]

def node08_0002 : RankTree := .node 65536 node07_0004 node05_0020
theorem node08_0002Reverse : ReverseTree 10000000000000000001 10001000000000000000 node08_0002 := ReverseTree.node node07_0004Reverse node05_0020Reverse
theorem node08_0002Scan : node08_0002.scanTree (State.two 10000763108534100872 10000763108843203125)=some (State.two 10000999999072258568 10000999999375492900) := scan_node node07_0004Scan node05_0020Scan
theorem node08_0002Size : node08_0002.size=81392 := by
  change node07_0004.size+node05_0020.size=81392
  rw [node07_0004Size,node05_0020Size]

end Erdos938Finite.Data
