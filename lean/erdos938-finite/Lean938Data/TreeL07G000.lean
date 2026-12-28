import Lean938Data.TreeL06G000

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node07_0000 : RankTree := .node 32768 node06_0000 node06_0001
theorem node07_0000Reverse : ReverseTree 10000000000000000001 10001000000000000000 node07_0000 := ReverseTree.node node06_0000Reverse node06_0001Reverse
theorem node07_0000Scan : node07_0000.scanTree State.empty=some (State.two 10000190748433152400 10000190750926408832) := scan_node node06_0000Scan node06_0001Scan
theorem node07_0000Size : node07_0000.size=65536 := by
  change node06_0000.size+node06_0001.size=65536
  rw [node06_0000Size,node06_0001Size]

def node07_0001 : RankTree := .node 32768 node06_0002 node06_0003
theorem node07_0001Reverse : ReverseTree 10000000000000000001 10001000000000000000 node07_0001 := ReverseTree.node node06_0002Reverse node06_0003Reverse
theorem node07_0001Scan : node07_0001.scanTree (State.two 10000190748433152400 10000190750926408832)=some (State.two 10000381534660490391 10000381534975763912) := scan_node node06_0002Scan node06_0003Scan
theorem node07_0001Size : node07_0001.size=65536 := by
  change node06_0002.size+node06_0003.size=65536
  rw [node06_0002Size,node06_0003Size]

def node07_0002 : RankTree := .node 32768 node06_0004 node06_0005
theorem node07_0002Reverse : ReverseTree 10000000000000000001 10001000000000000000 node07_0002 := ReverseTree.node node06_0004Reverse node06_0005Reverse
theorem node07_0002Scan : node07_0002.scanTree (State.two 10000381534660490391 10000381534975763912)=some (State.two 10000572306856204500 10000572308693959212) := scan_node node06_0004Scan node06_0005Scan
theorem node07_0002Size : node07_0002.size=65536 := by
  change node06_0004.size+node06_0005.size=65536
  rw [node06_0004Size,node06_0005Size]

def node07_0003 : RankTree := .node 32768 node06_0006 node06_0007
theorem node07_0003Reverse : ReverseTree 10000000000000000001 10001000000000000000 node07_0003 := ReverseTree.node node06_0006Reverse node06_0007Reverse
theorem node07_0003Scan : node07_0003.scanTree (State.two 10000572306856204500 10000572308693959212)=some (State.two 10000763108534100872 10000763108843203125) := scan_node node06_0006Scan node06_0007Scan
theorem node07_0003Size : node07_0003.size=65536 := by
  change node06_0006.size+node06_0007.size=65536
  rw [node06_0006Size,node06_0007Size]

def node07_0004 : RankTree := .node 32768 node06_0008 node06_0009
theorem node07_0004Reverse : ReverseTree 10000000000000000001 10001000000000000000 node07_0004 := ReverseTree.node node06_0008Reverse node06_0009Reverse
theorem node07_0004Scan : node07_0004.scanTree (State.two 10000763108534100872 10000763108843203125)=some (State.two 10000953922191430464 10000953922710131275) := scan_node node06_0008Scan node06_0009Scan
theorem node07_0004Size : node07_0004.size=65536 := by
  change node06_0008.size+node06_0009.size=65536
  rw [node06_0008Size,node06_0009Size]

end Erdos938Finite.Data
