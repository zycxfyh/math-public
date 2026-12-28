import Lean938Data.TreeL08G000

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node09_0000 : RankTree := .node 131072 node08_0000 node08_0001
theorem node09_0000Reverse : ReverseTree 10000000000000000001 10001000000000000000 node09_0000 := ReverseTree.node node08_0000Reverse node08_0001Reverse
theorem node09_0000Scan : node09_0000.scanTree State.empty=some (State.two 10000763108534100872 10000763108843203125) := scan_node node08_0000Scan node08_0001Scan
theorem node09_0000Size : node09_0000.size=262144 := by
  change node08_0000.size+node08_0001.size=262144
  rw [node08_0000Size,node08_0001Size]

end Erdos938Finite.Data
