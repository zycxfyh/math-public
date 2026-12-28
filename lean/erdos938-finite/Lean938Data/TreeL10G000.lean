import Lean938Data.TreeL09G000
import Lean938Data.TreeL08G000

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node10_0000 : RankTree := .node 262144 node09_0000 node08_0002
theorem node10_0000Reverse : ReverseTree 10000000000000000001 10001000000000000000 node10_0000 := ReverseTree.node node09_0000Reverse node08_0002Reverse
theorem node10_0000Scan : node10_0000.scanTree State.empty=some (State.two 10000999999072258568 10000999999375492900) := scan_node node09_0000Scan node08_0002Scan
theorem node10_0000Size : node10_0000.size=343536 := by
  change node09_0000.size+node08_0002.size=343536
  rw [node09_0000Size,node08_0002Size]

end Erdos938Finite.Data
