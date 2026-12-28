import Lean938Data.TreeL10G000

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def tree : RankTree := node10_0000
theorem treeReverse : ReverseTree 10000000000000000001 10001000000000000000 tree := node10_0000Reverse
theorem treeSize : tree.size=343536 := node10_0000Size
def treeOut : State := (State.two 10000999999072258568 10000999999375492900)
theorem treeScan : tree.scanTree .empty=some treeOut := node10_0000Scan

end Erdos938Finite.Data
