import Lean938Data.TreeL00G010

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node01_0320 : RankTree := .node 512 node00_0640 node00_0641
theorem node01_0320Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0320 := ReverseTree.node node00_0640Reverse node00_0641Reverse
theorem node01_0320Scan : node01_0320.scanTree (State.two 10000953922191430464 10000953922710131275)=some (State.two 10000956846223442000 10000956849793804232) := scan_node node00_0640Scan node00_0641Scan
theorem node01_0320Size : node01_0320.size=1024 := by
  change node00_0640.size+node00_0641.size=1024
  rw [node00_0640Size,node00_0641Size]

def node01_0321 : RankTree := .node 512 node00_0642 node00_0643
theorem node01_0321Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0321 := ReverseTree.node node00_0642Reverse node00_0643Reverse
theorem node01_0321Scan : node01_0321.scanTree (State.two 10000956846223442000 10000956849793804232)=some (State.two 10000959823831818724 10000959830156677561) := scan_node node00_0642Scan node00_0643Scan
theorem node01_0321Size : node01_0321.size=1024 := by
  change node00_0642.size+node00_0643.size=1024
  rw [node00_0642Size,node00_0643Size]

def node01_0322 : RankTree := .node 512 node00_0644 node00_0645
theorem node01_0322Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0322 := ReverseTree.node node00_0644Reverse node00_0645Reverse
theorem node01_0322Scan : node01_0322.scanTree (State.two 10000959823831818724 10000959830156677561)=some (State.two 10000962806964768800 10000962809165412100) := scan_node node00_0644Scan node00_0645Scan
theorem node01_0322Size : node01_0322.size=1024 := by
  change node00_0644.size+node00_0645.size=1024
  rw [node00_0644Size,node00_0645Size]

def node01_0323 : RankTree := .node 512 node00_0646 node00_0647
theorem node01_0323Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0323 := ReverseTree.node node00_0646Reverse node00_0647Reverse
theorem node01_0323Scan : node01_0323.scanTree (State.two 10000962806964768800 10000962809165412100)=some (State.two 10000965775524868881 10000965776606212608) := scan_node node00_0646Scan node00_0647Scan
theorem node01_0323Size : node01_0323.size=1024 := by
  change node00_0646.size+node00_0647.size=1024
  rw [node00_0646Size,node00_0647Size]

def node01_0324 : RankTree := .node 512 node00_0648 node00_0649
theorem node01_0324Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0324 := ReverseTree.node node00_0648Reverse node00_0649Reverse
theorem node01_0324Scan : node01_0324.scanTree (State.two 10000965775524868881 10000965776606212608)=some (State.two 10000968741884765584 10000968746248097312) := scan_node node00_0648Scan node00_0649Scan
theorem node01_0324Size : node01_0324.size=1024 := by
  change node00_0648.size+node00_0649.size=1024
  rw [node00_0648Size,node00_0649Size]

def node01_0325 : RankTree := .node 512 node00_0650 node00_0651
theorem node01_0325Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0325 := ReverseTree.node node00_0650Reverse node00_0651Reverse
theorem node01_0325Scan : node01_0325.scanTree (State.two 10000968741884765584 10000968746248097312)=some (State.two 10000971751669248800 10000971752519140416) := scan_node node00_0650Scan node00_0651Scan
theorem node01_0325Size : node01_0325.size=1024 := by
  change node00_0650.size+node00_0651.size=1024
  rw [node00_0650Size,node00_0651Size]

def node01_0326 : RankTree := .node 512 node00_0652 node00_0653
theorem node01_0326Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0326 := ReverseTree.node node00_0652Reverse node00_0653Reverse
theorem node01_0326Scan : node01_0326.scanTree (State.two 10000971751669248800 10000971752519140416)=some (State.two 10000974725204787076 10000974731529650625) := scan_node node00_0652Scan node00_0653Scan
theorem node01_0326Size : node01_0326.size=1024 := by
  change node00_0652.size+node00_0653.size=1024
  rw [node00_0652Size,node00_0653Size]

def node01_0327 : RankTree := .node 512 node00_0654 node00_0655
theorem node01_0327Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0327 := ReverseTree.node node00_0654Reverse node00_0655Reverse
theorem node01_0327Scan : node01_0327.scanTree (State.two 10000974725204787076 10000974731529650625)=some (State.two 10000977708844651592 10000977710540604516) := scan_node node00_0654Scan node00_0655Scan
theorem node01_0327Size : node01_0327.size=1024 := by
  change node00_0654.size+node00_0655.size=1024
  rw [node00_0654Size,node00_0655Size]

def node01_0328 : RankTree := .node 512 node00_0656 node00_0657
theorem node01_0328Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0328 := ReverseTree.node node00_0656Reverse node00_0657Reverse
theorem node01_0328Scan : node01_0328.scanTree (State.two 10000977708844651592 10000977710540604516)=some (State.two 10000980703550861136 10000980708526598400) := scan_node node00_0656Scan node00_0657Scan
theorem node01_0328Size : node01_0328.size=1024 := by
  change node00_0656.size+node00_0657.size=1024
  rw [node00_0656Size,node00_0657Size]

def node01_0329 : RankTree := .node 512 node00_0658 node00_0659
theorem node01_0329Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0329 := ReverseTree.node node00_0658Reverse node00_0659Reverse
theorem node01_0329Scan : node01_0329.scanTree (State.two 10000980703550861136 10000980708526598400)=some (State.two 10000983706513041636 10000983708155107008) := scan_node node00_0658Scan node00_0659Scan
theorem node01_0329Size : node01_0329.size=1024 := by
  change node00_0658.size+node00_0659.size=1024
  rw [node00_0658Size,node00_0659Size]

def node01_0330 : RankTree := .node 512 node00_0660 node00_0661
theorem node01_0330Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0330 := ReverseTree.node node00_0660Reverse node00_0661Reverse
theorem node01_0330Scan : node01_0330.scanTree (State.two 10000983706513041636 10000983708155107008)=some (State.two 10000986622276659025 10000986624334489000) := scan_node node00_0660Scan node00_0661Scan
theorem node01_0330Size : node01_0330.size=1024 := by
  change node00_0660.size+node00_0661.size=1024
  rw [node00_0660Size,node00_0661Size]

def node01_0331 : RankTree := .node 512 node00_0662 node00_0663
theorem node01_0331Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0331 := ReverseTree.node node00_0662Reverse node00_0663Reverse
theorem node01_0331Scan : node01_0331.scanTree (State.two 10000986622276659025 10000986624334489000)=some (State.two 10000989594964515625 10000989596767994100) := scan_node node00_0662Scan node00_0663Scan
theorem node01_0331Size : node01_0331.size=1024 := by
  change node00_0662.size+node00_0663.size=1024
  rw [node00_0662Size,node00_0663Size]

def node01_0332 : RankTree := .node 512 node00_0664 node00_0665
theorem node01_0332Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0332 := ReverseTree.node node00_0664Reverse node00_0665Reverse
theorem node01_0332Scan : node01_0332.scanTree (State.two 10000989594964515625 10000989596767994100)=some (State.two 10000992567796743744 10000992573977683216) := scan_node node00_0664Scan node00_0665Scan
theorem node01_0332Size : node01_0332.size=1024 := by
  change node00_0664.size+node00_0665.size=1024
  rw [node00_0664Size,node00_0665Size]

def node01_0333 : RankTree := .node 512 node00_0666 node00_0667
theorem node01_0333Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0333 := ReverseTree.node node00_0666Reverse node00_0667Reverse
theorem node01_0333Scan : node01_0333.scanTree (State.two 10000992567796743744 10000992573977683216)=some (State.two 10000995559316164624 10000995562492071048) := scan_node node00_0666Scan node00_0667Scan
theorem node01_0333Size : node01_0333.size=1024 := by
  change node00_0666.size+node00_0667.size=1024
  rw [node00_0666Size,node00_0667Size]

def node01_0334 : RankTree := .node 512 node00_0668 node00_0669
theorem node01_0334Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0334 := ReverseTree.node node00_0668Reverse node00_0669Reverse
theorem node01_0334Scan : node01_0334.scanTree (State.two 10000995559316164624 10000995562492071048)=some (State.two 10000998550979962681 10000998556339616623) := scan_node node00_0668Scan node00_0669Scan
theorem node01_0334Size : node01_0334.size=1024 := by
  change node00_0668.size+node00_0669.size=1024
  rw [node00_0668Size,node00_0669Size]

end Erdos938Finite.Data
