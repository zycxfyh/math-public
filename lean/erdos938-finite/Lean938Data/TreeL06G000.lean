import Lean938Data.TreeL05G000

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node06_0000 : RankTree := .node 16384 node05_0000 node05_0001
theorem node06_0000Reverse : ReverseTree 10000000000000000001 10001000000000000000 node06_0000 := ReverseTree.node node05_0000Reverse node05_0001Reverse
theorem node06_0000Scan : node06_0000.scanTree State.empty=some (State.two 10000095392430464049 10000095397522409144) := scan_node node05_0000Scan node05_0001Scan
theorem node06_0000Size : node06_0000.size=32768 := by
  change node05_0000.size+node05_0001.size=32768
  rw [node05_0000Size,node05_0001Size]

def node06_0001 : RankTree := .node 16384 node05_0002 node05_0003
theorem node06_0001Reverse : ReverseTree 10000000000000000001 10001000000000000000 node06_0001 := ReverseTree.node node05_0002Reverse node05_0003Reverse
theorem node06_0001Scan : node06_0001.scanTree (State.two 10000095392430464049 10000095397522409144)=some (State.two 10000190748433152400 10000190750926408832) := scan_node node05_0002Scan node05_0003Scan
theorem node06_0001Size : node06_0001.size=32768 := by
  change node05_0002.size+node05_0003.size=32768
  rw [node05_0002Size,node05_0003Size]

def node06_0002 : RankTree := .node 16384 node05_0004 node05_0005
theorem node06_0002Reverse : ReverseTree 10000000000000000001 10001000000000000000 node06_0002 := ReverseTree.node node05_0004Reverse node05_0005Reverse
theorem node06_0002Scan : node06_0002.scanTree (State.two 10000190748433152400 10000190750926408832)=some (State.two 10000286278437065000 10000286281980555625) := scan_node node05_0004Scan node05_0005Scan
theorem node06_0002Size : node06_0002.size=32768 := by
  change node05_0004.size+node05_0005.size=32768
  rw [node05_0004Size,node05_0005Size]

def node06_0003 : RankTree := .node 16384 node05_0006 node05_0007
theorem node06_0003Reverse : ReverseTree 10000000000000000001 10001000000000000000 node06_0003 := ReverseTree.node node05_0006Reverse node05_0007Reverse
theorem node06_0003Scan : node06_0003.scanTree (State.two 10000286278437065000 10000286281980555625)=some (State.two 10000381534660490391 10000381534975763912) := scan_node node05_0006Scan node05_0007Scan
theorem node06_0003Size : node06_0003.size=32768 := by
  change node05_0006.size+node05_0007.size=32768
  rw [node05_0006Size,node05_0007Size]

def node06_0004 : RankTree := .node 16384 node05_0008 node05_0009
theorem node06_0004Reverse : ReverseTree 10000000000000000001 10001000000000000000 node06_0004 := ReverseTree.node node05_0008Reverse node05_0009Reverse
theorem node06_0004Scan : node06_0004.scanTree (State.two 10000381534660490391 10000381534975763912)=some (State.two 10000476817203119768 10000476819169008601) := scan_node node05_0008Scan node05_0009Scan
theorem node06_0004Size : node06_0004.size=32768 := by
  change node05_0008.size+node05_0009.size=32768
  rw [node05_0008Size,node05_0009Size]

def node06_0005 : RankTree := .node 16384 node05_0010 node05_0011
theorem node06_0005Reverse : ReverseTree 10000000000000000001 10001000000000000000 node06_0005 := ReverseTree.node node05_0010Reverse node05_0011Reverse
theorem node06_0005Scan : node06_0005.scanTree (State.two 10000476817203119768 10000476819169008601)=some (State.two 10000572306856204500 10000572308693959212) := scan_node node05_0010Scan node05_0011Scan
theorem node06_0005Size : node06_0005.size=32768 := by
  change node05_0010.size+node05_0011.size=32768
  rw [node05_0010Size,node05_0011Size]

def node06_0006 : RankTree := .node 16384 node05_0012 node05_0013
theorem node06_0006Reverse : ReverseTree 10000000000000000001 10001000000000000000 node06_0006 := ReverseTree.node node05_0012Reverse node05_0013Reverse
theorem node06_0006Scan : node06_0006.scanTree (State.two 10000572306856204500 10000572308693959212)=some (State.two 10000667718684298756 10000667719659377651) := scan_node node05_0012Scan node05_0013Scan
theorem node06_0006Size : node06_0006.size=32768 := by
  change node05_0012.size+node05_0013.size=32768
  rw [node05_0012Size,node05_0013Size]

def node06_0007 : RankTree := .node 16384 node05_0014 node05_0015
theorem node06_0007Reverse : ReverseTree 10000000000000000001 10001000000000000000 node06_0007 := ReverseTree.node node05_0014Reverse node05_0015Reverse
theorem node06_0007Scan : node06_0007.scanTree (State.two 10000667718684298756 10000667719659377651)=some (State.two 10000763108534100872 10000763108843203125) := scan_node node05_0014Scan node05_0015Scan
theorem node06_0007Size : node06_0007.size=32768 := by
  change node05_0014.size+node05_0015.size=32768
  rw [node05_0014Size,node05_0015Size]

def node06_0008 : RankTree := .node 16384 node05_0016 node05_0017
theorem node06_0008Reverse : ReverseTree 10000000000000000001 10001000000000000000 node06_0008 := ReverseTree.node node05_0016Reverse node05_0017Reverse
theorem node06_0008Scan : node06_0008.scanTree (State.two 10000763108534100872 10000763108843203125)=some (State.two 10000858529895074888 10000858531474040409) := scan_node node05_0016Scan node05_0017Scan
theorem node06_0008Size : node06_0008.size=32768 := by
  change node05_0016.size+node05_0017.size=32768
  rw [node05_0016Size,node05_0017Size]

def node06_0009 : RankTree := .node 16384 node05_0018 node05_0019
theorem node06_0009Reverse : ReverseTree 10000000000000000001 10001000000000000000 node06_0009 := ReverseTree.node node05_0018Reverse node05_0019Reverse
theorem node06_0009Scan : node06_0009.scanTree (State.two 10000858529895074888 10000858531474040409)=some (State.two 10000953922191430464 10000953922710131275) := scan_node node05_0018Scan node05_0019Scan
theorem node06_0009Size : node06_0009.size=32768 := by
  change node05_0018.size+node05_0019.size=32768
  rw [node05_0018Size,node05_0019Size]

end Erdos938Finite.Data
