import Lean938Data.TreeL04G000

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node05_0000 : RankTree := .node 8192 node04_0000 node04_0001
theorem node05_0000Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0000 := ReverseTree.node node04_0000Reverse node04_0001Reverse
theorem node05_0000Scan : node05_0000.scanTree State.empty=some (State.two 10000047755918246697 10000047762033884944) := scan_node node04_0000Scan node04_0001Scan
theorem node05_0000Size : node05_0000.size=16384 := by
  change node04_0000.size+node04_0001.size=16384
  rw [node04_0000Size,node04_0001Size]

def node05_0001 : RankTree := .node 8192 node04_0002 node04_0003
theorem node05_0001Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0001 := ReverseTree.node node04_0002Reverse node04_0003Reverse
theorem node05_0001Scan : node05_0001.scanTree (State.two 10000047755918246697 10000047762033884944)=some (State.two 10000095392430464049 10000095397522409144) := scan_node node04_0002Scan node04_0003Scan
theorem node05_0001Size : node05_0001.size=16384 := by
  change node04_0002.size+node04_0003.size=16384
  rw [node04_0002Size,node04_0003Size]

def node05_0002 : RankTree := .node 8192 node04_0004 node04_0005
theorem node05_0002Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0002 := ReverseTree.node node04_0004Reverse node04_0005Reverse
theorem node05_0002Scan : node05_0002.scanTree (State.two 10000095392430464049 10000095397522409144)=some (State.two 10000143048238877284 10000143048359874375) := scan_node node04_0004Scan node04_0005Scan
theorem node05_0002Size : node05_0002.size=16384 := by
  change node04_0004.size+node04_0005.size=16384
  rw [node04_0004Size,node04_0005Size]

def node05_0003 : RankTree := .node 8192 node04_0006 node04_0007
theorem node05_0003Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0003 := ReverseTree.node node04_0006Reverse node04_0007Reverse
theorem node05_0003Scan : node05_0003.scanTree (State.two 10000143048238877284 10000143048359874375)=some (State.two 10000190748433152400 10000190750926408832) := scan_node node04_0006Scan node04_0007Scan
theorem node05_0003Size : node05_0003.size=16384 := by
  change node04_0006.size+node04_0007.size=16384
  rw [node04_0006Size,node04_0007Size]

def node05_0004 : RankTree := .node 8192 node04_0008 node04_0009
theorem node05_0004Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0004 := ReverseTree.node node04_0008Reverse node04_0009Reverse
theorem node05_0004Scan : node05_0004.scanTree (State.two 10000190748433152400 10000190750926408832)=some (State.two 10000238478073459200 10000238480364344689) := scan_node node04_0008Scan node04_0009Scan
theorem node05_0004Size : node05_0004.size=16384 := by
  change node04_0008.size+node04_0009.size=16384
  rw [node04_0008Size,node04_0009Size]

def node05_0005 : RankTree := .node 8192 node04_0010 node04_0011
theorem node05_0005Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0005 := ReverseTree.node node04_0010Reverse node04_0011Reverse
theorem node05_0005Scan : node05_0005.scanTree (State.two 10000238478073459200 10000238480364344689)=some (State.two 10000286278437065000 10000286281980555625) := scan_node node04_0010Scan node04_0011Scan
theorem node05_0005Size : node05_0005.size=16384 := by
  change node04_0010.size+node04_0011.size=16384
  rw [node04_0010Size,node04_0011Size]

def node05_0006 : RankTree := .node 8192 node04_0012 node04_0013
theorem node05_0006Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0006 := ReverseTree.node node04_0012Reverse node04_0013Reverse
theorem node05_0006Scan : node05_0006.scanTree (State.two 10000286278437065000 10000286281980555625)=some (State.two 10000333894949775432 10000333896931549728) := scan_node node04_0012Scan node04_0013Scan
theorem node05_0006Size : node05_0006.size=16384 := by
  change node04_0012.size+node04_0013.size=16384
  rw [node04_0012Size,node04_0013Size]

def node05_0007 : RankTree := .node 8192 node04_0014 node04_0015
theorem node05_0007Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0007 := ReverseTree.node node04_0014Reverse node04_0015Reverse
theorem node05_0007Scan : node05_0007.scanTree (State.two 10000333894949775432 10000333896931549728)=some (State.two 10000381534660490391 10000381534975763912) := scan_node node04_0014Scan node04_0015Scan
theorem node05_0007Size : node05_0007.size=16384 := by
  change node04_0014.size+node04_0015.size=16384
  rw [node04_0014Size,node04_0015Size]

def node05_0008 : RankTree := .node 8192 node04_0016 node04_0017
theorem node05_0008Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0008 := ReverseTree.node node04_0016Reverse node04_0017Reverse
theorem node05_0008Scan : node05_0008.scanTree (State.two 10000381534660490391 10000381534975763912)=some (State.two 10000429173133443200 10000429175214688324) := scan_node node04_0016Scan node04_0017Scan
theorem node05_0008Size : node05_0008.size=16384 := by
  change node04_0016.size+node04_0017.size=16384
  rw [node04_0016Size,node04_0017Size]

def node05_0009 : RankTree := .node 8192 node04_0018 node04_0019
theorem node05_0009Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0009 := ReverseTree.node node04_0018Reverse node04_0019Reverse
theorem node05_0009Scan : node05_0009.scanTree (State.two 10000429173133443200 10000429175214688324)=some (State.two 10000476817203119768 10000476819169008601) := scan_node node04_0018Scan node04_0019Scan
theorem node05_0009Size : node05_0009.size=16384 := by
  change node04_0018.size+node04_0019.size=16384
  rw [node04_0018Size,node04_0019Size]

def node05_0010 : RankTree := .node 8192 node04_0020 node04_0021
theorem node05_0010Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0010 := ReverseTree.node node04_0020Reverse node04_0021Reverse
theorem node05_0010Scan : node05_0010.scanTree (State.two 10000476817203119768 10000476819169008601)=some (State.two 10000524570757081201 10000524571784975125) := scan_node node04_0020Scan node04_0021Scan
theorem node05_0010Size : node05_0010.size=16384 := by
  change node04_0020.size+node04_0021.size=16384
  rw [node04_0020Size,node04_0021Size]

def node05_0011 : RankTree := .node 8192 node04_0022 node04_0023
theorem node05_0011Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0011 := ReverseTree.node node04_0022Reverse node04_0023Reverse
theorem node05_0011Scan : node05_0011.scanTree (State.two 10000524570757081201 10000524571784975125)=some (State.two 10000572306856204500 10000572308693959212) := scan_node node04_0022Scan node04_0023Scan
theorem node05_0011Size : node05_0011.size=16384 := by
  change node04_0022.size+node04_0023.size=16384
  rw [node04_0022Size,node04_0023Size]

def node05_0012 : RankTree := .node 8192 node04_0024 node04_0025
theorem node05_0012Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0012 := ReverseTree.node node04_0024Reverse node04_0025Reverse
theorem node05_0012Scan : node05_0012.scanTree (State.two 10000572306856204500 10000572308693959212)=some (State.two 10000619947780213761 10000619954104965124) := scan_node node04_0024Scan node04_0025Scan
theorem node05_0012Size : node05_0012.size=16384 := by
  change node04_0024.size+node04_0025.size=16384
  rw [node04_0024Size,node04_0025Size]

def node05_0013 : RankTree := .node 8192 node04_0026 node04_0027
theorem node05_0013Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0013 := ReverseTree.node node04_0026Reverse node04_0027Reverse
theorem node05_0013Scan : node05_0013.scanTree (State.two 10000619947780213761 10000619954104965124)=some (State.two 10000667718684298756 10000667719659377651) := scan_node node04_0026Scan node04_0027Scan
theorem node05_0013Size : node05_0013.size=16384 := by
  change node04_0026.size+node04_0027.size=16384
  rw [node04_0026Size,node04_0027Size]

def node05_0014 : RankTree := .node 8192 node04_0028 node04_0029
theorem node05_0014Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0014 := ReverseTree.node node04_0028Reverse node04_0029Reverse
theorem node05_0014Scan : node05_0014.scanTree (State.two 10000667718684298756 10000667719659377651)=some (State.two 10000715375856411361 10000715380135139528) := scan_node node04_0028Scan node04_0029Scan
theorem node05_0014Size : node05_0014.size=16384 := by
  change node04_0028.size+node04_0029.size=16384
  rw [node04_0028Size,node04_0029Size]

def node05_0015 : RankTree := .node 8192 node04_0030 node04_0031
theorem node05_0015Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0015 := ReverseTree.node node04_0030Reverse node04_0031Reverse
theorem node05_0015Scan : node05_0015.scanTree (State.two 10000715375856411361 10000715380135139528)=some (State.two 10000763108534100872 10000763108843203125) := scan_node node04_0030Scan node04_0031Scan
theorem node05_0015Size : node05_0015.size=16384 := by
  change node04_0030.size+node04_0031.size=16384
  rw [node04_0030Size,node04_0031Size]

def node05_0016 : RankTree := .node 8192 node04_0032 node04_0033
theorem node05_0016Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0016 := ReverseTree.node node04_0032Reverse node04_0033Reverse
theorem node05_0016Scan : node05_0016.scanTree (State.two 10000763108534100872 10000763108843203125)=some (State.two 10000810783379146752 10000810784603462908) := scan_node node04_0032Scan node04_0033Scan
theorem node05_0016Size : node05_0016.size=16384 := by
  change node04_0032.size+node04_0033.size=16384
  rw [node04_0032Size,node04_0033Size]

def node05_0017 : RankTree := .node 8192 node04_0034 node04_0035
theorem node05_0017Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0017 := ReverseTree.node node04_0034Reverse node04_0035Reverse
theorem node05_0017Scan : node05_0017.scanTree (State.two 10000810783379146752 10000810784603462908)=some (State.two 10000858529895074888 10000858531474040409) := scan_node node04_0034Scan node04_0035Scan
theorem node05_0017Size : node05_0017.size=16384 := by
  change node04_0034.size+node04_0035.size=16384
  rw [node04_0034Size,node04_0035Size]

def node05_0018 : RankTree := .node 8192 node04_0036 node04_0037
theorem node05_0018Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0018 := ReverseTree.node node04_0036Reverse node04_0037Reverse
theorem node05_0018Scan : node05_0018.scanTree (State.two 10000858529895074888 10000858531474040409)=some (State.two 10000906189100799844 10000906195425641721) := scan_node node04_0036Scan node04_0037Scan
theorem node05_0018Size : node05_0018.size=16384 := by
  change node04_0036.size+node04_0037.size=16384
  rw [node04_0036Size,node04_0037Size]

def node05_0019 : RankTree := .node 8192 node04_0038 node04_0039
theorem node05_0019Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0019 := ReverseTree.node node04_0038Reverse node04_0039Reverse
theorem node05_0019Scan : node05_0019.scanTree (State.two 10000906189100799844 10000906195425641721)=some (State.two 10000953922191430464 10000953922710131275) := scan_node node04_0038Scan node04_0039Scan
theorem node05_0019Size : node05_0019.size=16384 := by
  change node04_0038.size+node04_0039.size=16384
  rw [node04_0038Size,node04_0039Size]

def node05_0020 : RankTree := .node 8192 node04_0040 node04_0041
theorem node05_0020Reverse : ReverseTree 10000000000000000001 10001000000000000000 node05_0020 := ReverseTree.node node04_0040Reverse node04_0041Reverse
theorem node05_0020Scan : node05_0020.scanTree (State.two 10000953922191430464 10000953922710131275)=some (State.two 10000999999072258568 10000999999375492900) := scan_node node04_0040Scan node04_0041Scan
theorem node05_0020Size : node05_0020.size=15856 := by
  change node04_0040.size+node04_0041.size=15856
  rw [node04_0040Size,node04_0041Size]

end Erdos938Finite.Data
