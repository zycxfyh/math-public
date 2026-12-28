import Lean938Data.TreeL03G000
import Lean938Data.TreeL03G001

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node04_0000 : RankTree := .node 4096 node03_0000 node03_0001
theorem node04_0000Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0000 := ReverseTree.node node03_0000Reverse node03_0001Reverse
theorem node04_0000Scan : node04_0000.scanTree State.empty=some (State.two 10000023815817610924 10000023817224593476) := scan_node node03_0000Scan node03_0001Scan
theorem node04_0000Size : node04_0000.size=8192 := by
  change node03_0000.size+node03_0001.size=8192
  rw [node03_0000Size,node03_0001Size]

def node04_0001 : RankTree := .node 4096 node03_0002 node03_0003
theorem node04_0001Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0001 := ReverseTree.node node03_0002Reverse node03_0003Reverse
theorem node04_0001Scan : node04_0001.scanTree (State.two 10000023815817610924 10000023817224593476)=some (State.two 10000047755918246697 10000047762033884944) := scan_node node03_0002Scan node03_0003Scan
theorem node04_0001Size : node04_0001.size=8192 := by
  change node03_0002.size+node03_0003.size=8192
  rw [node03_0002Size,node03_0003Size]

def node04_0002 : RankTree := .node 4096 node03_0004 node03_0005
theorem node04_0002Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0002 := ReverseTree.node node03_0004Reverse node03_0005Reverse
theorem node04_0002Scan : node04_0002.scanTree (State.two 10000047755918246697 10000047762033884944)=some (State.two 10000071540888705152 10000071542432816784) := scan_node node03_0004Scan node03_0005Scan
theorem node04_0002Size : node04_0002.size=8192 := by
  change node03_0004.size+node03_0005.size=8192
  rw [node03_0004Size,node03_0005Size]

def node04_0003 : RankTree := .node 4096 node03_0006 node03_0007
theorem node04_0003Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0003 := ReverseTree.node node03_0006Reverse node03_0007Reverse
theorem node04_0003Scan : node04_0003.scanTree (State.two 10000071540888705152 10000071542432816784)=some (State.two 10000095392430464049 10000095397522409144) := scan_node node03_0006Scan node03_0007Scan
theorem node04_0003Size : node04_0003.size=8192 := by
  change node03_0006.size+node03_0007.size=8192
  rw [node03_0006Size,node03_0007Size]

def node04_0004 : RankTree := .node 4096 node03_0008 node03_0009
theorem node04_0004Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0004 := ReverseTree.node node03_0008Reverse node03_0009Reverse
theorem node04_0004Scan : node04_0004.scanTree (State.two 10000095392430464049 10000095397522409144)=some (State.two 10000119217158180100 10000119218813631292) := scan_node node03_0008Scan node03_0009Scan
theorem node04_0004Size : node04_0004.size=8192 := by
  change node03_0008.size+node03_0009.size=8192
  rw [node03_0008Size,node03_0009Size]

def node04_0005 : RankTree := .node 4096 node03_0010 node03_0011
theorem node04_0005Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0005 := ReverseTree.node node03_0010Reverse node03_0011Reverse
theorem node04_0005Scan : node04_0005.scanTree (State.two 10000119217158180100 10000119218813631292)=some (State.two 10000143048238877284 10000143048359874375) := scan_node node03_0010Scan node03_0011Scan
theorem node04_0005Size : node04_0005.size=8192 := by
  change node03_0010.size+node03_0011.size=8192
  rw [node03_0010Size,node03_0011Size]

def node04_0006 : RankTree := .node 4096 node03_0012 node03_0013
theorem node04_0006Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0006 := ReverseTree.node node03_0012Reverse node03_0013Reverse
theorem node04_0006Scan : node04_0006.scanTree (State.two 10000143048238877284 10000143048359874375)=some (State.two 10000166941061672328 10000166942594051136) := scan_node node03_0012Scan node03_0013Scan
theorem node04_0006Size : node04_0006.size=8192 := by
  change node03_0012.size+node03_0013.size=8192
  rw [node03_0012Size,node03_0013Size]

def node04_0007 : RankTree := .node 4096 node03_0014 node03_0015
theorem node04_0007Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0007 := ReverseTree.node node03_0014Reverse node03_0015Reverse
theorem node04_0007Scan : node04_0007.scanTree (State.two 10000166941061672328 10000166942594051136)=some (State.two 10000190748433152400 10000190750926408832) := scan_node node03_0014Scan node03_0015Scan
theorem node04_0007Size : node04_0007.size=8192 := by
  change node03_0014.size+node03_0015.size=8192
  rw [node03_0014Size,node03_0015Size]

def node04_0008 : RankTree := .node 4096 node03_0016 node03_0017
theorem node04_0008Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0008 := ReverseTree.node node03_0016Reverse node03_0017Reverse
theorem node04_0008Scan : node04_0008.scanTree (State.two 10000190748433152400 10000190750926408832)=some (State.two 10000214623871444025 10000214630196067216) := scan_node node03_0016Scan node03_0017Scan
theorem node04_0008Size : node04_0008.size=8192 := by
  change node03_0016.size+node03_0017.size=8192
  rw [node03_0016Size,node03_0017Size]

def node04_0009 : RankTree := .node 4096 node03_0018 node03_0019
theorem node04_0009Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0009 := ReverseTree.node node03_0018Reverse node03_0019Reverse
theorem node04_0009Scan : node04_0009.scanTree (State.two 10000214623871444025 10000214630196067216)=some (State.two 10000238478073459200 10000238480364344689) := scan_node node03_0018Scan node03_0019Scan
theorem node04_0009Size : node04_0009.size=8192 := by
  change node03_0018.size+node03_0019.size=8192
  rw [node03_0018Size,node03_0019Size]

def node04_0010 : RankTree := .node 4096 node03_0020 node03_0021
theorem node04_0010Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0010 := ReverseTree.node node03_0020Reverse node03_0021Reverse
theorem node04_0010Scan : node04_0010.scanTree (State.two 10000238478073459200 10000238480364344689)=some (State.two 10000262381158169316 10000262387482807609) := scan_node node03_0020Scan node03_0021Scan
theorem node04_0010Size : node04_0010.size=8192 := by
  change node03_0020.size+node03_0021.size=8192
  rw [node03_0020Size,node03_0021Size]

def node04_0011 : RankTree := .node 4096 node03_0022 node03_0023
theorem node04_0011Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0011 := ReverseTree.node node03_0022Reverse node03_0023Reverse
theorem node04_0011Scan : node04_0011.scanTree (State.two 10000262381158169316 10000262387482807609)=some (State.two 10000286278437065000 10000286281980555625) := scan_node node03_0022Scan node03_0023Scan
theorem node04_0011Size : node04_0011.size=8192 := by
  change node03_0022.size+node03_0023.size=8192
  rw [node03_0022Size,node03_0023Size]

def node04_0012 : RankTree := .node 4096 node03_0024 node03_0025
theorem node04_0012Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0012 := ReverseTree.node node03_0024Reverse node03_0025Reverse
theorem node04_0012Scan : node04_0012.scanTree (State.two 10000286278437065000 10000286281980555625)=some (State.two 10000310110760048625 10000310113260316249) := scan_node node03_0024Scan node03_0025Scan
theorem node04_0012Size : node04_0012.size=8192 := by
  change node03_0024.size+node03_0025.size=8192
  rw [node03_0024Size,node03_0025Size]

def node04_0013 : RankTree := .node 4096 node03_0026 node03_0027
theorem node04_0013Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0013 := ReverseTree.node node03_0026Reverse node03_0027Reverse
theorem node04_0013Scan : node04_0013.scanTree (State.two 10000310110760048625 10000310113260316249)=some (State.two 10000333894949775432 10000333896931549728) := scan_node node03_0026Scan node03_0027Scan
theorem node04_0013Size : node04_0013.size=8192 := by
  change node03_0026.size+node03_0027.size=8192
  rw [node03_0026Size,node03_0027Size]

def node04_0014 : RankTree := .node 4096 node03_0028 node03_0029
theorem node04_0014Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0014 := ReverseTree.node node03_0028Reverse node03_0029Reverse
theorem node04_0014Scan : node04_0014.scanTree (State.two 10000333894949775432 10000333896931549728)=some (State.two 10000357765670498000 10000357769580355984) := scan_node node03_0028Scan node03_0029Scan
theorem node04_0014Size : node04_0014.size=8192 := by
  change node03_0028.size+node03_0029.size=8192
  rw [node03_0028Size,node03_0029Size]

def node04_0015 : RankTree := .node 4096 node03_0030 node03_0031
theorem node04_0015Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0015 := ReverseTree.node node03_0030Reverse node03_0031Reverse
theorem node04_0015Scan : node04_0015.scanTree (State.two 10000357765670498000 10000357769580355984)=some (State.two 10000381534660490391 10000381534975763912) := scan_node node03_0030Scan node03_0031Scan
theorem node04_0015Size : node04_0015.size=8192 := by
  change node03_0030.size+node03_0031.size=8192
  rw [node03_0030Size,node03_0031Size]

def node04_0016 : RankTree := .node 4096 node03_0032 node03_0033
theorem node04_0016Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0016 := ReverseTree.node node03_0032Reverse node03_0033Reverse
theorem node04_0016Scan : node04_0016.scanTree (State.two 10000381534660490391 10000381534975763912)=some (State.two 10000405362767113009 10000405362984873608) := scan_node node03_0032Scan node03_0033Scan
theorem node04_0016Size : node04_0016.size=8192 := by
  change node03_0032.size+node03_0033.size=8192
  rw [node03_0032Size,node03_0033Size]

def node04_0017 : RankTree := .node 4096 node03_0034 node03_0035
theorem node04_0017Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0017 := ReverseTree.node node03_0034Reverse node03_0035Reverse
theorem node04_0017Scan : node04_0017.scanTree (State.two 10000405362767113009 10000405362984873608)=some (State.two 10000429173133443200 10000429175214688324) := scan_node node03_0034Scan node03_0035Scan
theorem node04_0017Size : node04_0017.size=8192 := by
  change node03_0034.size+node03_0035.size=8192
  rw [node03_0034Size,node03_0035Size]

def node04_0018 : RankTree := .node 4096 node03_0036 node03_0037
theorem node04_0018Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0018 := ReverseTree.node node03_0036Reverse node03_0037Reverse
theorem node04_0018Scan : node04_0018.scanTree (State.two 10000429173133443200 10000429175214688324)=some (State.two 10000453011663110832 10000453012633649124) := scan_node node03_0036Scan node03_0037Scan
theorem node04_0018Size : node04_0018.size=8192 := by
  change node03_0036.size+node03_0037.size=8192
  rw [node03_0036Size,node03_0037Size]

def node04_0019 : RankTree := .node 4096 node03_0038 node03_0039
theorem node04_0019Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0019 := ReverseTree.node node03_0038Reverse node03_0039Reverse
theorem node04_0019Scan : node04_0019.scanTree (State.two 10000453011663110832 10000453012633649124)=some (State.two 10000476817203119768 10000476819169008601) := scan_node node03_0038Scan node03_0039Scan
theorem node04_0019Size : node04_0019.size=8192 := by
  change node03_0038.size+node03_0039.size=8192
  rw [node03_0038Size,node03_0039Size]

def node04_0020 : RankTree := .node 4096 node03_0040 node03_0041
theorem node04_0020Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0020 := ReverseTree.node node03_0040Reverse node03_0041Reverse
theorem node04_0020Scan : node04_0020.scanTree (State.two 10000476817203119768 10000476819169008601)=some (State.two 10000500714216615328 10000500720247648900) := scan_node node03_0040Scan node03_0041Scan
theorem node04_0020Size : node04_0020.size=8192 := by
  change node03_0040.size+node03_0041.size=8192
  rw [node03_0040Size,node03_0041Size]

def node04_0021 : RankTree := .node 4096 node03_0042 node03_0043
theorem node04_0021Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0021 := ReverseTree.node node03_0042Reverse node03_0043Reverse
theorem node04_0021Scan : node04_0021.scanTree (State.two 10000500714216615328 10000500720247648900)=some (State.two 10000524570757081201 10000524571784975125) := scan_node node03_0042Scan node03_0043Scan
theorem node04_0021Size : node04_0021.size=8192 := by
  change node03_0042.size+node03_0043.size=8192
  rw [node03_0042Size,node03_0043Size]

def node04_0022 : RankTree := .node 4096 node03_0044 node03_0045
theorem node04_0022Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0022 := ReverseTree.node node03_0044Reverse node03_0045Reverse
theorem node04_0022Scan : node04_0022.scanTree (State.two 10000524570757081201 10000524571784975125)=some (State.two 10000548459243326884 10000548465568055641) := scan_node node03_0044Scan node03_0045Scan
theorem node04_0022Size : node04_0022.size=8192 := by
  change node03_0044.size+node03_0045.size=8192
  rw [node03_0044Size,node03_0045Size]

def node04_0023 : RankTree := .node 4096 node03_0046 node03_0047
theorem node04_0023Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0023 := ReverseTree.node node03_0046Reverse node03_0047Reverse
theorem node04_0023Scan : node04_0023.scanTree (State.two 10000548459243326884 10000548465568055641)=some (State.two 10000572306856204500 10000572308693959212) := scan_node node03_0046Scan node03_0047Scan
theorem node04_0023Size : node04_0023.size=8192 := by
  change node03_0046.size+node03_0047.size=8192
  rw [node03_0046Size,node03_0047Size]

def node04_0024 : RankTree := .node 4096 node03_0048 node03_0049
theorem node04_0024Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0024 := ReverseTree.node node03_0048Reverse node03_0049Reverse
theorem node04_0024Scan : node04_0024.scanTree (State.two 10000572306856204500 10000572308693959212)=some (State.two 10000596208085693056 10000596208886361000) := scan_node node03_0048Scan node03_0049Scan
theorem node04_0024Size : node04_0024.size=8192 := by
  change node03_0048.size+node03_0049.size=8192
  rw [node03_0048Size,node03_0049Size]

def node04_0025 : RankTree := .node 4096 node03_0050 node03_0051
theorem node04_0025Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0025 := ReverseTree.node node03_0050Reverse node03_0051Reverse
theorem node04_0025Scan : node04_0025.scanTree (State.two 10000596208085693056 10000596208886361000)=some (State.two 10000619947780213761 10000619954104965124) := scan_node node03_0050Scan node03_0051Scan
theorem node04_0025Size : node04_0025.size=8192 := by
  change node03_0050.size+node03_0051.size=8192
  rw [node03_0050Size,node03_0051Size]

def node04_0026 : RankTree := .node 4096 node03_0052 node03_0053
theorem node04_0026Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0026 := ReverseTree.node node03_0052Reverse node03_0053Reverse
theorem node04_0026Scan : node04_0026.scanTree (State.two 10000619947780213761 10000619954104965124)=some (State.two 10000643880653686225 10000643886978445156) := scan_node node03_0052Scan node03_0053Scan
theorem node04_0026Size : node04_0026.size=8192 := by
  change node03_0052.size+node03_0053.size=8192
  rw [node03_0052Size,node03_0053Size]

def node04_0027 : RankTree := .node 4096 node03_0054 node03_0055
theorem node04_0027Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0027 := ReverseTree.node node03_0054Reverse node03_0055Reverse
theorem node04_0027Scan : node04_0027.scanTree (State.two 10000643880653686225 10000643886978445156)=some (State.two 10000667718684298756 10000667719659377651) := scan_node node03_0054Scan node03_0055Scan
theorem node04_0027Size : node04_0027.size=8192 := by
  change node03_0054.size+node03_0055.size=8192
  rw [node03_0054Size,node03_0055Size]

def node04_0028 : RankTree := .node 4096 node03_0056 node03_0057
theorem node04_0028Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0028 := ReverseTree.node node03_0056Reverse node03_0057Reverse
theorem node04_0028Scan : node04_0028.scanTree (State.two 10000667718684298756 10000667719659377651)=some (State.two 10000691531444226001 10000691533867530528) := scan_node node03_0056Scan node03_0057Scan
theorem node04_0028Size : node04_0028.size=8192 := by
  change node03_0056.size+node03_0057.size=8192
  rw [node03_0056Size,node03_0057Size]

def node04_0029 : RankTree := .node 4096 node03_0058 node03_0059
theorem node04_0029Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0029 := ReverseTree.node node03_0058Reverse node03_0059Reverse
theorem node04_0029Scan : node04_0029.scanTree (State.two 10000691531444226001 10000691533867530528)=some (State.two 10000715375856411361 10000715380135139528) := scan_node node03_0058Scan node03_0059Scan
theorem node04_0029Size : node04_0029.size=8192 := by
  change node03_0058.size+node03_0059.size=8192
  rw [node03_0058Size,node03_0059Size]

def node04_0030 : RankTree := .node 4096 node03_0060 node03_0061
theorem node04_0030Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0030 := ReverseTree.node node03_0060Reverse node03_0061Reverse
theorem node04_0030Scan : node04_0030.scanTree (State.two 10000715375856411361 10000715380135139528)=some (State.two 10000739283544913401 10000739289869702500) := scan_node node03_0060Scan node03_0061Scan
theorem node04_0030Size : node04_0030.size=8192 := by
  change node03_0060.size+node03_0061.size=8192
  rw [node03_0060Size,node03_0061Size]

def node04_0031 : RankTree := .node 4096 node03_0062 node03_0063
theorem node04_0031Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0031 := ReverseTree.node node03_0062Reverse node03_0063Reverse
theorem node04_0031Scan : node04_0031.scanTree (State.two 10000739283544913401 10000739289869702500)=some (State.two 10000763108534100872 10000763108843203125) := scan_node node03_0062Scan node03_0063Scan
theorem node04_0031Size : node04_0031.size=8192 := by
  change node03_0062.size+node03_0063.size=8192
  rw [node03_0062Size,node03_0063Size]

def node04_0032 : RankTree := .node 4096 node03_0064 node03_0065
theorem node04_0032Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0032 := ReverseTree.node node03_0064Reverse node03_0065Reverse
theorem node04_0032Scan : node04_0032.scanTree (State.two 10000763108534100872 10000763108843203125)=some (State.two 10000786925421087732 10000786927161414475) := scan_node node03_0064Scan node03_0065Scan
theorem node04_0032Size : node04_0032.size=8192 := by
  change node03_0064.size+node03_0065.size=8192
  rw [node03_0064Size,node03_0065Size]

def node04_0033 : RankTree := .node 4096 node03_0066 node03_0067
theorem node04_0033Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0033 := ReverseTree.node node03_0066Reverse node03_0067Reverse
theorem node04_0033Scan : node04_0033.scanTree (State.two 10000786925421087732 10000786927161414475)=some (State.two 10000810783379146752 10000810784603462908) := scan_node node03_0066Scan node03_0067Scan
theorem node04_0033Size : node04_0033.size=8192 := by
  change node03_0066.size+node03_0067.size=8192
  rw [node03_0066Size,node03_0067Size]

def node04_0034 : RankTree := .node 4096 node03_0068 node03_0069
theorem node04_0034Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0034 := ReverseTree.node node03_0068Reverse node03_0069Reverse
theorem node04_0034Scan : node04_0034.scanTree (State.two 10000810783379146752 10000810784603462908)=some (State.two 10000834656326771816 10000834658320935375) := scan_node node03_0068Scan node03_0069Scan
theorem node04_0034Size : node04_0034.size=8192 := by
  change node03_0068.size+node03_0069.size=8192
  rw [node03_0068Size,node03_0069Size]

def node04_0035 : RankTree := .node 4096 node03_0070 node03_0071
theorem node04_0035Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0035 := ReverseTree.node node03_0070Reverse node03_0071Reverse
theorem node04_0035Scan : node04_0035.scanTree (State.two 10000834656326771816 10000834658320935375)=some (State.two 10000858529895074888 10000858531474040409) := scan_node node03_0070Scan node03_0071Scan
theorem node04_0035Size : node04_0035.size=8192 := by
  change node03_0070.size+node03_0071.size=8192
  rw [node03_0070Size,node03_0071Size]

def node04_0036 : RankTree := .node 4096 node03_0072 node03_0073
theorem node04_0036Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0036 := ReverseTree.node node03_0072Reverse node03_0073Reverse
theorem node04_0036Scan : node04_0036.scanTree (State.two 10000858529895074888 10000858531474040409)=some (State.two 10000882366622227296 10000882369009015096) := scan_node node03_0072Scan node03_0073Scan
theorem node04_0036Size : node04_0036.size=8192 := by
  change node03_0072.size+node03_0073.size=8192
  rw [node03_0072Size,node03_0073Size]

def node04_0037 : RankTree := .node 4096 node03_0074 node03_0075
theorem node04_0037Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0037 := ReverseTree.node node03_0074Reverse node03_0075Reverse
theorem node04_0037Scan : node04_0037.scanTree (State.two 10000882366622227296 10000882369009015096)=some (State.two 10000906189100799844 10000906195425641721) := scan_node node03_0074Scan node03_0075Scan
theorem node04_0037Size : node04_0037.size=8192 := by
  change node03_0074.size+node03_0075.size=8192
  rw [node03_0074Size,node03_0075Size]

def node04_0038 : RankTree := .node 4096 node03_0076 node03_0077
theorem node04_0038Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0038 := ReverseTree.node node03_0076Reverse node03_0077Reverse
theorem node04_0038Scan : node04_0038.scanTree (State.two 10000906189100799844 10000906195425641721)=some (State.two 10000930030579735408 10000930033601731872) := scan_node node03_0076Scan node03_0077Scan
theorem node04_0038Size : node04_0038.size=8192 := by
  change node03_0076.size+node03_0077.size=8192
  rw [node03_0076Size,node03_0077Size]

def node04_0039 : RankTree := .node 4096 node03_0078 node03_0079
theorem node04_0039Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0039 := ReverseTree.node node03_0078Reverse node03_0079Reverse
theorem node04_0039Scan : node04_0039.scanTree (State.two 10000930030579735408 10000930033601731872)=some (State.two 10000953922191430464 10000953922710131275) := scan_node node03_0078Scan node03_0079Scan
theorem node04_0039Size : node04_0039.size=8192 := by
  change node03_0078.size+node03_0079.size=8192
  rw [node03_0078Size,node03_0079Size]

def node04_0040 : RankTree := .node 4096 node03_0080 node03_0081
theorem node04_0040Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0040 := ReverseTree.node node03_0080Reverse node03_0081Reverse
theorem node04_0040Scan : node04_0040.scanTree (State.two 10000953922191430464 10000953922710131275)=some (State.two 10000977708844651592 10000977710540604516) := scan_node node03_0080Scan node03_0081Scan
theorem node04_0040Size : node04_0040.size=8192 := by
  change node03_0080.size+node03_0081.size=8192
  rw [node03_0080Size,node03_0081Size]

def node04_0041 : RankTree := .node 4096 node03_0082 node03_0083
theorem node04_0041Reverse : ReverseTree 10000000000000000001 10001000000000000000 node04_0041 := ReverseTree.node node03_0082Reverse node03_0083Reverse
theorem node04_0041Scan : node04_0041.scanTree (State.two 10000977708844651592 10000977710540604516)=some (State.two 10000999999072258568 10000999999375492900) := scan_node node03_0082Scan node03_0083Scan
theorem node04_0041Size : node04_0041.size=7664 := by
  change node03_0082.size+node03_0083.size=7664
  rw [node03_0082Size,node03_0083Size]

end Erdos938Finite.Data
