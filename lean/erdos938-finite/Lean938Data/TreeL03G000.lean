import Lean938Data.TreeL02G000
import Lean938Data.TreeL02G001

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node03_0000 : RankTree := .node 2048 node02_0000 node02_0001
theorem node03_0000Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0000 := ReverseTree.node node02_0000Reverse node02_0001Reverse
theorem node03_0000Scan : node03_0000.scanTree State.empty=some (State.two 10000011900359197728 10000011901751729764) := scan_node node02_0000Scan node02_0001Scan
theorem node03_0000Size : node03_0000.size=4096 := by
  change node02_0000.size+node02_0001.size=4096
  rw [node02_0000Size,node02_0001Size]

def node03_0001 : RankTree := .node 2048 node02_0002 node02_0003
theorem node03_0001Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0001 := ReverseTree.node node02_0002Reverse node02_0003Reverse
theorem node03_0001Scan : node03_0001.scanTree (State.two 10000011900359197728 10000011901751729764)=some (State.two 10000023815817610924 10000023817224593476) := scan_node node02_0002Scan node02_0003Scan
theorem node03_0001Size : node03_0001.size=4096 := by
  change node02_0002.size+node02_0003.size=4096
  rw [node02_0002Size,node02_0003Size]

def node03_0002 : RankTree := .node 2048 node02_0004 node02_0005
theorem node03_0002Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0002 := ReverseTree.node node02_0004Reverse node02_0005Reverse
theorem node03_0002Scan : node03_0002.scanTree (State.two 10000023815817610924 10000023817224593476)=some (State.two 10000035776976522489 10000035781593664968) := scan_node node02_0004Scan node02_0005Scan
theorem node03_0002Size : node03_0002.size=4096 := by
  change node02_0004.size+node02_0005.size=4096
  rw [node02_0004Size,node02_0005Size]

def node03_0003 : RankTree := .node 2048 node02_0006 node02_0007
theorem node03_0003Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0003 := ReverseTree.node node02_0006Reverse node02_0007Reverse
theorem node03_0003Scan : node03_0003.scanTree (State.two 10000035776976522489 10000035781593664968)=some (State.two 10000047755918246697 10000047762033884944) := scan_node node02_0006Scan node02_0007Scan
theorem node03_0003Size : node03_0003.size=4096 := by
  change node02_0006.size+node02_0007.size=4096
  rw [node02_0006Size,node02_0007Size]

def node03_0004 : RankTree := .node 2048 node02_0008 node02_0009
theorem node03_0004Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0004 := ReverseTree.node node02_0008Reverse node02_0009Reverse
theorem node03_0004Scan : node03_0004.scanTree (State.two 10000047755918246697 10000047762033884944)=some (State.two 10000059709150984201 10000059714113371056) := scan_node node02_0008Scan node02_0009Scan
theorem node03_0004Size : node03_0004.size=4096 := by
  change node02_0008.size+node02_0009.size=4096
  rw [node02_0008Size,node02_0009Size]

def node03_0005 : RankTree := .node 2048 node02_0010 node02_0011
theorem node03_0005Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0005 := ReverseTree.node node02_0010Reverse node02_0011Reverse
theorem node03_0005Scan : node03_0005.scanTree (State.two 10000059709150984201 10000059714113371056)=some (State.two 10000071540888705152 10000071542432816784) := scan_node node02_0010Scan node02_0011Scan
theorem node03_0005Size : node03_0005.size=4096 := by
  change node02_0010.size+node02_0011.size=4096
  rw [node02_0010Size,node02_0011Size]

def node03_0006 : RankTree := .node 2048 node02_0012 node02_0013
theorem node03_0006Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0006 := ReverseTree.node node02_0012Reverse node02_0013Reverse
theorem node03_0006Scan : node03_0006.scanTree (State.two 10000071540888705152 10000071542432816784)=some (State.two 10000083458297320587 10000083464265794449) := scan_node node02_0012Scan node02_0013Scan
theorem node03_0006Size : node03_0006.size=4096 := by
  change node02_0012.size+node02_0013.size=4096
  rw [node02_0012Size,node02_0013Size]

def node03_0007 : RankTree := .node 2048 node02_0014 node02_0015
theorem node03_0007Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0007 := ReverseTree.node node02_0014Reverse node02_0015Reverse
theorem node03_0007Scan : node03_0007.scanTree (State.two 10000083458297320587 10000083464265794449)=some (State.two 10000095392430464049 10000095397522409144) := scan_node node02_0014Scan node02_0015Scan
theorem node03_0007Size : node03_0007.size=4096 := by
  change node02_0014.size+node02_0015.size=4096
  rw [node02_0014Size,node02_0015Size]

def node03_0008 : RankTree := .node 2048 node02_0016 node02_0017
theorem node03_0008Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0008 := ReverseTree.node node02_0016Reverse node02_0017Reverse
theorem node03_0008Scan : node03_0008.scanTree (State.two 10000095392430464049 10000095397522409144)=some (State.two 10000107317003360256 10000107317205717075) := scan_node node02_0016Scan node02_0017Scan
theorem node03_0008Size : node03_0008.size=4096 := by
  change node02_0016.size+node02_0017.size=4096
  rw [node02_0016Size,node02_0017Size]

def node03_0009 : RankTree := .node 2048 node02_0018 node02_0019
theorem node03_0009Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0009 := ReverseTree.node node02_0018Reverse node02_0019Reverse
theorem node03_0009Scan : node03_0009.scanTree (State.two 10000107317003360256 10000107317205717075)=some (State.two 10000119217158180100 10000119218813631292) := scan_node node02_0018Scan node02_0019Scan
theorem node03_0009Size : node03_0009.size=4096 := by
  change node02_0018.size+node02_0019.size=4096
  rw [node02_0018Size,node02_0019Size]

def node03_0010 : RankTree := .node 2048 node02_0020 node02_0021
theorem node03_0010Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0010 := ReverseTree.node node02_0020Reverse node02_0021Reverse
theorem node03_0010Scan : node03_0010.scanTree (State.two 10000119217158180100 10000119218813631292)=some (State.two 10000131132694979236 10000131135177186125) := scan_node node02_0020Scan node02_0021Scan
theorem node03_0010Size : node03_0010.size=4096 := by
  change node02_0020.size+node02_0021.size=4096
  rw [node02_0020Size,node02_0021Size]

def node03_0011 : RankTree := .node 2048 node02_0022 node02_0023
theorem node03_0011Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0011 := ReverseTree.node node02_0022Reverse node02_0023Reverse
theorem node03_0011Scan : node03_0011.scanTree (State.two 10000131132694979236 10000131135177186125)=some (State.two 10000143048238877284 10000143048359874375) := scan_node node02_0022Scan node02_0023Scan
theorem node03_0011Size : node03_0011.size=4096 := by
  change node02_0022.size+node02_0023.size=4096
  rw [node02_0022Size,node02_0023Size]

def node03_0012 : RankTree := .node 2048 node02_0024 node02_0025
theorem node03_0012Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0012 := ReverseTree.node node02_0024Reverse node02_0025Reverse
theorem node03_0012Scan : node03_0012.scanTree (State.two 10000143048238877284 10000143048359874375)=some (State.two 10000154936517072012 10000154937752180000) := scan_node node02_0024Scan node02_0025Scan
theorem node03_0012Size : node03_0012.size=4096 := by
  change node02_0024.size+node02_0025.size=4096
  rw [node02_0024Size,node02_0025Size]

def node03_0013 : RankTree := .node 2048 node02_0026 node02_0027
theorem node03_0013Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0013 := ReverseTree.node node02_0026Reverse node02_0027Reverse
theorem node03_0013Scan : node03_0013.scanTree (State.two 10000154936517072012 10000154937752180000)=some (State.two 10000166941061672328 10000166942594051136) := scan_node node02_0026Scan node02_0027Scan
theorem node03_0013Size : node03_0013.size=4096 := by
  change node02_0026.size+node02_0027.size=4096
  rw [node02_0026Size,node02_0027Size]

def node03_0014 : RankTree := .node 2048 node02_0028 node02_0029
theorem node03_0014Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0014 := ReverseTree.node node02_0028Reverse node02_0029Reverse
theorem node03_0014Scan : node03_0014.scanTree (State.two 10000166941061672328 10000166942594051136)=some (State.two 10000178890712256968 10000178894101679163) := scan_node node02_0028Scan node02_0029Scan
theorem node03_0014Size : node03_0014.size=4096 := by
  change node02_0028.size+node02_0029.size=4096
  rw [node02_0028Size,node02_0029Size]

def node03_0015 : RankTree := .node 2048 node02_0030 node02_0031
theorem node03_0015Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0015 := ReverseTree.node node02_0030Reverse node02_0031Reverse
theorem node03_0015Scan : node03_0015.scanTree (State.two 10000178890712256968 10000178894101679163)=some (State.two 10000190748433152400 10000190750926408832) := scan_node node02_0030Scan node02_0031Scan
theorem node03_0015Size : node03_0015.size=4096 := by
  change node02_0030.size+node02_0031.size=4096
  rw [node02_0030Size,node02_0031Size]

def node03_0016 : RankTree := .node 2048 node02_0032 node02_0033
theorem node03_0016Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0016 := ReverseTree.node node02_0032Reverse node02_0033Reverse
theorem node03_0016Scan : node03_0016.scanTree (State.two 10000190748433152400 10000190750926408832)=some (State.two 10000202671937193283 10000202673578565375) := scan_node node02_0032Scan node02_0033Scan
theorem node03_0016Size : node03_0016.size=4096 := by
  change node02_0032.size+node02_0033.size=4096
  rw [node02_0032Size,node02_0033Size]

def node03_0017 : RankTree := .node 2048 node02_0034 node02_0035
theorem node03_0017Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0017 := ReverseTree.node node02_0034Reverse node02_0035Reverse
theorem node03_0017Scan : node03_0017.scanTree (State.two 10000202671937193283 10000202673578565375)=some (State.two 10000214623871444025 10000214630196067216) := scan_node node02_0034Scan node02_0035Scan
theorem node03_0017Size : node03_0017.size=4096 := by
  change node02_0034.size+node02_0035.size=4096
  rw [node02_0034Size,node02_0035Size]

def node03_0018 : RankTree := .node 2048 node02_0036 node02_0037
theorem node03_0018Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0018 := ReverseTree.node node02_0036Reverse node02_0037Reverse
theorem node03_0018Scan : node03_0018.scanTree (State.two 10000214623871444025 10000214630196067216)=some (State.two 10000226578527866709 10000226579310905292) := scan_node node02_0036Scan node02_0037Scan
theorem node03_0018Size : node03_0018.size=4096 := by
  change node02_0036.size+node02_0037.size=4096
  rw [node02_0036Size,node02_0037Size]

def node03_0019 : RankTree := .node 2048 node02_0038 node02_0039
theorem node03_0019Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0019 := ReverseTree.node node02_0038Reverse node02_0039Reverse
theorem node03_0019Scan : node03_0019.scanTree (State.two 10000226578527866709 10000226579310905292)=some (State.two 10000238478073459200 10000238480364344689) := scan_node node02_0038Scan node02_0039Scan
theorem node03_0019Size : node03_0019.size=4096 := by
  change node02_0038.size+node02_0039.size=4096
  rw [node02_0038Size,node02_0039Size]

def node03_0020 : RankTree := .node 2048 node02_0040 node02_0041
theorem node03_0020Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0020 := ReverseTree.node node02_0040Reverse node02_0041Reverse
theorem node03_0020Scan : node03_0020.scanTree (State.two 10000238478073459200 10000238480364344689)=some (State.two 10000250383322928001 10000250387277704116) := scan_node node02_0040Scan node02_0041Scan
theorem node03_0020Size : node03_0020.size=4096 := by
  change node02_0040.size+node02_0041.size=4096
  rw [node02_0040Size,node02_0041Size]

def node03_0021 : RankTree := .node 2048 node02_0042 node02_0043
theorem node03_0021Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0021 := ReverseTree.node node02_0042Reverse node02_0043Reverse
theorem node03_0021Scan : node03_0021.scanTree (State.two 10000250383322928001 10000250387277704116)=some (State.two 10000262381158169316 10000262387482807609) := scan_node node02_0042Scan node02_0043Scan
theorem node03_0021Size : node03_0021.size=4096 := by
  change node02_0042.size+node02_0043.size=4096
  rw [node02_0042Size,node02_0043Size]

def node03_0022 : RankTree := .node 2048 node02_0044 node02_0045
theorem node03_0022Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0022 := ReverseTree.node node02_0044Reverse node02_0045Reverse
theorem node03_0022Scan : node03_0022.scanTree (State.two 10000262381158169316 10000262387482807609)=some (State.two 10000274322078829156 10000274325751808000) := scan_node node02_0044Scan node02_0045Scan
theorem node03_0022Size : node03_0022.size=4096 := by
  change node02_0044.size+node02_0045.size=4096
  rw [node02_0044Size,node02_0045Size]

def node03_0023 : RankTree := .node 2048 node02_0046 node02_0047
theorem node03_0023Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0023 := ReverseTree.node node02_0046Reverse node02_0047Reverse
theorem node03_0023Scan : node03_0023.scanTree (State.two 10000274322078829156 10000274325751808000)=some (State.two 10000286278437065000 10000286281980555625) := scan_node node02_0046Scan node02_0047Scan
theorem node03_0023Size : node03_0023.size=4096 := by
  change node02_0046.size+node02_0047.size=4096
  rw [node02_0046Size,node02_0047Size]

def node03_0024 : RankTree := .node 2048 node02_0048 node02_0049
theorem node03_0024Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0024 := ReverseTree.node node02_0048Reverse node02_0049Reverse
theorem node03_0024Scan : node03_0024.scanTree (State.two 10000286278437065000 10000286281980555625)=some (State.two 10000298229240134596 10000298235564784225) := scan_node node02_0048Scan node02_0049Scan
theorem node03_0024Size : node03_0024.size=4096 := by
  change node02_0048.size+node02_0049.size=4096
  rw [node02_0048Size,node02_0049Size]

def node03_0025 : RankTree := .node 2048 node02_0050 node02_0051
theorem node03_0025Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0025 := ReverseTree.node node02_0050Reverse node02_0051Reverse
theorem node03_0025Scan : node03_0025.scanTree (State.two 10000298229240134596 10000298235564784225)=some (State.two 10000310110760048625 10000310113260316249) := scan_node node02_0050Scan node02_0051Scan
theorem node03_0025Size : node03_0025.size=4096 := by
  change node02_0050.size+node02_0051.size=4096
  rw [node02_0050Size,node02_0051Size]

def node03_0026 : RankTree := .node 2048 node02_0052 node02_0053
theorem node03_0026Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0026 := ReverseTree.node node02_0052Reverse node02_0053Reverse
theorem node03_0026Scan : node03_0026.scanTree (State.two 10000310110760048625 10000310113260316249)=some (State.two 10000321971988930624 10000321977240827407) := scan_node node02_0052Scan node02_0053Scan
theorem node03_0026Size : node03_0026.size=4096 := by
  change node02_0052.size+node02_0053.size=4096
  rw [node02_0052Size,node02_0053Size]

def node03_0027 : RankTree := .node 2048 node02_0054 node02_0055
theorem node03_0027Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0027 := ReverseTree.node node02_0054Reverse node02_0055Reverse
theorem node03_0027Scan : node03_0027.scanTree (State.two 10000321971988930624 10000321977240827407)=some (State.two 10000333894949775432 10000333896931549728) := scan_node node02_0054Scan node02_0055Scan
theorem node03_0027Size : node03_0027.size=4096 := by
  change node02_0054.size+node02_0055.size=4096
  rw [node02_0054Size,node02_0055Size]

def node03_0028 : RankTree := .node 2048 node02_0056 node02_0057
theorem node03_0028Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0028 := ReverseTree.node node02_0056Reverse node02_0057Reverse
theorem node03_0028Scan : node03_0028.scanTree (State.two 10000333894949775432 10000333896931549728)=some (State.two 10000345803311216896 10000345807021369851) := scan_node node02_0056Scan node02_0057Scan
theorem node03_0028Size : node03_0028.size=4096 := by
  change node02_0056.size+node02_0057.size=4096
  rw [node02_0056Size,node02_0057Size]

def node03_0029 : RankTree := .node 2048 node02_0058 node02_0059
theorem node03_0029Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0029 := ReverseTree.node node02_0058Reverse node02_0059Reverse
theorem node03_0029Scan : node03_0029.scanTree (State.two 10000345803311216896 10000345807021369851)=some (State.two 10000357765670498000 10000357769580355984) := scan_node node02_0058Scan node02_0059Scan
theorem node03_0029Size : node03_0029.size=4096 := by
  change node02_0058.size+node02_0059.size=4096
  rw [node02_0058Size,node02_0059Size]

def node03_0030 : RankTree := .node 2048 node02_0060 node02_0061
theorem node03_0030Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0030 := ReverseTree.node node02_0060Reverse node02_0061Reverse
theorem node03_0030Scan : node03_0030.scanTree (State.two 10000357765670498000 10000357769580355984)=some (State.two 10000369668484694448 10000369670614492916) := scan_node node02_0060Scan node02_0061Scan
theorem node03_0030Size : node03_0030.size=4096 := by
  change node02_0060.size+node02_0061.size=4096
  rw [node02_0060Size,node02_0061Size]

def node03_0031 : RankTree := .node 2048 node02_0062 node02_0063
theorem node03_0031Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0031 := ReverseTree.node node02_0062Reverse node02_0063Reverse
theorem node03_0031Scan : node03_0031.scanTree (State.two 10000369668484694448 10000369670614492916)=some (State.two 10000381534660490391 10000381534975763912) := scan_node node02_0062Scan node02_0063Scan
theorem node03_0031Size : node03_0031.size=4096 := by
  change node02_0062.size+node02_0063.size=4096
  rw [node02_0062Size,node02_0063Size]

def node03_0032 : RankTree := .node 2048 node02_0064 node02_0065
theorem node03_0032Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0032 := ReverseTree.node node02_0064Reverse node02_0065Reverse
theorem node03_0032Scan : node03_0032.scanTree (State.two 10000381534660490391 10000381534975763912)=some (State.two 10000393448976770312 10000393453391616900) := scan_node node02_0064Scan node02_0065Scan
theorem node03_0032Size : node03_0032.size=4096 := by
  change node02_0064.size+node02_0065.size=4096
  rw [node02_0064Size,node02_0065Size]

def node03_0033 : RankTree := .node 2048 node02_0066 node02_0067
theorem node03_0033Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0033 := ReverseTree.node node02_0066Reverse node02_0067Reverse
theorem node03_0033Scan : node03_0033.scanTree (State.two 10000393448976770312 10000393453391616900)=some (State.two 10000405362767113009 10000405362984873608) := scan_node node02_0066Scan node02_0067Scan
theorem node03_0033Size : node03_0033.size=4096 := by
  change node02_0066.size+node02_0067.size=4096
  rw [node02_0066Size,node02_0067Size]

def node03_0034 : RankTree := .node 2048 node02_0068 node02_0069
theorem node03_0034Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0034 := ReverseTree.node node02_0068Reverse node02_0069Reverse
theorem node03_0034Scan : node03_0034.scanTree (State.two 10000405362767113009 10000405362984873608)=some (State.two 10000417272149700496 10000417277000073800) := scan_node node02_0068Scan node02_0069Scan
theorem node03_0034Size : node03_0034.size=4096 := by
  change node02_0068.size+node02_0069.size=4096
  rw [node02_0068Size,node02_0069Size]

def node03_0035 : RankTree := .node 2048 node02_0070 node02_0071
theorem node03_0035Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0035 := ReverseTree.node node02_0070Reverse node02_0071Reverse
theorem node03_0035Scan : node03_0035.scanTree (State.two 10000417272149700496 10000417277000073800)=some (State.two 10000429173133443200 10000429175214688324) := scan_node node02_0070Scan node02_0071Scan
theorem node03_0035Size : node03_0035.size=4096 := by
  change node02_0070.size+node02_0071.size=4096
  rw [node02_0070Size,node02_0071Size]

def node03_0036 : RankTree := .node 2048 node02_0072 node02_0073
theorem node03_0036Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0036 := ReverseTree.node node02_0072Reverse node02_0073Reverse
theorem node03_0036Scan : node03_0036.scanTree (State.two 10000429173133443200 10000429175214688324)=some (State.two 10000441109910234025 10000441110776508504) := scan_node node02_0072Scan node02_0073Scan
theorem node03_0036Size : node03_0036.size=4096 := by
  change node02_0072.size+node02_0073.size=4096
  rw [node02_0072Size,node02_0073Size]

def node03_0037 : RankTree := .node 2048 node02_0074 node02_0075
theorem node03_0037Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0037 := ReverseTree.node node02_0074Reverse node02_0075Reverse
theorem node03_0037Scan : node03_0037.scanTree (State.two 10000441109910234025 10000441110776508504)=some (State.two 10000453011663110832 10000453012633649124) := scan_node node02_0074Scan node02_0075Scan
theorem node03_0037Size : node03_0037.size=4096 := by
  change node02_0074.size+node02_0075.size=4096
  rw [node02_0074Size,node02_0075Size]

def node03_0038 : RankTree := .node 2048 node02_0076 node02_0077
theorem node03_0038Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0038 := ReverseTree.node node02_0076Reverse node02_0077Reverse
theorem node03_0038Scan : node03_0038.scanTree (State.two 10000453011663110832 10000453012633649124)=some (State.two 10000464926853103425 10000464928725071241) := scan_node node02_0076Scan node02_0077Scan
theorem node03_0038Size : node03_0038.size=4096 := by
  change node02_0076.size+node02_0077.size=4096
  rw [node02_0076Size,node02_0077Size]

def node03_0039 : RankTree := .node 2048 node02_0078 node02_0079
theorem node03_0039Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0039 := ReverseTree.node node02_0078Reverse node02_0079Reverse
theorem node03_0039Scan : node03_0039.scanTree (State.two 10000464926853103425 10000464928725071241)=some (State.two 10000476817203119768 10000476819169008601) := scan_node node02_0078Scan node02_0079Scan
theorem node03_0039Size : node03_0039.size=4096 := by
  change node02_0078.size+node02_0079.size=4096
  rw [node02_0078Size,node02_0079Size]

def node03_0040 : RankTree := .node 2048 node02_0080 node02_0081
theorem node03_0040Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0040 := ReverseTree.node node02_0080Reverse node02_0081Reverse
theorem node03_0040Scan : node03_0040.scanTree (State.two 10000476817203119768 10000476819169008601)=some (State.two 10000488825794147373 10000488829789502500) := scan_node node02_0080Scan node02_0081Scan
theorem node03_0040Size : node03_0040.size=4096 := by
  change node02_0080.size+node02_0081.size=4096
  rw [node02_0080Size,node02_0081Size]

def node03_0041 : RankTree := .node 2048 node02_0082 node02_0083
theorem node03_0041Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0041 := ReverseTree.node node02_0082Reverse node02_0083Reverse
theorem node03_0041Scan : node03_0041.scanTree (State.two 10000488825794147373 10000488829789502500)=some (State.two 10000500714216615328 10000500720247648900) := scan_node node02_0082Scan node02_0083Scan
theorem node03_0041Size : node03_0041.size=4096 := by
  change node02_0082.size+node02_0083.size=4096
  rw [node02_0082Size,node02_0083Size]

def node03_0042 : RankTree := .node 2048 node02_0084 node02_0085
theorem node03_0042Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0042 := ReverseTree.node node02_0084Reverse node02_0085Reverse
theorem node03_0042Scan : node03_0042.scanTree (State.two 10000500714216615328 10000500720247648900)=some (State.two 10000512680284755841 10000512685215370584) := scan_node node02_0084Scan node02_0085Scan
theorem node03_0042Size : node03_0042.size=4096 := by
  change node02_0084.size+node02_0085.size=4096
  rw [node02_0084Size,node02_0085Size]

def node03_0043 : RankTree := .node 2048 node02_0086 node02_0087
theorem node03_0043Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0043 := ReverseTree.node node02_0086Reverse node02_0087Reverse
theorem node03_0043Scan : node03_0043.scanTree (State.two 10000512680284755841 10000512685215370584)=some (State.two 10000524570757081201 10000524571784975125) := scan_node node02_0086Scan node02_0087Scan
theorem node03_0043Size : node03_0043.size=4096 := by
  change node02_0086.size+node02_0087.size=4096
  rw [node02_0086Size,node02_0087Size]

def node03_0044 : RankTree := .node 2048 node02_0088 node02_0089
theorem node03_0044Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0044 := ReverseTree.node node02_0088Reverse node02_0089Reverse
theorem node03_0044Scan : node03_0044.scanTree (State.two 10000524570757081201 10000524571784975125)=some (State.two 10000536537133175049 10000536542765570592) := scan_node node02_0088Scan node02_0089Scan
theorem node03_0044Size : node03_0044.size=4096 := by
  change node02_0088.size+node02_0089.size=4096
  rw [node02_0088Size,node02_0089Size]

def node03_0045 : RankTree := .node 2048 node02_0090 node02_0091
theorem node03_0045Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0045 := ReverseTree.node node02_0090Reverse node02_0091Reverse
theorem node03_0045Scan : node03_0045.scanTree (State.two 10000536537133175049 10000536542765570592)=some (State.two 10000548459243326884 10000548465568055641) := scan_node node02_0090Scan node02_0091Scan
theorem node03_0045Size : node03_0045.size=4096 := by
  change node02_0090.size+node02_0091.size=4096
  rw [node02_0090Size,node02_0091Size]

def node03_0046 : RankTree := .node 2048 node02_0092 node02_0093
theorem node03_0046Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0046 := ReverseTree.node node02_0092Reverse node02_0093Reverse
theorem node03_0046Scan : node03_0046.scanTree (State.two 10000548459243326884 10000548465568055641)=some (State.two 10000560394010050225 10000560400334782756) := scan_node node02_0092Scan node02_0093Scan
theorem node03_0046Size : node03_0046.size=4096 := by
  change node02_0092.size+node02_0093.size=4096
  rw [node02_0092Size,node02_0093Size]

def node03_0047 : RankTree := .node 2048 node02_0094 node02_0095
theorem node03_0047Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0047 := ReverseTree.node node02_0094Reverse node02_0095Reverse
theorem node03_0047Scan : node03_0047.scanTree (State.two 10000560394010050225 10000560400334782756)=some (State.two 10000572306856204500 10000572308693959212) := scan_node node02_0094Scan node02_0095Scan
theorem node03_0047Size : node03_0047.size=4096 := by
  change node02_0094.size+node02_0095.size=4096
  rw [node02_0094Size,node02_0095Size]

def node03_0048 : RankTree := .node 2048 node02_0096 node02_0097
theorem node03_0048Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0048 := ReverseTree.node node02_0096Reverse node02_0097Reverse
theorem node03_0048Scan : node03_0048.scanTree (State.two 10000572306856204500 10000572308693959212)=some (State.two 10000584257306328125 10000584259910365464) := scan_node node02_0096Scan node02_0097Scan
theorem node03_0048Size : node03_0048.size=4096 := by
  change node02_0096.size+node02_0097.size=4096
  rw [node02_0096Size,node02_0097Size]

def node03_0049 : RankTree := .node 2048 node02_0098 node02_0099
theorem node03_0049Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0049 := ReverseTree.node node02_0098Reverse node02_0099Reverse
theorem node03_0049Scan : node03_0049.scanTree (State.two 10000584257306328125 10000584259910365464)=some (State.two 10000596208085693056 10000596208886361000) := scan_node node02_0098Scan node02_0099Scan
theorem node03_0049Size : node03_0049.size=4096 := by
  change node02_0098.size+node02_0099.size=4096
  rw [node02_0098Size,node02_0099Size]

def node03_0050 : RankTree := .node 2048 node02_0100 node02_0101
theorem node03_0050Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0050 := ReverseTree.node node02_0100Reverse node02_0101Reverse
theorem node03_0050Scan : node03_0050.scanTree (State.two 10000596208085693056 10000596208886361000)=some (State.two 10000608088874925636 10000608095199673249) := scan_node node02_0100Scan node02_0101Scan
theorem node03_0050Size : node03_0050.size=4096 := by
  change node02_0100.size+node02_0101.size=4096
  rw [node02_0100Size,node02_0101Size]

def node03_0051 : RankTree := .node 2048 node02_0102 node02_0103
theorem node03_0051Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0051 := ReverseTree.node node02_0102Reverse node02_0103Reverse
theorem node03_0051Scan : node03_0051.scanTree (State.two 10000608088874925636 10000608095199673249)=some (State.two 10000619947780213761 10000619954104965124) := scan_node node02_0102Scan node02_0103Scan
theorem node03_0051Size : node03_0051.size=4096 := by
  change node02_0102.size+node02_0103.size=4096
  rw [node02_0102Size,node02_0103Size]

def node03_0052 : RankTree := .node 2048 node02_0104 node02_0105
theorem node03_0052Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0052 := ReverseTree.node node02_0104Reverse node02_0105Reverse
theorem node03_0052Scan : node03_0052.scanTree (State.two 10000619947780213761 10000619954104965124)=some (State.two 10000631988465312500 10000631990110432225) := scan_node node02_0104Scan node02_0105Scan
theorem node03_0052Size : node03_0052.size=4096 := by
  change node02_0104.size+node02_0105.size=4096
  rw [node02_0104Size,node02_0105Size]

def node03_0053 : RankTree := .node 2048 node02_0106 node02_0107
theorem node03_0053Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0053 := ReverseTree.node node02_0106Reverse node02_0107Reverse
theorem node03_0053Scan : node03_0053.scanTree (State.two 10000631988465312500 10000631990110432225)=some (State.two 10000643880653686225 10000643886978445156) := scan_node node02_0106Scan node02_0107Scan
theorem node03_0053Size : node03_0053.size=4096 := by
  change node02_0106.size+node02_0107.size=4096
  rw [node02_0106Size,node02_0107Size]

def node03_0054 : RankTree := .node 2048 node02_0108 node02_0109
theorem node03_0054Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0054 := ReverseTree.node node02_0108Reverse node02_0109Reverse
theorem node03_0054Scan : node03_0054.scanTree (State.two 10000643880653686225 10000643886978445156)=some (State.two 10000655821802110609 10000655827131380000) := scan_node node02_0108Scan node02_0109Scan
theorem node03_0054Size : node03_0054.size=4096 := by
  change node02_0108.size+node02_0109.size=4096
  rw [node02_0108Size,node02_0109Size]

def node03_0055 : RankTree := .node 2048 node02_0110 node02_0111
theorem node03_0055Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0055 := ReverseTree.node node02_0110Reverse node02_0111Reverse
theorem node03_0055Scan : node03_0055.scanTree (State.two 10000655821802110609 10000655827131380000)=some (State.two 10000667718684298756 10000667719659377651) := scan_node node02_0110Scan node02_0111Scan
theorem node03_0055Size : node03_0055.size=4096 := by
  change node02_0110.size+node02_0111.size=4096
  rw [node02_0110Size,node02_0111Size]

def node03_0056 : RankTree := .node 2048 node02_0112 node02_0113
theorem node03_0056Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0056 := ReverseTree.node node02_0112Reverse node02_0113Reverse
theorem node03_0056Scan : node03_0056.scanTree (State.two 10000667718684298756 10000667719659377651)=some (State.two 10000679643765630000 10000679647197414400) := scan_node node02_0112Scan node02_0113Scan
theorem node03_0056Size : node03_0056.size=4096 := by
  change node02_0112.size+node02_0113.size=4096
  rw [node02_0112Size,node02_0113Size]

def node03_0057 : RankTree := .node 2048 node02_0114 node02_0115
theorem node03_0057Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0057 := ReverseTree.node node02_0114Reverse node02_0115Reverse
theorem node03_0057Scan : node03_0057.scanTree (State.two 10000679643765630000 10000679647197414400)=some (State.two 10000691531444226001 10000691533867530528) := scan_node node02_0114Scan node02_0115Scan
theorem node03_0057Size : node03_0057.size=4096 := by
  change node02_0114.size+node02_0115.size=4096
  rw [node02_0114Size,node02_0115Size]

def node03_0058 : RankTree := .node 2048 node02_0116 node02_0117
theorem node03_0058Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0058 := ReverseTree.node node02_0116Reverse node02_0117Reverse
theorem node03_0058Scan : node03_0058.scanTree (State.two 10000691531444226001 10000691533867530528)=some (State.two 10000703483831540768 10000703485267086636) := scan_node node02_0116Scan node02_0117Scan
theorem node03_0058Size : node03_0058.size=4096 := by
  change node02_0116.size+node02_0117.size=4096
  rw [node02_0116Size,node02_0117Size]

def node03_0059 : RankTree := .node 2048 node02_0118 node02_0119
theorem node03_0059Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0059 := ReverseTree.node node02_0118Reverse node02_0119Reverse
theorem node03_0059Scan : node03_0059.scanTree (State.two 10000703483831540768 10000703485267086636)=some (State.two 10000715375856411361 10000715380135139528) := scan_node node02_0118Scan node02_0119Scan
theorem node03_0059Size : node03_0059.size=4096 := by
  change node02_0118.size+node02_0119.size=4096
  rw [node02_0118Size,node02_0119Size]

def node03_0060 : RankTree := .node 2048 node02_0120 node02_0121
theorem node03_0060Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0060 := ReverseTree.node node02_0120Reverse node02_0121Reverse
theorem node03_0060Scan : node03_0060.scanTree (State.two 10000715375856411361 10000715380135139528)=some (State.two 10000727301483568800 10000727304397949025) := scan_node node02_0120Scan node02_0121Scan
theorem node03_0060Size : node03_0060.size=4096 := by
  change node02_0120.size+node02_0121.size=4096
  rw [node02_0120Size,node02_0121Size]

def node03_0061 : RankTree := .node 2048 node02_0122 node02_0123
theorem node03_0061Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0061 := ReverseTree.node node02_0122Reverse node02_0123Reverse
theorem node03_0061Scan : node03_0061.scanTree (State.two 10000727301483568800 10000727304397949025)=some (State.two 10000739283544913401 10000739289869702500) := scan_node node02_0122Scan node02_0123Scan
theorem node03_0061Size : node03_0061.size=4096 := by
  change node02_0122.size+node02_0123.size=4096
  rw [node02_0122Size,node02_0123Size]

def node03_0062 : RankTree := .node 2048 node02_0124 node02_0125
theorem node03_0062Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0062 := ReverseTree.node node02_0124Reverse node02_0125Reverse
theorem node03_0062Scan : node03_0062.scanTree (State.two 10000739283544913401 10000739289869702500)=some (State.two 10000751189845217283 10000751192074883783) := scan_node node02_0124Scan node02_0125Scan
theorem node03_0062Size : node03_0062.size=4096 := by
  change node02_0124.size+node02_0125.size=4096
  rw [node02_0124Size,node02_0125Size]

def node03_0063 : RankTree := .node 2048 node02_0126 node02_0127
theorem node03_0063Reverse : ReverseTree 10000000000000000001 10001000000000000000 node03_0063 := ReverseTree.node node02_0126Reverse node02_0127Reverse
theorem node03_0063Scan : node03_0063.scanTree (State.two 10000751189845217283 10000751192074883783)=some (State.two 10000763108534100872 10000763108843203125) := scan_node node02_0126Scan node02_0127Scan
theorem node03_0063Size : node03_0063.size=4096 := by
  change node02_0126.size+node02_0127.size=4096
  rw [node02_0126Size,node02_0127Size]

end Erdos938Finite.Data
