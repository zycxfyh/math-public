import Lean938Data.TreeL01G000
import Lean938Data.TreeL01G001

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node02_0000 : RankTree := .node 1024 node01_0000 node01_0001
theorem node02_0000Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0000 := ReverseTree.node node01_0000Reverse node01_0001Reverse
theorem node02_0000Scan : node02_0000.scanTree State.empty=some (State.two 10000005933918651728 10000005937693402801) := scan_node node01_0000Scan node01_0001Scan
theorem node02_0000Size : node02_0000.size=2048 := by
  change node01_0000.size+node01_0001.size=2048
  rw [node01_0000Size,node01_0001Size]

def node02_0001 : RankTree := .node 1024 node01_0002 node01_0003
theorem node02_0001Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0001 := ReverseTree.node node01_0002Reverse node01_0003Reverse
theorem node02_0001Scan : node02_0001.scanTree (State.two 10000005933918651728 10000005937693402801)=some (State.two 10000011900359197728 10000011901751729764) := scan_node node01_0002Scan node01_0003Scan
theorem node02_0001Size : node02_0001.size=2048 := by
  change node01_0002.size+node01_0003.size=2048
  rw [node01_0002Size,node01_0003Size]

def node02_0002 : RankTree := .node 1024 node01_0004 node01_0005
theorem node02_0002Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0002 := ReverseTree.node node01_0004Reverse node01_0005Reverse
theorem node02_0002Scan : node02_0002.scanTree (State.two 10000011900359197728 10000011901751729764)=some (State.two 10000017856248903125 10000017857248721352) := scan_node node01_0004Scan node01_0005Scan
theorem node02_0002Size : node02_0002.size=2048 := by
  change node01_0004.size+node01_0005.size=2048
  rw [node01_0004Size,node01_0005Size]

def node02_0003 : RankTree := .node 1024 node01_0006 node01_0007
theorem node02_0003Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0003 := ReverseTree.node node01_0006Reverse node01_0007Reverse
theorem node02_0003Scan : node02_0003.scanTree (State.two 10000017856248903125 10000017857248721352)=some (State.two 10000023815817610924 10000023817224593476) := scan_node node01_0006Scan node01_0007Scan
theorem node02_0003Size : node02_0003.size=2048 := by
  change node01_0006.size+node01_0007.size=2048
  rw [node01_0006Size,node01_0007Size]

def node02_0004 : RankTree := .node 1024 node01_0008 node01_0009
theorem node02_0004Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0004 := ReverseTree.node node01_0008Reverse node01_0009Reverse
theorem node02_0004Scan : node02_0004.scanTree (State.two 10000023815817610924 10000023817224593476)=some (State.two 10000029800022201000 10000029800261946384) := scan_node node01_0008Scan node01_0009Scan
theorem node02_0004Size : node02_0004.size=2048 := by
  change node01_0008.size+node01_0009.size=2048
  rw [node01_0008Size,node01_0009Size]

def node02_0005 : RankTree := .node 1024 node01_0010 node01_0011
theorem node02_0005Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0005 := ReverseTree.node node01_0010Reverse node01_0011Reverse
theorem node02_0005Scan : node02_0005.scanTree (State.two 10000029800022201000 10000029800261946384)=some (State.two 10000035776976522489 10000035781593664968) := scan_node node01_0010Scan node01_0011Scan
theorem node02_0005Size : node02_0005.size=2048 := by
  change node01_0010.size+node01_0011.size=2048
  rw [node01_0010Size,node01_0011Size]

def node02_0006 : RankTree := .node 1024 node01_0012 node01_0013
theorem node02_0006Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0006 := ReverseTree.node node01_0012Reverse node01_0013Reverse
theorem node02_0006Scan : node02_0006.scanTree (State.two 10000035776976522489 10000035781593664968)=some (State.two 10000041760017453169 10000041761157129792) := scan_node node01_0012Scan node01_0013Scan
theorem node02_0006Size : node02_0006.size=2048 := by
  change node01_0012.size+node01_0013.size=2048
  rw [node01_0012Size,node01_0013Size]

def node02_0007 : RankTree := .node 1024 node01_0014 node01_0015
theorem node02_0007Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0007 := ReverseTree.node node01_0014Reverse node01_0015Reverse
theorem node02_0007Scan : node02_0007.scanTree (State.two 10000041760017453169 10000041761157129792)=some (State.two 10000047755918246697 10000047762033884944) := scan_node node01_0014Scan node01_0015Scan
theorem node02_0007Size : node02_0007.size=2048 := by
  change node01_0014.size+node01_0015.size=2048
  rw [node01_0014Size,node01_0015Size]

def node02_0008 : RankTree := .node 1024 node01_0016 node01_0017
theorem node02_0008Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0008 := ReverseTree.node node01_0016Reverse node01_0017Reverse
theorem node02_0008Scan : node02_0008.scanTree (State.two 10000047755918246697 10000047762033884944)=some (State.two 10000053741731856392 10000053744588000000) := scan_node node01_0016Scan node01_0017Scan
theorem node02_0008Size : node02_0008.size=2048 := by
  change node01_0016.size+node01_0017.size=2048
  rw [node01_0016Size,node01_0017Size]

def node02_0009 : RankTree := .node 1024 node01_0018 node01_0019
theorem node02_0009Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0009 := ReverseTree.node node01_0018Reverse node01_0019Reverse
theorem node02_0009Scan : node02_0009.scanTree (State.two 10000053741731856392 10000053744588000000)=some (State.two 10000059709150984201 10000059714113371056) := scan_node node01_0018Scan node01_0019Scan
theorem node02_0009Size : node02_0009.size=2048 := by
  change node01_0018.size+node01_0019.size=2048
  rw [node01_0018Size,node01_0019Size]

def node02_0010 : RankTree := .node 1024 node01_0020 node01_0021
theorem node02_0010Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0010 := ReverseTree.node node01_0020Reverse node01_0021Reverse
theorem node02_0010Scan : node02_0010.scanTree (State.two 10000059709150984201 10000059714113371056)=some (State.two 10000065581554422744 10000065583983192200) := scan_node node01_0020Scan node01_0021Scan
theorem node02_0010Size : node02_0010.size=2048 := by
  change node01_0020.size+node01_0021.size=2048
  rw [node01_0020Size,node01_0021Size]

def node02_0011 : RankTree := .node 1024 node01_0022 node01_0023
theorem node02_0011Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0011 := ReverseTree.node node01_0022Reverse node01_0023Reverse
theorem node02_0011Scan : node02_0011.scanTree (State.two 10000065581554422744 10000065583983192200)=some (State.two 10000071540888705152 10000071542432816784) := scan_node node01_0022Scan node01_0023Scan
theorem node02_0011Size : node02_0011.size=2048 := by
  change node01_0022.size+node01_0023.size=2048
  rw [node01_0022Size,node01_0023Size]

def node02_0012 : RankTree := .node 1024 node01_0024 node01_0025
theorem node02_0012Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0012 := ReverseTree.node node01_0024Reverse node01_0025Reverse
theorem node02_0012Scan : node02_0012.scanTree (State.two 10000071540888705152 10000071542432816784)=some (State.two 10000077519472813948 10000077525077816293) := scan_node node01_0024Scan node01_0025Scan
theorem node02_0012Size : node02_0012.size=2048 := by
  change node01_0024.size+node01_0025.size=2048
  rw [node01_0024Size,node01_0025Size]

def node02_0013 : RankTree := .node 1024 node01_0026 node01_0027
theorem node02_0013Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0013 := ReverseTree.node node01_0026Reverse node01_0027Reverse
theorem node02_0013Scan : node02_0013.scanTree (State.two 10000077519472813948 10000077525077816293)=some (State.two 10000083458297320587 10000083464265794449) := scan_node node01_0026Scan node01_0027Scan
theorem node02_0013Size : node02_0013.size=2048 := by
  change node01_0026.size+node01_0027.size=2048
  rw [node01_0026Size,node01_0027Size]

def node02_0014 : RankTree := .node 1024 node01_0028 node01_0029
theorem node02_0014Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0014 := ReverseTree.node node01_0028Reverse node01_0029Reverse
theorem node02_0014Scan : node02_0014.scanTree (State.two 10000083458297320587 10000083464265794449)=some (State.two 10000089434671823601 10000089439453501587) := scan_node node01_0028Scan node01_0029Scan
theorem node02_0014Size : node02_0014.size=2048 := by
  change node01_0028.size+node01_0029.size=2048
  rw [node01_0028Size,node01_0029Size]

def node02_0015 : RankTree := .node 1024 node01_0030 node01_0031
theorem node02_0015Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0015 := ReverseTree.node node01_0030Reverse node01_0031Reverse
theorem node02_0015Scan : node02_0015.scanTree (State.two 10000089434671823601 10000089439453501587)=some (State.two 10000095392430464049 10000095397522409144) := scan_node node01_0030Scan node01_0031Scan
theorem node02_0015Size : node02_0015.size=2048 := by
  change node01_0030.size+node01_0031.size=2048
  rw [node01_0030Size,node01_0031Size]

def node02_0016 : RankTree := .node 1024 node01_0032 node01_0033
theorem node02_0016Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0016 := ReverseTree.node node01_0032Reverse node01_0033Reverse
theorem node02_0016Scan : node02_0016.scanTree (State.two 10000095392430464049 10000095397522409144)=some (State.two 10000101350190879225 10000101356515466596) := scan_node node01_0032Scan node01_0033Scan
theorem node02_0016Size : node02_0016.size=2048 := by
  change node01_0032.size+node01_0033.size=2048
  rw [node01_0032Size,node01_0033Size]

def node02_0017 : RankTree := .node 1024 node01_0034 node01_0035
theorem node02_0017Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0017 := ReverseTree.node node01_0034Reverse node01_0035Reverse
theorem node02_0017Scan : node02_0017.scanTree (State.two 10000101350190879225 10000101356515466596)=some (State.two 10000107317003360256 10000107317205717075) := scan_node node01_0034Scan node01_0035Scan
theorem node02_0017Size : node02_0017.size=2048 := by
  change node01_0034.size+node01_0035.size=2048
  rw [node01_0034Size,node01_0035Size]

def node02_0018 : RankTree := .node 1024 node01_0036 node01_0037
theorem node02_0018Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0018 := ReverseTree.node node01_0036Reverse node01_0037Reverse
theorem node02_0018Scan : node02_0018.scanTree (State.two 10000107317003360256 10000107317205717075)=some (State.two 10000113284690807184 10000113287841008696) := scan_node node01_0036Scan node01_0037Scan
theorem node02_0018Size : node02_0018.size=2048 := by
  change node01_0036.size+node01_0037.size=2048
  rw [node01_0036Size,node01_0037Size]

def node02_0019 : RankTree := .node 1024 node01_0038 node01_0039
theorem node02_0019Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0019 := ReverseTree.node node01_0038Reverse node01_0039Reverse
theorem node02_0019Scan : node02_0019.scanTree (State.two 10000113284690807184 10000113287841008696)=some (State.two 10000119217158180100 10000119218813631292) := scan_node node01_0038Scan node01_0039Scan
theorem node02_0019Size : node02_0019.size=2048 := by
  change node01_0038.size+node01_0039.size=2048
  rw [node01_0038Size,node01_0039Size]

def node02_0020 : RankTree := .node 1024 node01_0040 node01_0041
theorem node02_0020Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0020 := ReverseTree.node node01_0040Reverse node01_0041Reverse
theorem node02_0020Scan : node02_0020.scanTree (State.two 10000119217158180100 10000119218813631292)=some (State.two 10000125188895473352 10000125192602721967) := scan_node node01_0040Scan node01_0041Scan
theorem node02_0020Size : node02_0020.size=2048 := by
  change node01_0040.size+node01_0041.size=2048
  rw [node01_0040Size,node01_0041Size]

def node02_0021 : RankTree := .node 1024 node01_0042 node01_0043
theorem node02_0021Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0021 := ReverseTree.node node01_0042Reverse node01_0043Reverse
theorem node02_0021Scan : node02_0021.scanTree (State.two 10000125188895473352 10000125192602721967)=some (State.two 10000131132694979236 10000131135177186125) := scan_node node01_0042Scan node01_0043Scan
theorem node02_0021Size : node02_0021.size=2048 := by
  change node01_0042.size+node01_0043.size=2048
  rw [node01_0042Size,node01_0043Size]

def node02_0022 : RankTree := .node 1024 node01_0044 node01_0045
theorem node02_0022Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0022 := ReverseTree.node node01_0044Reverse node01_0045Reverse
theorem node02_0022Scan : node02_0022.scanTree (State.two 10000131132694979236 10000131135177186125)=some (State.two 10000137065167646224 10000137066966446408) := scan_node node01_0044Scan node01_0045Scan
theorem node02_0022Size : node02_0022.size=2048 := by
  change node01_0044.size+node01_0045.size=2048
  rw [node01_0044Size,node01_0045Size]

def node02_0023 : RankTree := .node 1024 node01_0046 node01_0047
theorem node02_0023Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0023 := ReverseTree.node node01_0046Reverse node01_0047Reverse
theorem node02_0023Scan : node02_0023.scanTree (State.two 10000137065167646224 10000137066966446408)=some (State.two 10000143048238877284 10000143048359874375) := scan_node node01_0046Scan node01_0047Scan
theorem node02_0023Size : node02_0023.size=2048 := by
  change node01_0046.size+node01_0047.size=2048
  rw [node01_0046Size,node01_0047Size]

def node02_0024 : RankTree := .node 1024 node01_0048 node01_0049
theorem node02_0024Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0024 := ReverseTree.node node01_0048Reverse node01_0049Reverse
theorem node02_0024Scan : node02_0024.scanTree (State.two 10000143048238877284 10000143048359874375)=some (State.two 10000149015953007036 10000149016599182088) := scan_node node01_0048Scan node01_0049Scan
theorem node02_0024Size : node02_0024.size=2048 := by
  change node01_0048.size+node01_0049.size=2048
  rw [node01_0048Size,node01_0049Size]

def node02_0025 : RankTree := .node 1024 node01_0050 node01_0051
theorem node02_0025Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0025 := ReverseTree.node node01_0050Reverse node01_0051Reverse
theorem node02_0025Scan : node02_0025.scanTree (State.two 10000149015953007036 10000149016599182088)=some (State.two 10000154936517072012 10000154937752180000) := scan_node node01_0050Scan node01_0051Scan
theorem node02_0025Size : node02_0025.size=2048 := by
  change node01_0050.size+node01_0051.size=2048
  rw [node01_0050Size,node01_0051Size]

def node02_0026 : RankTree := .node 1024 node01_0052 node01_0053
theorem node02_0026Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0026 := ReverseTree.node node01_0052Reverse node01_0053Reverse
theorem node02_0026Scan : node02_0026.scanTree (State.two 10000154936517072012 10000154937752180000)=some (State.two 10000160959515672100 10000160965840278321) := scan_node node01_0052Scan node01_0053Scan
theorem node02_0026Size : node02_0026.size=2048 := by
  change node01_0052.size+node01_0053.size=2048
  rw [node01_0052Size,node01_0053Size]

def node02_0027 : RankTree := .node 1024 node01_0054 node01_0055
theorem node02_0027Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0027 := ReverseTree.node node01_0054Reverse node01_0055Reverse
theorem node02_0027Scan : node02_0027.scanTree (State.two 10000160959515672100 10000160965840278321)=some (State.two 10000166941061672328 10000166942594051136) := scan_node node01_0054Scan node01_0055Scan
theorem node02_0027Size : node02_0027.size=2048 := by
  change node01_0054.size+node01_0055.size=2048
  rw [node01_0054Size,node01_0055Size]

def node02_0028 : RankTree := .node 1024 node01_0056 node01_0057
theorem node02_0028Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0028 := ReverseTree.node node01_0056Reverse node01_0057Reverse
theorem node02_0028Scan : node02_0028.scanTree (State.two 10000166941061672328 10000166942594051136)=some (State.two 10000172933774770688 10000172938323440016) := scan_node node01_0056Scan node01_0057Scan
theorem node02_0028Size : node02_0028.size=2048 := by
  change node01_0056.size+node01_0057.size=2048
  rw [node01_0056Size,node01_0057Size]

def node02_0029 : RankTree := .node 1024 node01_0058 node01_0059
theorem node02_0029Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0029 := ReverseTree.node node01_0058Reverse node01_0059Reverse
theorem node02_0029Scan : node02_0029.scanTree (State.two 10000172933774770688 10000172938323440016)=some (State.two 10000178890712256968 10000178894101679163) := scan_node node01_0058Scan node01_0059Scan
theorem node02_0029Size : node02_0029.size=2048 := by
  change node01_0058.size+node01_0059.size=2048
  rw [node01_0058Size,node01_0059Size]

def node02_0030 : RankTree := .node 1024 node01_0060 node01_0061
theorem node02_0030Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0030 := ReverseTree.node node01_0060Reverse node01_0061Reverse
theorem node02_0030Scan : node02_0030.scanTree (State.two 10000178890712256968 10000178894101679163)=some (State.two 10000184813458278012 10000184815944561924) := scan_node node01_0060Scan node01_0061Scan
theorem node02_0030Size : node02_0030.size=2048 := by
  change node01_0060.size+node01_0061.size=2048
  rw [node01_0060Size,node01_0061Size]

def node02_0031 : RankTree := .node 1024 node01_0062 node01_0063
theorem node02_0031Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0031 := ReverseTree.node node01_0062Reverse node01_0063Reverse
theorem node02_0031Scan : node02_0031.scanTree (State.two 10000184813458278012 10000184815944561924)=some (State.two 10000190748433152400 10000190750926408832) := scan_node node01_0062Scan node01_0063Scan
theorem node02_0031Size : node02_0031.size=2048 := by
  change node01_0062.size+node01_0063.size=2048
  rw [node01_0062Size,node01_0063Size]

def node02_0032 : RankTree := .node 1024 node01_0064 node01_0065
theorem node02_0032Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0032 := ReverseTree.node node01_0064Reverse node01_0065Reverse
theorem node02_0032Scan : node02_0032.scanTree (State.two 10000190748433152400 10000190750926408832)=some (State.two 10000196654203042592 10000196655625032516) := scan_node node01_0064Scan node01_0065Scan
theorem node02_0032Size : node02_0032.size=2048 := by
  change node01_0064.size+node01_0065.size=2048
  rw [node01_0064Size,node01_0065Size]

def node02_0033 : RankTree := .node 1024 node01_0066 node01_0067
theorem node02_0033Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0033 := ReverseTree.node node01_0066Reverse node01_0067Reverse
theorem node02_0033Scan : node02_0033.scanTree (State.two 10000196654203042592 10000196655625032516)=some (State.two 10000202671937193283 10000202673578565375) := scan_node node01_0066Scan node01_0067Scan
theorem node02_0033Size : node02_0033.size=2048 := by
  change node01_0066.size+node01_0067.size=2048
  rw [node01_0066Size,node01_0067Size]

def node02_0034 : RankTree := .node 1024 node01_0068 node01_0069
theorem node02_0034Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0034 := ReverseTree.node node01_0068Reverse node01_0069Reverse
theorem node02_0034Scan : node02_0034.scanTree (State.two 10000202671937193283 10000202673578565375)=some (State.two 10000208635047978336 10000208635724691648) := scan_node node01_0068Scan node01_0069Scan
theorem node02_0034Size : node02_0034.size=2048 := by
  change node01_0068.size+node01_0069.size=2048
  rw [node01_0068Size,node01_0069Size]

def node02_0035 : RankTree := .node 1024 node01_0070 node01_0071
theorem node02_0035Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0035 := ReverseTree.node node01_0070Reverse node01_0071Reverse
theorem node02_0035Scan : node02_0035.scanTree (State.two 10000208635047978336 10000208635724691648)=some (State.two 10000214623871444025 10000214630196067216) := scan_node node01_0070Scan node01_0071Scan
theorem node02_0035Size : node02_0035.size=2048 := by
  change node01_0070.size+node01_0071.size=2048
  rw [node01_0070Size,node01_0071Size]

def node02_0036 : RankTree := .node 1024 node01_0072 node01_0073
theorem node02_0036Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0036 := ReverseTree.node node01_0072Reverse node01_0073Reverse
theorem node02_0036Scan : node02_0036.scanTree (State.two 10000214623871444025 10000214630196067216)=some (State.two 10000220642990562632 10000220643195271875) := scan_node node01_0072Scan node01_0073Scan
theorem node02_0036Size : node02_0036.size=2048 := by
  change node01_0072.size+node01_0073.size=2048
  rw [node01_0072Size,node01_0073Size]

def node02_0037 : RankTree := .node 1024 node01_0074 node01_0075
theorem node02_0037Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0037 := ReverseTree.node node01_0074Reverse node01_0075Reverse
theorem node02_0037Scan : node02_0037.scanTree (State.two 10000220642990562632 10000220643195271875)=some (State.two 10000226578527866709 10000226579310905292) := scan_node node01_0074Scan node01_0075Scan
theorem node02_0037Size : node02_0037.size=2048 := by
  change node01_0074.size+node01_0075.size=2048
  rw [node01_0074Size,node01_0075Size]

def node02_0038 : RankTree := .node 1024 node01_0076 node01_0077
theorem node02_0038Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0038 := ReverseTree.node node01_0076Reverse node01_0077Reverse
theorem node02_0038Scan : node02_0038.scanTree (State.two 10000226578527866709 10000226579310905292)=some (State.two 10000232535211500125 10000232535212338329) := scan_node node01_0076Scan node01_0077Scan
theorem node02_0038Size : node02_0038.size=2048 := by
  change node01_0076.size+node01_0077.size=2048
  rw [node01_0076Size,node01_0077Size]

def node02_0039 : RankTree := .node 1024 node01_0078 node01_0079
theorem node02_0039Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0039 := ReverseTree.node node01_0078Reverse node01_0079Reverse
theorem node02_0039Scan : node02_0039.scanTree (State.two 10000232535211500125 10000232535212338329)=some (State.two 10000238478073459200 10000238480364344689) := scan_node node01_0078Scan node01_0079Scan
theorem node02_0039Size : node02_0039.size=2048 := by
  change node01_0078.size+node01_0079.size=2048
  rw [node01_0078Size,node01_0079Size]

def node02_0040 : RankTree := .node 1024 node01_0080 node01_0081
theorem node02_0040Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0040 := ReverseTree.node node01_0080Reverse node01_0081Reverse
theorem node02_0040Scan : node02_0040.scanTree (State.two 10000238478073459200 10000238480364344689)=some (State.two 10000244419193485636 10000244421819426456) := scan_node node01_0080Scan node01_0081Scan
theorem node02_0040Size : node02_0040.size=2048 := by
  change node01_0080.size+node01_0081.size=2048
  rw [node01_0080Size,node01_0081Size]

def node02_0041 : RankTree := .node 1024 node01_0082 node01_0083
theorem node02_0041Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0041 := ReverseTree.node node01_0082Reverse node01_0083Reverse
theorem node02_0041Scan : node02_0041.scanTree (State.two 10000244419193485636 10000244421819426456)=some (State.two 10000250383322928001 10000250387277704116) := scan_node node01_0082Scan node01_0083Scan
theorem node02_0041Size : node02_0041.size=2048 := by
  change node01_0082.size+node01_0083.size=2048
  rw [node01_0082Size,node01_0083Size]

def node02_0042 : RankTree := .node 1024 node01_0084 node01_0085
theorem node02_0042Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0042 := ReverseTree.node node01_0084Reverse node01_0085Reverse
theorem node02_0042Scan : node02_0042.scanTree (State.two 10000250383322928001 10000250387277704116)=some (State.two 10000256374724408793 10000256379077330809) := scan_node node01_0084Scan node01_0085Scan
theorem node02_0042Size : node02_0042.size=2048 := by
  change node01_0084.size+node01_0085.size=2048
  rw [node01_0084Size,node01_0085Size]

def node02_0043 : RankTree := .node 1024 node01_0086 node01_0087
theorem node02_0043Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0043 := ReverseTree.node node01_0086Reverse node01_0087Reverse
theorem node02_0043Scan : node02_0043.scanTree (State.two 10000256374724408793 10000256379077330809)=some (State.two 10000262381158169316 10000262387482807609) := scan_node node01_0086Scan node01_0087Scan
theorem node02_0043Size : node02_0043.size=2048 := by
  change node01_0086.size+node01_0087.size=2048
  rw [node01_0086Size,node01_0087Size]

def node02_0044 : RankTree := .node 1024 node01_0088 node01_0089
theorem node02_0044Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0044 := ReverseTree.node node01_0088Reverse node01_0089Reverse
theorem node02_0044Scan : node02_0044.scanTree (State.two 10000262381158169316 10000262387482807609)=some (State.two 10000268364266888464 10000268364377093913) := scan_node node01_0088Scan node01_0089Scan
theorem node02_0044Size : node02_0044.size=2048 := by
  change node01_0088.size+node01_0089.size=2048
  rw [node01_0088Size,node01_0089Size]

def node02_0045 : RankTree := .node 1024 node01_0090 node01_0091
theorem node02_0045Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0045 := ReverseTree.node node01_0090Reverse node01_0091Reverse
theorem node02_0045Scan : node02_0045.scanTree (State.two 10000268364266888464 10000268364377093913)=some (State.two 10000274322078829156 10000274325751808000) := scan_node node01_0090Scan node01_0091Scan
theorem node02_0045Size : node02_0045.size=2048 := by
  change node01_0090.size+node01_0091.size=2048
  rw [node01_0090Size,node01_0091Size]

def node02_0046 : RankTree := .node 1024 node01_0092 node01_0093
theorem node02_0046Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0046 := ReverseTree.node node01_0092Reverse node01_0093Reverse
theorem node02_0046Scan : node02_0046.scanTree (State.two 10000274322078829156 10000274325751808000)=some (State.two 10000280278710879408 10000280279892544576) := scan_node node01_0092Scan node01_0093Scan
theorem node02_0046Size : node02_0046.size=2048 := by
  change node01_0092.size+node01_0093.size=2048
  rw [node01_0092Size,node01_0093Size]

def node02_0047 : RankTree := .node 1024 node01_0094 node01_0095
theorem node02_0047Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0047 := ReverseTree.node node01_0094Reverse node01_0095Reverse
theorem node02_0047Scan : node02_0047.scanTree (State.two 10000280278710879408 10000280279892544576)=some (State.two 10000286278437065000 10000286281980555625) := scan_node node01_0094Scan node01_0095Scan
theorem node02_0047Size : node02_0047.size=2048 := by
  change node01_0094.size+node01_0095.size=2048
  rw [node01_0094Size,node01_0095Size]

def node02_0048 : RankTree := .node 1024 node01_0096 node01_0097
theorem node02_0048Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0048 := ReverseTree.node node01_0096Reverse node01_0097Reverse
theorem node02_0048Scan : node02_0048.scanTree (State.two 10000286278437065000 10000286281980555625)=some (State.two 10000292276993030429 10000292277745720129) := scan_node node01_0096Scan node01_0097Scan
theorem node02_0048Size : node02_0048.size=2048 := by
  change node01_0096.size+node01_0097.size=2048
  rw [node01_0096Size,node01_0097Size]

def node02_0049 : RankTree := .node 1024 node01_0098 node01_0099
theorem node02_0049Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0049 := ReverseTree.node node01_0098Reverse node01_0099Reverse
theorem node02_0049Scan : node02_0049.scanTree (State.two 10000292276993030429 10000292277745720129)=some (State.two 10000298229240134596 10000298235564784225) := scan_node node01_0098Scan node01_0099Scan
theorem node02_0049Size : node02_0049.size=2048 := by
  change node01_0098.size+node01_0099.size=2048
  rw [node01_0098Size,node01_0099Size]

def node02_0050 : RankTree := .node 1024 node01_0100 node01_0101
theorem node02_0050Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0050 := ReverseTree.node node01_0100Reverse node01_0101Reverse
theorem node02_0050Scan : node02_0050.scanTree (State.two 10000298229240134596 10000298235564784225)=some (State.two 10000304168087017009 10000304170717921875) := scan_node node01_0100Scan node01_0101Scan
theorem node02_0050Size : node02_0050.size=2048 := by
  change node01_0100.size+node01_0101.size=2048
  rw [node01_0100Size,node01_0101Size]

def node02_0051 : RankTree := .node 1024 node01_0102 node01_0103
theorem node02_0051Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0051 := ReverseTree.node node01_0102Reverse node01_0103Reverse
theorem node02_0051Scan : node02_0051.scanTree (State.two 10000304168087017009 10000304170717921875)=some (State.two 10000310110760048625 10000310113260316249) := scan_node node01_0102Scan node01_0103Scan
theorem node02_0051Size : node02_0051.size=2048 := by
  change node01_0102.size+node01_0103.size=2048
  rw [node01_0102Size,node01_0103Size]

def node02_0052 : RankTree := .node 1024 node01_0104 node01_0105
theorem node02_0052Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0052 := ReverseTree.node node01_0104Reverse node01_0105Reverse
theorem node02_0052Scan : node02_0052.scanTree (State.two 10000310110760048625 10000310113260316249)=some (State.two 10000316067436336563 10000316071084693225) := scan_node node01_0104Scan node01_0105Scan
theorem node02_0052Size : node02_0052.size=2048 := by
  change node01_0104.size+node01_0105.size=2048
  rw [node01_0104Size,node01_0105Size]

def node02_0053 : RankTree := .node 1024 node01_0106 node01_0107
theorem node02_0053Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0053 := ReverseTree.node node01_0106Reverse node01_0107Reverse
theorem node02_0053Scan : node02_0053.scanTree (State.two 10000316067436336563 10000316071084693225)=some (State.two 10000321971988930624 10000321977240827407) := scan_node node01_0106Scan node01_0107Scan
theorem node02_0053Size : node02_0053.size=2048 := by
  change node01_0106.size+node01_0107.size=2048
  rw [node01_0106Size,node01_0107Size]

def node02_0054 : RankTree := .node 1024 node01_0108 node01_0109
theorem node02_0054Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0054 := ReverseTree.node node01_0108Reverse node01_0109Reverse
theorem node02_0054Scan : node02_0054.scanTree (State.two 10000321971988930624 10000321977240827407)=some (State.two 10000327964161827627 10000327966641013500) := scan_node node01_0108Scan node01_0109Scan
theorem node02_0054Size : node02_0054.size=2048 := by
  change node01_0108.size+node01_0109.size=2048
  rw [node01_0108Size,node01_0109Size]

def node02_0055 : RankTree := .node 1024 node01_0110 node01_0111
theorem node02_0055Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0055 := ReverseTree.node node01_0110Reverse node01_0111Reverse
theorem node02_0055Scan : node02_0055.scanTree (State.two 10000327964161827627 10000327966641013500)=some (State.two 10000333894949775432 10000333896931549728) := scan_node node01_0110Scan node01_0111Scan
theorem node02_0055Size : node02_0055.size=2048 := by
  change node01_0110.size+node01_0111.size=2048
  rw [node01_0110Size,node01_0111Size]

def node02_0056 : RankTree := .node 1024 node01_0112 node01_0113
theorem node02_0056Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0056 := ReverseTree.node node01_0112Reverse node01_0113Reverse
theorem node02_0056Scan : node02_0056.scanTree (State.two 10000333894949775432 10000333896931549728)=some (State.two 10000339852015206400 10000339853916977352) := scan_node node01_0112Scan node01_0113Scan
theorem node02_0056Size : node02_0056.size=2048 := by
  change node01_0112.size+node01_0113.size=2048
  rw [node01_0112Size,node01_0113Size]

def node02_0057 : RankTree := .node 1024 node01_0114 node01_0115
theorem node02_0057Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0057 := ReverseTree.node node01_0114Reverse node01_0115Reverse
theorem node02_0057Scan : node02_0057.scanTree (State.two 10000339852015206400 10000339853916977352)=some (State.two 10000345803311216896 10000345807021369851) := scan_node node01_0114Scan node01_0115Scan
theorem node02_0057Size : node02_0057.size=2048 := by
  change node01_0114.size+node01_0115.size=2048
  rw [node01_0114Size,node01_0115Size]

def node02_0058 : RankTree := .node 1024 node01_0116 node01_0117
theorem node02_0058Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0058 := ReverseTree.node node01_0116Reverse node01_0117Reverse
theorem node02_0058Scan : node02_0058.scanTree (State.two 10000345803311216896 10000345807021369851)=some (State.two 10000351785782013728 10000351786444891524) := scan_node node01_0116Scan node01_0117Scan
theorem node02_0058Size : node02_0058.size=2048 := by
  change node01_0116.size+node01_0117.size=2048
  rw [node01_0116Size,node01_0117Size]

def node02_0059 : RankTree := .node 1024 node01_0118 node01_0119
theorem node02_0059Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0059 := ReverseTree.node node01_0118Reverse node01_0119Reverse
theorem node02_0059Scan : node02_0059.scanTree (State.two 10000351785782013728 10000351786444891524)=some (State.two 10000357765670498000 10000357769580355984) := scan_node node01_0118Scan node01_0119Scan
theorem node02_0059Size : node02_0059.size=2048 := by
  change node01_0118.size+node01_0119.size=2048
  rw [node01_0118Size,node01_0119Size]

def node02_0060 : RankTree := .node 1024 node01_0120 node01_0121
theorem node02_0060Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0060 := ReverseTree.node node01_0120Reverse node01_0121Reverse
theorem node02_0060Scan : node02_0060.scanTree (State.two 10000357765670498000 10000357769580355984)=some (State.two 10000363740068269584 10000363746392939929) := scan_node node01_0120Scan node01_0121Scan
theorem node02_0060Size : node02_0060.size=2048 := by
  change node01_0120.size+node01_0121.size=2048
  rw [node01_0120Size,node01_0121Size]

def node02_0061 : RankTree := .node 1024 node01_0122 node01_0123
theorem node02_0061Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0061 := ReverseTree.node node01_0122Reverse node01_0123Reverse
theorem node02_0061Scan : node02_0061.scanTree (State.two 10000363740068269584 10000363746392939929)=some (State.two 10000369668484694448 10000369670614492916) := scan_node node01_0122Scan node01_0123Scan
theorem node02_0061Size : node02_0061.size=2048 := by
  change node01_0122.size+node01_0123.size=2048
  rw [node01_0122Size,node01_0123Size]

def node02_0062 : RankTree := .node 1024 node01_0124 node01_0125
theorem node02_0062Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0062 := ReverseTree.node node01_0124Reverse node01_0125Reverse
theorem node02_0062Scan : node02_0062.scanTree (State.two 10000369668484694448 10000369670614492916)=some (State.two 10000375631644561352 10000375636776724809) := scan_node node01_0124Scan node01_0125Scan
theorem node02_0062Size : node02_0062.size=2048 := by
  change node01_0124.size+node01_0125.size=2048
  rw [node01_0124Size,node01_0125Size]

def node02_0063 : RankTree := .node 1024 node01_0126 node01_0127
theorem node02_0063Reverse : ReverseTree 10000000000000000001 10001000000000000000 node02_0063 := ReverseTree.node node01_0126Reverse node01_0127Reverse
theorem node02_0063Scan : node02_0063.scanTree (State.two 10000375631644561352 10000375636776724809)=some (State.two 10000381534660490391 10000381534975763912) := scan_node node01_0126Scan node01_0127Scan
theorem node02_0063Size : node02_0063.size=2048 := by
  change node01_0126.size+node01_0127.size=2048
  rw [node01_0126Size,node01_0127Size]

end Erdos938Finite.Data
