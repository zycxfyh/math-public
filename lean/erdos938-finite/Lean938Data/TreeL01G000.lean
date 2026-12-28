import Lean938Data.TreeL00G000
import Lean938Data.TreeL00G001

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node01_0000 : RankTree := .node 512 node00_0000 node00_0001
theorem node01_0000Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0000 := ReverseTree.node node00_0000Reverse node00_0001Reverse
theorem node01_0000Scan : node01_0000.scanTree State.empty=some (State.two 10000002958827184384 10000002964464581600) := scan_node node00_0000Scan node00_0001Scan
theorem node01_0000Size : node01_0000.size=1024 := by
  change node00_0000.size+node00_0001.size=1024
  rw [node00_0000Size,node00_0001Size]

def node01_0001 : RankTree := .node 512 node00_0002 node00_0003
theorem node01_0001Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0001 := ReverseTree.node node00_0002Reverse node00_0003Reverse
theorem node01_0001Scan : node01_0001.scanTree (State.two 10000002958827184384 10000002964464581600)=some (State.two 10000005933918651728 10000005937693402801) := scan_node node00_0002Scan node00_0003Scan
theorem node01_0001Size : node01_0001.size=1024 := by
  change node00_0002.size+node00_0003.size=1024
  rw [node00_0002Size,node00_0003Size]

def node01_0002 : RankTree := .node 512 node00_0004 node00_0005
theorem node01_0002Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0002 := ReverseTree.node node00_0004Reverse node00_0005Reverse
theorem node01_0002Scan : node01_0002.scanTree (State.two 10000005933918651728 10000005937693402801)=some (State.two 10000008916560064900 10000008922884623041) := scan_node node00_0004Scan node00_0005Scan
theorem node01_0002Size : node01_0002.size=1024 := by
  change node00_0004.size+node00_0005.size=1024
  rw [node00_0004Size,node00_0005Size]

def node01_0003 : RankTree := .node 512 node00_0006 node00_0007
theorem node01_0003Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0003 := ReverseTree.node node00_0006Reverse node00_0007Reverse
theorem node01_0003Scan : node01_0003.scanTree (State.two 10000008916560064900 10000008922884623041)=some (State.two 10000011900359197728 10000011901751729764) := scan_node node00_0006Scan node00_0007Scan
theorem node01_0003Size : node01_0003.size=1024 := by
  change node00_0006.size+node00_0007.size=1024
  rw [node00_0006Size,node00_0007Size]

def node01_0004 : RankTree := .node 512 node00_0008 node00_0009
theorem node01_0004Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0004 := ReverseTree.node node00_0008Reverse node00_0009Reverse
theorem node01_0004Scan : node01_0004.scanTree (State.two 10000011900359197728 10000011901751729764)=some (State.two 10000014874294720144 10000014880619280169) := scan_node node00_0008Scan node00_0009Scan
theorem node01_0004Size : node01_0004.size=1024 := by
  change node00_0008.size+node00_0009.size=1024
  rw [node00_0008Size,node00_0009Size]

def node01_0005 : RankTree := .node 512 node00_0010 node00_0011
theorem node01_0005Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0005 := ReverseTree.node node00_0010Reverse node00_0011Reverse
theorem node01_0005Scan : node01_0005.scanTree (State.two 10000014874294720144 10000014880619280169)=some (State.two 10000017856248903125 10000017857248721352) := scan_node node00_0010Scan node00_0011Scan
theorem node01_0005Size : node01_0005.size=1024 := by
  change node00_0010.size+node00_0011.size=1024
  rw [node00_0010Size,node00_0011Size]

def node01_0006 : RankTree := .node 512 node00_0012 node00_0013
theorem node01_0006Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0006 := ReverseTree.node node00_0012Reverse node00_0013Reverse
theorem node01_0006Scan : node01_0006.scanTree (State.two 10000017856248903125 10000017857248721352)=some (State.two 10000020838355712025 10000020844638429728) := scan_node node00_0012Scan node00_0013Scan
theorem node01_0006Size : node01_0006.size=1024 := by
  change node00_0012.size+node00_0013.size=1024
  rw [node00_0012Size,node00_0013Size]

def node01_0007 : RankTree := .node 512 node00_0014 node00_0015
theorem node01_0007Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0007 := ReverseTree.node node00_0014Reverse node00_0015Reverse
theorem node01_0007Scan : node01_0007.scanTree (State.two 10000020838355712025 10000020844638429728)=some (State.two 10000023815817610924 10000023817224593476) := scan_node node00_0014Scan node00_0015Scan
theorem node01_0007Size : node01_0007.size=1024 := by
  change node00_0014.size+node00_0015.size=1024
  rw [node00_0014Size,node00_0015Size]

def node01_0008 : RankTree := .node 512 node00_0016 node00_0017
theorem node01_0008Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0008 := ReverseTree.node node00_0016Reverse node00_0017Reverse
theorem node01_0008Scan : node01_0008.scanTree (State.two 10000023815817610924 10000023817224593476)=some (State.two 10000026801009731647 10000026801530617352) := scan_node node00_0016Scan node00_0017Scan
theorem node01_0008Size : node01_0008.size=1024 := by
  change node00_0016.size+node00_0017.size=1024
  rw [node00_0016Size,node00_0017Size]

def node01_0009 : RankTree := .node 512 node00_0018 node00_0019
theorem node01_0009Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0009 := ReverseTree.node node00_0018Reverse node00_0019Reverse
theorem node01_0009Scan : node01_0009.scanTree (State.two 10000026801009731647 10000026801530617352)=some (State.two 10000029800022201000 10000029800261946384) := scan_node node00_0018Scan node00_0019Scan
theorem node01_0009Size : node01_0009.size=1024 := by
  change node00_0018.size+node00_0019.size=1024
  rw [node00_0018Size,node00_0019Size]

def node01_0010 : RankTree := .node 512 node00_0020 node00_0021
theorem node01_0010Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0010 := ReverseTree.node node00_0020Reverse node00_0021Reverse
theorem node01_0010Scan : node01_0010.scanTree (State.two 10000029800022201000 10000029800261946384)=some (State.two 10000032781533334400 10000032782859036603) := scan_node node00_0020Scan node00_0021Scan
theorem node01_0010Size : node01_0010.size=1024 := by
  change node00_0020.size+node00_0021.size=1024
  rw [node00_0020Size,node00_0021Size]

def node01_0011 : RankTree := .node 512 node00_0022 node00_0023
theorem node01_0011Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0011 := ReverseTree.node node00_0022Reverse node00_0023Reverse
theorem node01_0011Scan : node01_0011.scanTree (State.two 10000032781533334400 10000032782859036603)=some (State.two 10000035776976522489 10000035781593664968) := scan_node node00_0022Scan node00_0023Scan
theorem node01_0011Size : node01_0011.size=1024 := by
  change node00_0022.size+node00_0023.size=1024
  rw [node00_0022Size,node00_0023Size]

def node01_0012 : RankTree := .node 512 node00_0024 node00_0025
theorem node01_0012Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0012 := ReverseTree.node node00_0024Reverse node00_0025Reverse
theorem node01_0012Scan : node01_0012.scanTree (State.two 10000035776976522489 10000035781593664968)=some (State.two 10000038781145899264 10000038786639265125) := scan_node node00_0024Scan node00_0025Scan
theorem node01_0012Size : node01_0012.size=1024 := by
  change node00_0024.size+node00_0025.size=1024
  rw [node00_0024Size,node00_0025Size]

def node01_0013 : RankTree := .node 512 node00_0026 node00_0027
theorem node01_0013Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0013 := ReverseTree.node node00_0026Reverse node00_0027Reverse
theorem node01_0013Scan : node01_0013.scanTree (State.two 10000038781145899264 10000038786639265125)=some (State.two 10000041760017453169 10000041761157129792) := scan_node node00_0026Scan node00_0027Scan
theorem node01_0013Size : node01_0013.size=1024 := by
  change node00_0026.size+node00_0027.size=1024
  rw [node00_0026Size,node00_0027Size]

def node01_0014 : RankTree := .node 512 node00_0028 node00_0029
theorem node01_0014Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0014 := ReverseTree.node node00_0028Reverse node00_0029Reverse
theorem node01_0014Scan : node01_0014.scanTree (State.two 10000041760017453169 10000041761157129792)=some (State.two 10000044761660744648 10000044764187728644) := scan_node node00_0028Scan node00_0029Scan
theorem node01_0014Size : node01_0014.size=1024 := by
  change node00_0028.size+node00_0029.size=1024
  rw [node00_0028Size,node00_0029Size]

def node01_0015 : RankTree := .node 512 node00_0030 node00_0031
theorem node01_0015Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0015 := ReverseTree.node node00_0030Reverse node00_0031Reverse
theorem node01_0015Scan : node01_0015.scanTree (State.two 10000044761660744648 10000044764187728644)=some (State.two 10000047755918246697 10000047762033884944) := scan_node node00_0030Scan node00_0031Scan
theorem node01_0015Size : node01_0015.size=1024 := by
  change node00_0030.size+node00_0031.size=1024
  rw [node00_0030Size,node00_0031Size]

def node01_0016 : RankTree := .node 512 node00_0032 node00_0033
theorem node01_0016Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0016 := ReverseTree.node node00_0032Reverse node00_0033Reverse
theorem node01_0016Scan : node01_0016.scanTree (State.two 10000047755918246697 10000047762033884944)=some (State.two 10000050759880490596 10000050762993581007) := scan_node node00_0032Scan node00_0033Scan
theorem node01_0016Size : node01_0016.size=1024 := by
  change node00_0032.size+node00_0033.size=1024
  rw [node00_0032Size,node00_0033Size]

def node01_0017 : RankTree := .node 512 node00_0034 node00_0035
theorem node01_0017Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0017 := ReverseTree.node node00_0034Reverse node00_0035Reverse
theorem node01_0017Scan : node01_0017.scanTree (State.two 10000050759880490596 10000050762993581007)=some (State.two 10000053741731856392 10000053744588000000) := scan_node node00_0034Scan node00_0035Scan
theorem node01_0017Size : node01_0017.size=1024 := by
  change node00_0034.size+node00_0035.size=1024
  rw [node00_0034Size,node00_0035Size]

def node01_0018 : RankTree := .node 512 node00_0036 node00_0037
theorem node01_0018Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0018 := ReverseTree.node node00_0036Reverse node00_0037Reverse
theorem node01_0018Scan : node01_0018.scanTree (State.two 10000053741731856392 10000053744588000000)=some (State.two 10000056729126924800 10000056730276756900) := scan_node node00_0036Scan node00_0037Scan
theorem node01_0018Size : node01_0018.size=1024 := by
  change node00_0036.size+node00_0037.size=1024
  rw [node00_0036Size,node00_0037Size]

def node01_0019 : RankTree := .node 512 node00_0038 node00_0039
theorem node01_0019Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0019 := ReverseTree.node node00_0038Reverse node00_0039Reverse
theorem node01_0019Scan : node01_0019.scanTree (State.two 10000056729126924800 10000056730276756900)=some (State.two 10000059709150984201 10000059714113371056) := scan_node node00_0038Scan node00_0039Scan
theorem node01_0019Size : node01_0019.size=1024 := by
  change node00_0038.size+node00_0039.size=1024
  rw [node00_0038Size,node00_0039Size]

def node01_0020 : RankTree := .node 512 node00_0040 node00_0041
theorem node01_0020Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0020 := ReverseTree.node node00_0040Reverse node00_0041Reverse
theorem node01_0020Scan : node01_0020.scanTree (State.two 10000059709150984201 10000059714113371056)=some (State.two 10000062637429054096 10000062643605416263) := scan_node node00_0040Scan node00_0041Scan
theorem node01_0020Size : node01_0020.size=1024 := by
  change node00_0040.size+node00_0041.size=1024
  rw [node00_0040Size,node00_0041Size]

def node01_0021 : RankTree := .node 512 node00_0042 node00_0043
theorem node01_0021Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0021 := ReverseTree.node node00_0042Reverse node00_0043Reverse
theorem node01_0021Scan : node01_0021.scanTree (State.two 10000062637429054096 10000062643605416263)=some (State.two 10000065581554422744 10000065583983192200) := scan_node node00_0042Scan node00_0043Scan
theorem node01_0021Size : node01_0021.size=1024 := by
  change node00_0042.size+node00_0043.size=1024
  rw [node00_0042Size,node00_0043Size]

def node01_0022 : RankTree := .node 512 node00_0044 node00_0045
theorem node01_0022Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0022 := ReverseTree.node node00_0044Reverse node00_0045Reverse
theorem node01_0022Scan : node01_0022.scanTree (State.two 10000065581554422744 10000065583983192200)=some (State.two 10000068607157239808 10000068607828866064) := scan_node node00_0044Scan node00_0045Scan
theorem node01_0022Size : node01_0022.size=1024 := by
  change node00_0044.size+node00_0045.size=1024
  rw [node00_0044Size,node00_0045Size]

def node01_0023 : RankTree := .node 512 node00_0046 node00_0047
theorem node01_0023Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0023 := ReverseTree.node node00_0046Reverse node00_0047Reverse
theorem node01_0023Scan : node01_0023.scanTree (State.two 10000068607157239808 10000068607828866064)=some (State.two 10000071540888705152 10000071542432816784) := scan_node node00_0046Scan node00_0047Scan
theorem node01_0023Size : node01_0023.size=1024 := by
  change node00_0046.size+node00_0047.size=1024
  rw [node00_0046Size,node00_0047Size]

def node01_0024 : RankTree := .node 512 node00_0048 node00_0049
theorem node01_0024Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0024 := ReverseTree.node node00_0048Reverse node00_0049Reverse
theorem node01_0024Scan : node01_0024.scanTree (State.two 10000071540888705152 10000071542432816784)=some (State.two 10000074504939303384 10000074508660092481) := scan_node node00_0048Scan node00_0049Scan
theorem node01_0024Size : node01_0024.size=1024 := by
  change node00_0048.size+node00_0049.size=1024
  rw [node00_0048Size,node00_0049Size]

def node01_0025 : RankTree := .node 512 node00_0050 node00_0051
theorem node01_0025Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0025 := ReverseTree.node node00_0050Reverse node00_0051Reverse
theorem node01_0025Scan : node01_0025.scanTree (State.two 10000074504939303384 10000074508660092481)=some (State.two 10000077519472813948 10000077525077816293) := scan_node node00_0050Scan node00_0051Scan
theorem node01_0025Size : node01_0025.size=1024 := by
  change node00_0050.size+node00_0051.size=1024
  rw [node00_0050Size,node00_0051Size]

def node01_0026 : RankTree := .node 512 node00_0052 node00_0053
theorem node01_0026Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0026 := ReverseTree.node node00_0052Reverse node00_0053Reverse
theorem node01_0026Scan : node01_0026.scanTree (State.two 10000077519472813948 10000077525077816293)=some (State.two 10000080517010932881 10000080520971840800) := scan_node node00_0052Scan node00_0053Scan
theorem node01_0026Size : node01_0026.size=1024 := by
  change node00_0052.size+node00_0053.size=1024
  rw [node00_0052Size,node00_0053Size]

def node01_0027 : RankTree := .node 512 node00_0054 node00_0055
theorem node01_0027Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0027 := ReverseTree.node node00_0054Reverse node00_0055Reverse
theorem node01_0027Scan : node01_0027.scanTree (State.two 10000080517010932881 10000080520971840800)=some (State.two 10000083458297320587 10000083464265794449) := scan_node node00_0054Scan node00_0055Scan
theorem node01_0027Size : node01_0027.size=1024 := by
  change node00_0054.size+node00_0055.size=1024
  rw [node00_0054Size,node00_0055Size]

def node01_0028 : RankTree := .node 512 node00_0056 node00_0057
theorem node01_0028Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0028 := ReverseTree.node node00_0056Reverse node00_0057Reverse
theorem node01_0028Scan : node01_0028.scanTree (State.two 10000083458297320587 10000083464265794449)=some (State.two 10000086418482582253 10000086421571981532) := scan_node node00_0056Scan node00_0057Scan
theorem node01_0028Size : node01_0028.size=1024 := by
  change node00_0056.size+node00_0057.size=1024
  rw [node00_0056Size,node00_0057Size]

def node01_0029 : RankTree := .node 512 node00_0058 node00_0059
theorem node01_0029Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0029 := ReverseTree.node node00_0058Reverse node00_0059Reverse
theorem node01_0029Scan : node01_0029.scanTree (State.two 10000086418482582253 10000086421571981532)=some (State.two 10000089434671823601 10000089439453501587) := scan_node node00_0058Scan node00_0059Scan
theorem node01_0029Size : node01_0029.size=1024 := by
  change node00_0058.size+node00_0059.size=1024
  rw [node00_0058Size,node00_0059Size]

def node01_0030 : RankTree := .node 512 node00_0060 node00_0061
theorem node01_0030Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0030 := ReverseTree.node node00_0060Reverse node00_0061Reverse
theorem node01_0030Scan : node01_0030.scanTree (State.two 10000089434671823601 10000089439453501587)=some (State.two 10000092415804198400 10000092416904912200) := scan_node node00_0060Scan node00_0061Scan
theorem node01_0030Size : node01_0030.size=1024 := by
  change node00_0060.size+node00_0061.size=1024
  rw [node00_0060Size,node00_0061Size]

def node01_0031 : RankTree := .node 512 node00_0062 node00_0063
theorem node01_0031Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0031 := ReverseTree.node node00_0062Reverse node00_0063Reverse
theorem node01_0031Scan : node01_0031.scanTree (State.two 10000092415804198400 10000092416904912200)=some (State.two 10000095392430464049 10000095397522409144) := scan_node node00_0062Scan node00_0063Scan
theorem node01_0031Size : node01_0031.size=1024 := by
  change node00_0062.size+node00_0063.size=1024
  rw [node00_0062Size,node00_0063Size]

def node01_0032 : RankTree := .node 512 node00_0064 node00_0065
theorem node01_0032Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0032 := ReverseTree.node node00_0064Reverse node00_0065Reverse
theorem node01_0032Scan : node01_0032.scanTree (State.two 10000095392430464049 10000095397522409144)=some (State.two 10000098355929785352 10000098358661276944) := scan_node node00_0064Scan node00_0065Scan
theorem node01_0032Size : node01_0032.size=1024 := by
  change node00_0064.size+node00_0065.size=1024
  rw [node00_0064Size,node00_0065Size]

def node01_0033 : RankTree := .node 512 node00_0066 node00_0067
theorem node01_0033Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0033 := ReverseTree.node node00_0066Reverse node00_0067Reverse
theorem node01_0033Scan : node01_0033.scanTree (State.two 10000098355929785352 10000098358661276944)=some (State.two 10000101350190879225 10000101356515466596) := scan_node node00_0066Scan node00_0067Scan
theorem node01_0033Size : node01_0033.size=1024 := by
  change node00_0066.size+node00_0067.size=1024
  rw [node00_0066Size,node00_0067Size]

def node01_0034 : RankTree := .node 512 node00_0068 node00_0069
theorem node01_0034Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0034 := ReverseTree.node node00_0068Reverse node00_0069Reverse
theorem node01_0034Scan : node01_0034.scanTree (State.two 10000101350190879225 10000101356515466596)=some (State.two 10000104330733696328 10000104335396340649) := scan_node node00_0068Scan node00_0069Scan
theorem node01_0034Size : node01_0034.size=1024 := by
  change node00_0068.size+node00_0069.size=1024
  rw [node00_0068Size,node00_0069Size]

def node01_0035 : RankTree := .node 512 node00_0070 node00_0071
theorem node01_0035Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0035 := ReverseTree.node node00_0070Reverse node00_0071Reverse
theorem node01_0035Scan : node01_0035.scanTree (State.two 10000104330733696328 10000104335396340649)=some (State.two 10000107317003360256 10000107317205717075) := scan_node node00_0070Scan node00_0071Scan
theorem node01_0035Size : node01_0035.size=1024 := by
  change node00_0070.size+node00_0071.size=1024
  rw [node00_0070Size,node00_0071Size]

def node01_0036 : RankTree := .node 512 node00_0072 node00_0073
theorem node01_0036Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0036 := ReverseTree.node node00_0072Reverse node00_0073Reverse
theorem node01_0036Scan : node01_0036.scanTree (State.two 10000107317003360256 10000107317205717075)=some (State.two 10000110299484010000 10000110305539392200) := scan_node node00_0072Scan node00_0073Scan
theorem node01_0036Size : node01_0036.size=1024 := by
  change node00_0072.size+node00_0073.size=1024
  rw [node00_0072Size,node00_0073Size]

def node01_0037 : RankTree := .node 512 node00_0074 node00_0075
theorem node01_0037Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0037 := ReverseTree.node node00_0074Reverse node00_0075Reverse
theorem node01_0037Scan : node01_0037.scanTree (State.two 10000110299484010000 10000110305539392200)=some (State.two 10000113284690807184 10000113287841008696) := scan_node node00_0074Scan node00_0075Scan
theorem node01_0037Size : node01_0037.size=1024 := by
  change node00_0074.size+node00_0075.size=1024
  rw [node00_0074Size,node00_0075Size]

def node01_0038 : RankTree := .node 512 node00_0076 node00_0077
theorem node01_0038Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0038 := ReverseTree.node node00_0076Reverse node00_0077Reverse
theorem node01_0038Scan : node01_0038.scanTree (State.two 10000113284690807184 10000113287841008696)=some (State.two 10000116257567948752 10000116262458225152) := scan_node node00_0076Scan node00_0077Scan
theorem node01_0038Size : node01_0038.size=1024 := by
  change node00_0076.size+node00_0077.size=1024
  rw [node00_0076Size,node00_0077Size]

def node01_0039 : RankTree := .node 512 node00_0078 node00_0079
theorem node01_0039Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0039 := ReverseTree.node node00_0078Reverse node00_0079Reverse
theorem node01_0039Scan : node01_0039.scanTree (State.two 10000116257567948752 10000116262458225152)=some (State.two 10000119217158180100 10000119218813631292) := scan_node node00_0078Scan node00_0079Scan
theorem node01_0039Size : node01_0039.size=1024 := by
  change node00_0078.size+node00_0079.size=1024
  rw [node00_0078Size,node00_0079Size]

def node01_0040 : RankTree := .node 512 node00_0080 node00_0081
theorem node01_0040Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0040 := ReverseTree.node node00_0080Reverse node00_0081Reverse
theorem node01_0040Scan : node01_0040.scanTree (State.two 10000119217158180100 10000119218813631292)=some (State.two 10000122202366308324 10000122204390252588) := scan_node node00_0080Scan node00_0081Scan
theorem node01_0040Size : node01_0040.size=1024 := by
  change node00_0080.size+node00_0081.size=1024
  rw [node00_0080Size,node00_0081Size]

def node01_0041 : RankTree := .node 512 node00_0082 node00_0083
theorem node01_0041Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0041 := ReverseTree.node node00_0082Reverse node00_0083Reverse
theorem node01_0041Scan : node01_0041.scanTree (State.two 10000122202366308324 10000122204390252588)=some (State.two 10000125188895473352 10000125192602721967) := scan_node node00_0082Scan node00_0083Scan
theorem node01_0041Size : node01_0041.size=1024 := by
  change node00_0082.size+node00_0083.size=1024
  rw [node00_0082Size,node00_0083Size]

def node01_0042 : RankTree := .node 512 node00_0084 node00_0085
theorem node01_0042Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0042 := ReverseTree.node node00_0084Reverse node00_0085Reverse
theorem node01_0042Scan : node01_0042.scanTree (State.two 10000125188895473352 10000125192602721967)=some (State.two 10000128166459305625 10000128172783901476) := scan_node node00_0084Scan node00_0085Scan
theorem node01_0042Size : node01_0042.size=1024 := by
  change node00_0084.size+node00_0085.size=1024
  rw [node00_0084Size,node00_0085Size]

def node01_0043 : RankTree := .node 512 node00_0086 node00_0087
theorem node01_0043Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0043 := ReverseTree.node node00_0086Reverse node00_0087Reverse
theorem node01_0043Scan : node01_0043.scanTree (State.two 10000128166459305625 10000128172783901476)=some (State.two 10000131132694979236 10000131135177186125) := scan_node node00_0086Scan node00_0087Scan
theorem node01_0043Size : node01_0043.size=1024 := by
  change node00_0086.size+node00_0087.size=1024
  rw [node00_0086Size,node00_0087Size]

def node01_0044 : RankTree := .node 512 node00_0088 node00_0089
theorem node01_0044Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0044 := ReverseTree.node node00_0088Reverse node00_0089Reverse
theorem node01_0044Scan : node01_0044.scanTree (State.two 10000131132694979236 10000131135177186125)=some (State.two 10000134115336705568 10000134117904885956) := scan_node node00_0088Scan node00_0089Scan
theorem node01_0044Size : node01_0044.size=1024 := by
  change node00_0088.size+node00_0089.size=1024
  rw [node00_0088Size,node00_0089Size]

def node01_0045 : RankTree := .node 512 node00_0090 node00_0091
theorem node01_0045Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0045 := ReverseTree.node node00_0090Reverse node00_0091Reverse
theorem node01_0045Scan : node01_0045.scanTree (State.two 10000134115336705568 10000134117904885956)=some (State.two 10000137065167646224 10000137066966446408) := scan_node node00_0090Scan node00_0091Scan
theorem node01_0045Size : node01_0045.size=1024 := by
  change node00_0090.size+node00_0091.size=1024
  rw [node00_0090Size,node00_0091Size]

def node01_0046 : RankTree := .node 512 node00_0092 node00_0093
theorem node01_0046Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0046 := ReverseTree.node node00_0092Reverse node00_0093Reverse
theorem node01_0046Scan : node01_0046.scanTree (State.two 10000137065167646224 10000137066966446408)=some (State.two 10000140072262630088 10000140075441909172) := scan_node node00_0092Scan node00_0093Scan
theorem node01_0046Size : node01_0046.size=1024 := by
  change node00_0092.size+node00_0093.size=1024
  rw [node00_0092Size,node00_0093Size]

def node01_0047 : RankTree := .node 512 node00_0094 node00_0095
theorem node01_0047Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0047 := ReverseTree.node node00_0094Reverse node00_0095Reverse
theorem node01_0047Scan : node01_0047.scanTree (State.two 10000140072262630088 10000140075441909172)=some (State.two 10000143048238877284 10000143048359874375) := scan_node node00_0094Scan node00_0095Scan
theorem node01_0047Size : node01_0047.size=1024 := by
  change node00_0094.size+node00_0095.size=1024
  rw [node00_0094Size,node00_0095Size]

def node01_0048 : RankTree := .node 512 node00_0096 node00_0097
theorem node01_0048Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0048 := ReverseTree.node node00_0096Reverse node00_0097Reverse
theorem node01_0048Scan : node01_0048.scanTree (State.two 10000143048238877284 10000143048359874375)=some (State.two 10000146027125961001 10000146029187856500) := scan_node node00_0096Scan node00_0097Scan
theorem node01_0048Size : node01_0048.size=1024 := by
  change node00_0096.size+node00_0097.size=1024
  rw [node00_0096Size,node00_0097Size]

def node01_0049 : RankTree := .node 512 node00_0098 node00_0099
theorem node01_0049Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0049 := ReverseTree.node node00_0098Reverse node00_0099Reverse
theorem node01_0049Scan : node01_0049.scanTree (State.two 10000146027125961001 10000146029187856500)=some (State.two 10000149015953007036 10000149016599182088) := scan_node node00_0098Scan node00_0099Scan
theorem node01_0049Size : node01_0049.size=1024 := by
  change node00_0098.size+node00_0099.size=1024
  rw [node00_0098Size,node00_0099Size]

def node01_0050 : RankTree := .node 512 node00_0100 node00_0101
theorem node01_0050Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0050 := ReverseTree.node node00_0100Reverse node00_0101Reverse
theorem node01_0050Scan : node01_0050.scanTree (State.two 10000149015953007036 10000149016599182088)=some (State.two 10000151965927649344 10000151968231122048) := scan_node node00_0100Scan node00_0101Scan
theorem node01_0050Size : node01_0050.size=1024 := by
  change node00_0100.size+node00_0101.size=1024
  rw [node00_0100Size,node00_0101Size]

def node01_0051 : RankTree := .node 512 node00_0102 node00_0103
theorem node01_0051Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0051 := ReverseTree.node node00_0102Reverse node00_0103Reverse
theorem node01_0051Scan : node01_0051.scanTree (State.two 10000151965927649344 10000151968231122048)=some (State.two 10000154936517072012 10000154937752180000) := scan_node node00_0102Scan node00_0103Scan
theorem node01_0051Size : node01_0051.size=1024 := by
  change node00_0102.size+node00_0103.size=1024
  rw [node00_0102Size,node00_0103Size]

def node01_0052 : RankTree := .node 512 node00_0104 node00_0105
theorem node01_0052Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0052 := ReverseTree.node node00_0104Reverse node00_0105Reverse
theorem node01_0052Scan : node01_0052.scanTree (State.two 10000154936517072012 10000154937752180000)=some (State.two 10000157972204024396 10000157974301759044) := scan_node node00_0104Scan node00_0105Scan
theorem node01_0052Size : node01_0052.size=1024 := by
  change node00_0104.size+node00_0105.size=1024
  rw [node00_0104Size,node00_0105Size]

def node01_0053 : RankTree := .node 512 node00_0106 node00_0107
theorem node01_0053Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0053 := ReverseTree.node node00_0106Reverse node00_0107Reverse
theorem node01_0053Scan : node01_0053.scanTree (State.two 10000157972204024396 10000157974301759044)=some (State.two 10000160959515672100 10000160965840278321) := scan_node node00_0106Scan node00_0107Scan
theorem node01_0053Size : node01_0053.size=1024 := by
  change node00_0106.size+node00_0107.size=1024
  rw [node00_0106Size,node00_0107Size]

def node01_0054 : RankTree := .node 512 node00_0108 node00_0109
theorem node01_0054Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0054 := ReverseTree.node node00_0108Reverse node00_0109Reverse
theorem node01_0054Scan : node01_0054.scanTree (State.two 10000160959515672100 10000160965840278321)=some (State.two 10000163956217733000 10000163957379245056) := scan_node node00_0108Scan node00_0109Scan
theorem node01_0054Size : node01_0054.size=1024 := by
  change node00_0108.size+node00_0109.size=1024
  rw [node00_0108Size,node00_0109Size]

def node01_0055 : RankTree := .node 512 node00_0110 node00_0111
theorem node01_0055Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0055 := ReverseTree.node node00_0110Reverse node00_0111Reverse
theorem node01_0055Scan : node01_0055.scanTree (State.two 10000163956217733000 10000163957379245056)=some (State.two 10000166941061672328 10000166942594051136) := scan_node node00_0110Scan node00_0111Scan
theorem node01_0055Size : node01_0055.size=1024 := by
  change node00_0110.size+node00_0111.size=1024
  rw [node00_0110Size,node00_0111Size]

def node01_0056 : RankTree := .node 512 node00_0112 node00_0113
theorem node01_0056Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0056 := ReverseTree.node node00_0112Reverse node00_0113Reverse
theorem node01_0056Scan : node01_0056.scanTree (State.two 10000166941061672328 10000166942594051136)=some (State.two 10000169959432348089 10000169964251040800) := scan_node node00_0112Scan node00_0113Scan
theorem node01_0056Size : node01_0056.size=1024 := by
  change node00_0112.size+node00_0113.size=1024
  rw [node00_0112Size,node00_0113Size]

def node01_0057 : RankTree := .node 512 node00_0114 node00_0115
theorem node01_0057Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0057 := ReverseTree.node node00_0114Reverse node00_0115Reverse
theorem node01_0057Scan : node01_0057.scanTree (State.two 10000169959432348089 10000169964251040800)=some (State.two 10000172933774770688 10000172938323440016) := scan_node node00_0114Scan node00_0115Scan
theorem node01_0057Size : node01_0057.size=1024 := by
  change node00_0114.size+node00_0115.size=1024
  rw [node00_0114Size,node00_0115Size]

def node01_0058 : RankTree := .node 512 node00_0116 node00_0117
theorem node01_0058Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0058 := ReverseTree.node node00_0116Reverse node00_0117Reverse
theorem node01_0058Scan : node01_0058.scanTree (State.two 10000172933774770688 10000172938323440016)=some (State.two 10000175945644172925 10000175948838030400) := scan_node node00_0116Scan node00_0117Scan
theorem node01_0058Size : node01_0058.size=1024 := by
  change node00_0116.size+node00_0117.size=1024
  rw [node00_0116Size,node00_0117Size]

def node01_0059 : RankTree := .node 512 node00_0118 node00_0119
theorem node01_0059Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0059 := ReverseTree.node node00_0118Reverse node00_0119Reverse
theorem node01_0059Scan : node01_0059.scanTree (State.two 10000175945644172925 10000175948838030400)=some (State.two 10000178890712256968 10000178894101679163) := scan_node node00_0118Scan node00_0119Scan
theorem node01_0059Size : node01_0059.size=1024 := by
  change node00_0118.size+node00_0119.size=1024
  rw [node00_0118Size,node00_0119Size]

def node01_0060 : RankTree := .node 512 node00_0120 node00_0121
theorem node01_0060Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0060 := ReverseTree.node node00_0120Reverse node00_0121Reverse
theorem node01_0060Scan : node01_0060.scanTree (State.two 10000178890712256968 10000178894101679163)=some (State.two 10000181856025539396 10000181860237312200) := scan_node node00_0120Scan node00_0121Scan
theorem node01_0060Size : node01_0060.size=1024 := by
  change node00_0120.size+node00_0121.size=1024
  rw [node00_0120Size,node00_0121Size]

def node01_0061 : RankTree := .node 512 node00_0122 node00_0123
theorem node01_0061Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0061 := ReverseTree.node node00_0122Reverse node00_0123Reverse
theorem node01_0061Scan : node01_0061.scanTree (State.two 10000181856025539396 10000181860237312200)=some (State.two 10000184813458278012 10000184815944561924) := scan_node node00_0122Scan node00_0123Scan
theorem node01_0061Size : node01_0061.size=1024 := by
  change node00_0122.size+node00_0123.size=1024
  rw [node00_0122Size,node00_0123Size]

def node01_0062 : RankTree := .node 512 node00_0124 node00_0125
theorem node01_0062Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0062 := ReverseTree.node node00_0124Reverse node00_0125Reverse
theorem node01_0062Scan : node01_0062.scanTree (State.two 10000184813458278012 10000184815944561924)=some (State.two 10000187775864022500 10000187781400033568) := scan_node node00_0124Scan node00_0125Scan
theorem node01_0062Size : node01_0062.size=1024 := by
  change node00_0124.size+node00_0125.size=1024
  rw [node00_0124Size,node00_0125Size]

def node01_0063 : RankTree := .node 512 node00_0126 node00_0127
theorem node01_0063Reverse : ReverseTree 10000000000000000001 10001000000000000000 node01_0063 := ReverseTree.node node00_0126Reverse node00_0127Reverse
theorem node01_0063Scan : node01_0063.scanTree (State.two 10000187775864022500 10000187781400033568)=some (State.two 10000190748433152400 10000190750926408832) := scan_node node00_0126Scan node00_0127Scan
theorem node01_0063Size : node01_0063.size=1024 := by
  change node00_0126.size+node00_0127.size=1024
  rw [node00_0126Size,node00_0127Size]

end Erdos938Finite.Data
