import Lean938Data.Leaves000
import Lean938Data.Leaves001
import Lean938Data.Leaves002
import Lean938Data.Leaves003
import Lean938Data.Leaves004
import Lean938Data.Leaves005
import Lean938Data.Leaves006
import Lean938Data.Leaves007
import Lean938Data.Leaves008
import Lean938Data.Leaves009
import Lean938Data.Leaves010
import Lean938Data.Leaves011
import Lean938Data.Leaves012
import Lean938Data.Leaves013
import Lean938Data.Leaves014
import Lean938Data.Leaves015

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node00_0000 : RankTree := .node 256 leaf0000 leaf0001
theorem node00_0000Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0000 := ReverseTree.node leaf0000Reverse leaf0001Reverse
theorem node00_0000Scan : node00_0000.scanTree State.empty=some (State.two 10000001510989832448 10000001516435107553) := scan_node leaf0000Scan leaf0001Scan
theorem node00_0000Size : node00_0000.size=512 := by
  change leaf0000.size+leaf0001.size=512
  rw [leaf0000Size,leaf0001Size]

def node00_0001 : RankTree := .node 256 leaf0002 leaf0003
theorem node00_0001Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0001 := ReverseTree.node leaf0002Reverse leaf0003Reverse
theorem node00_0001Scan : node00_0001.scanTree (State.two 10000001510989832448 10000001516435107553)=some (State.two 10000002958827184384 10000002964464581600) := scan_node leaf0002Scan leaf0003Scan
theorem node00_0001Size : node00_0001.size=512 := by
  change leaf0002.size+leaf0003.size=512
  rw [leaf0002Size,leaf0003Size]

def node00_0002 : RankTree := .node 256 leaf0004 leaf0005
theorem node00_0002Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0002 := ReverseTree.node leaf0004Reverse leaf0005Reverse
theorem node00_0002Scan : node00_0002.scanTree (State.two 10000002958827184384 10000002964464581600)=some (State.two 10000004421758629932 10000004422944829568) := scan_node leaf0004Scan leaf0005Scan
theorem node00_0002Size : node00_0002.size=512 := by
  change leaf0004.size+leaf0005.size=512
  rw [leaf0004Size,leaf0005Size]

def node00_0003 : RankTree := .node 256 leaf0006 leaf0007
theorem node00_0003Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0003 := ReverseTree.node leaf0006Reverse leaf0007Reverse
theorem node00_0003Scan : node00_0003.scanTree (State.two 10000004421758629932 10000004422944829568)=some (State.two 10000005933918651728 10000005937693402801) := scan_node leaf0006Scan leaf0007Scan
theorem node00_0003Size : node00_0003.size=512 := by
  change leaf0006.size+leaf0007.size=512
  rw [leaf0006Size,leaf0007Size]

def node00_0004 : RankTree := .node 256 leaf0008 leaf0009
theorem node00_0004Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0004 := ReverseTree.node leaf0008Reverse leaf0009Reverse
theorem node00_0004Scan : node00_0004.scanTree (State.two 10000005933918651728 10000005937693402801)=some (State.two 10000007411315284224 10000007412324678675) := scan_node leaf0008Scan leaf0009Scan
theorem node00_0004Size : node00_0004.size=512 := by
  change leaf0008.size+leaf0009.size=512
  rw [leaf0008Size,leaf0009Size]

def node00_0005 : RankTree := .node 256 leaf0010 leaf0011
theorem node00_0005Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0005 := ReverseTree.node leaf0010Reverse leaf0011Reverse
theorem node00_0005Scan : node00_0005.scanTree (State.two 10000007411315284224 10000007412324678675)=some (State.two 10000008916560064900 10000008922884623041) := scan_node leaf0010Scan leaf0011Scan
theorem node00_0005Size : node00_0005.size=512 := by
  change leaf0010.size+leaf0011.size=512
  rw [leaf0010Size,leaf0011Size]

def node00_0006 : RankTree := .node 256 leaf0012 leaf0013
theorem node00_0006Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0006 := ReverseTree.node leaf0012Reverse leaf0013Reverse
theorem node00_0006Scan : node00_0006.scanTree (State.two 10000008916560064900 10000008922884623041)=some (State.two 10000010371208490000 10000010377533048601) := scan_node leaf0012Scan leaf0013Scan
theorem node00_0006Size : node00_0006.size=512 := by
  change leaf0012.size+leaf0013.size=512
  rw [leaf0012Size,leaf0013Size]

def node00_0007 : RankTree := .node 256 leaf0014 leaf0015
theorem node00_0007Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0007 := ReverseTree.node leaf0014Reverse leaf0015Reverse
theorem node00_0007Scan : node00_0007.scanTree (State.two 10000010371208490000 10000010377533048601)=some (State.two 10000011900359197728 10000011901751729764) := scan_node leaf0014Scan leaf0015Scan
theorem node00_0007Size : node00_0007.size=512 := by
  change leaf0014.size+leaf0015.size=512
  rw [leaf0014Size,leaf0015Size]

def node00_0008 : RankTree := .node 256 leaf0016 leaf0017
theorem node00_0008Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0008 := ReverseTree.node leaf0016Reverse leaf0017Reverse
theorem node00_0008Scan : node00_0008.scanTree (State.two 10000011900359197728 10000011901751729764)=some (State.two 10000013385109273352 10000013388023169729) := scan_node leaf0016Scan leaf0017Scan
theorem node00_0008Size : node00_0008.size=512 := by
  change leaf0016.size+leaf0017.size=512
  rw [leaf0016Size,leaf0017Size]

def node00_0009 : RankTree := .node 256 leaf0018 leaf0019
theorem node00_0009Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0009 := ReverseTree.node leaf0018Reverse leaf0019Reverse
theorem node00_0009Scan : node00_0009.scanTree (State.two 10000013385109273352 10000013388023169729)=some (State.two 10000014874294720144 10000014880619280169) := scan_node leaf0018Scan leaf0019Scan
theorem node00_0009Size : node00_0009.size=512 := by
  change leaf0018.size+leaf0019.size=512
  rw [leaf0018Size,leaf0019Size]

def node00_0010 : RankTree := .node 256 leaf0020 leaf0021
theorem node00_0010Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0010 := ReverseTree.node leaf0020Reverse leaf0021Reverse
theorem node00_0010Scan : node00_0010.scanTree (State.two 10000014874294720144 10000014880619280169)=some (State.two 10000016371323392000 10000016372498313728) := scan_node leaf0020Scan leaf0021Scan
theorem node00_0010Size : node00_0010.size=512 := by
  change leaf0020.size+leaf0021.size=512
  rw [leaf0020Size,leaf0021Size]

def node00_0011 : RankTree := .node 256 leaf0022 leaf0023
theorem node00_0011Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0011 := ReverseTree.node leaf0022Reverse leaf0023Reverse
theorem node00_0011Scan : node00_0011.scanTree (State.two 10000016371323392000 10000016372498313728)=some (State.two 10000017856248903125 10000017857248721352) := scan_node leaf0022Scan leaf0023Scan
theorem node00_0011Size : node00_0011.size=512 := by
  change leaf0022.size+leaf0023.size=512
  rw [leaf0022Size,leaf0023Size]

def node00_0012 : RankTree := .node 256 leaf0024 leaf0025
theorem node00_0012Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0012 := ReverseTree.node leaf0024Reverse leaf0025Reverse
theorem node00_0012Scan : node00_0012.scanTree (State.two 10000017856248903125 10000017857248721352)=some (State.two 10000019333110034089 10000019334892918331) := scan_node leaf0024Scan leaf0025Scan
theorem node00_0012Size : node00_0012.size=512 := by
  change leaf0024.size+leaf0025.size=512
  rw [leaf0024Size,leaf0025Size]

def node00_0013 : RankTree := .node 256 leaf0026 leaf0027
theorem node00_0013Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0013 := ReverseTree.node leaf0026Reverse leaf0027Reverse
theorem node00_0013Scan : node00_0013.scanTree (State.two 10000019333110034089 10000019334892918331)=some (State.two 10000020838355712025 10000020844638429728) := scan_node leaf0026Scan leaf0027Scan
theorem node00_0013Size : node00_0013.size=512 := by
  change leaf0026.size+leaf0027.size=512
  rw [leaf0026Size,leaf0027Size]

def node00_0014 : RankTree := .node 256 leaf0028 leaf0029
theorem node00_0014Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0014 := ReverseTree.node leaf0028Reverse leaf0029Reverse
theorem node00_0014Scan : node00_0014.scanTree (State.two 10000020838355712025 10000020844638429728)=some (State.two 10000022329389169352 10000022330952378481) := scan_node leaf0028Scan leaf0029Scan
theorem node00_0014Size : node00_0014.size=512 := by
  change leaf0028.size+leaf0029.size=512
  rw [leaf0028Size,leaf0029Size]

def node00_0015 : RankTree := .node 256 leaf0030 leaf0031
theorem node00_0015Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0015 := ReverseTree.node leaf0030Reverse leaf0031Reverse
theorem node00_0015Scan : node00_0015.scanTree (State.two 10000022329389169352 10000022330952378481)=some (State.two 10000023815817610924 10000023817224593476) := scan_node leaf0030Scan leaf0031Scan
theorem node00_0015Size : node00_0015.size=512 := by
  change leaf0030.size+leaf0031.size=512
  rw [leaf0030Size,leaf0031Size]

def node00_0016 : RankTree := .node 256 leaf0032 leaf0033
theorem node00_0016Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0016 := ReverseTree.node leaf0032Reverse leaf0033Reverse
theorem node00_0016Scan : node00_0016.scanTree (State.two 10000023815817610924 10000023817224593476)=some (State.two 10000025316146045569 10000025316779545728) := scan_node leaf0032Scan leaf0033Scan
theorem node00_0016Size : node00_0016.size=512 := by
  change leaf0032.size+leaf0033.size=512
  rw [leaf0032Size,leaf0033Size]

def node00_0017 : RankTree := .node 256 leaf0034 leaf0035
theorem node00_0017Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0017 := ReverseTree.node leaf0034Reverse leaf0035Reverse
theorem node00_0017Scan : node00_0017.scanTree (State.two 10000025316146045569 10000025316779545728)=some (State.two 10000026801009731647 10000026801530617352) := scan_node leaf0034Scan leaf0035Scan
theorem node00_0017Size : node00_0017.size=512 := by
  change leaf0034.size+leaf0035.size=512
  rw [leaf0034Size,leaf0035Size]

def node00_0018 : RankTree := .node 256 leaf0036 leaf0037
theorem node00_0018Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0018 := ReverseTree.node leaf0036Reverse leaf0037Reverse
theorem node00_0018Scan : node00_0018.scanTree (State.two 10000026801009731647 10000026801530617352)=some (State.two 10000028303828652899 10000028304170368328) := scan_node leaf0036Scan leaf0037Scan
theorem node00_0018Size : node00_0018.size=512 := by
  change leaf0036.size+leaf0037.size=512
  rw [leaf0036Size,leaf0037Size]

def node00_0019 : RankTree := .node 256 leaf0038 leaf0039
theorem node00_0019Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0019 := ReverseTree.node leaf0038Reverse leaf0039Reverse
theorem node00_0019Scan : node00_0019.scanTree (State.two 10000028303828652899 10000028304170368328)=some (State.two 10000029800022201000 10000029800261946384) := scan_node leaf0038Scan leaf0039Scan
theorem node00_0019Size : node00_0019.size=512 := by
  change leaf0038.size+leaf0039.size=512
  rw [leaf0038Size,leaf0039Size]

def node00_0020 : RankTree := .node 256 leaf0040 leaf0041
theorem node00_0020Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0020 := ReverseTree.node leaf0040Reverse leaf0041Reverse
theorem node00_0020Scan : node00_0020.scanTree (State.two 10000029800022201000 10000029800261946384)=some (State.two 10000031309450208968 10000031311832977321) := scan_node leaf0040Scan leaf0041Scan
theorem node00_0020Size : node00_0020.size=512 := by
  change leaf0040.size+leaf0041.size=512
  rw [leaf0040Size,leaf0041Size]

def node00_0021 : RankTree := .node 256 leaf0042 leaf0043
theorem node00_0021Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0021 := ReverseTree.node leaf0042Reverse leaf0043Reverse
theorem node00_0021Scan : node00_0021.scanTree (State.two 10000031309450208968 10000031311832977321)=some (State.two 10000032781533334400 10000032782859036603) := scan_node leaf0042Scan leaf0043Scan
theorem node00_0021Size : node00_0021.size=512 := by
  change leaf0042.size+leaf0043.size=512
  rw [leaf0042Size,leaf0043Size]

def node00_0022 : RankTree := .node 256 leaf0044 leaf0045
theorem node00_0022Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0022 := ReverseTree.node leaf0044Reverse leaf0045Reverse
theorem node00_0022Scan : node00_0022.scanTree (State.two 10000032781533334400 10000032782859036603)=some (State.two 10000034278953352200 10000034284378852561) := scan_node leaf0044Scan leaf0045Scan
theorem node00_0022Size : node00_0022.size=512 := by
  change leaf0044.size+leaf0045.size=512
  rw [leaf0044Size,leaf0045Size]

def node00_0023 : RankTree := .node 256 leaf0046 leaf0047
theorem node00_0023Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0023 := ReverseTree.node leaf0046Reverse leaf0047Reverse
theorem node00_0023Scan : node00_0023.scanTree (State.two 10000034278953352200 10000034284378852561)=some (State.two 10000035776976522489 10000035781593664968) := scan_node leaf0046Scan leaf0047Scan
theorem node00_0023Size : node00_0023.size=512 := by
  change leaf0046.size+leaf0047.size=512
  rw [leaf0046Size,leaf0047Size]

def node00_0024 : RankTree := .node 256 leaf0048 leaf0049
theorem node00_0024Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0024 := ReverseTree.node leaf0048Reverse leaf0049Reverse
theorem node00_0024Scan : node00_0024.scanTree (State.two 10000035776976522489 10000035781593664968)=some (State.two 10000037290916142036 10000037294872572249) := scan_node leaf0048Scan leaf0049Scan
theorem node00_0024Size : node00_0024.size=512 := by
  change leaf0048.size+leaf0049.size=512
  rw [leaf0048Size,leaf0049Size]

def node00_0025 : RankTree := .node 256 leaf0050 leaf0051
theorem node00_0025Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0025 := ReverseTree.node leaf0050Reverse leaf0051Reverse
theorem node00_0025Scan : node00_0025.scanTree (State.two 10000037290916142036 10000037294872572249)=some (State.two 10000038781145899264 10000038786639265125) := scan_node leaf0050Scan leaf0051Scan
theorem node00_0025Size : node00_0025.size=512 := by
  change leaf0050.size+leaf0051.size=512
  rw [leaf0050Size,leaf0051Size]

def node00_0026 : RankTree := .node 256 leaf0052 leaf0053
theorem node00_0026Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0026 := ReverseTree.node leaf0052Reverse leaf0053Reverse
theorem node00_0026Scan : node00_0026.scanTree (State.two 10000038781145899264 10000038786639265125)=some (State.two 10000040253738120968 10000040254770200625) := scan_node leaf0052Scan leaf0053Scan
theorem node00_0026Size : node00_0026.size=512 := by
  change leaf0052.size+leaf0053.size=512
  rw [leaf0052Size,leaf0053Size]

def node00_0027 : RankTree := .node 256 leaf0054 leaf0055
theorem node00_0027Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0027 := ReverseTree.node leaf0054Reverse leaf0055Reverse
theorem node00_0027Scan : node00_0027.scanTree (State.two 10000040253738120968 10000040254770200625)=some (State.two 10000041760017453169 10000041761157129792) := scan_node leaf0054Scan leaf0055Scan
theorem node00_0027Size : node00_0027.size=512 := by
  change leaf0054.size+leaf0055.size=512
  rw [leaf0054Size,leaf0055Size]

def node00_0028 : RankTree := .node 256 leaf0056 leaf0057
theorem node00_0028Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0028 := ReverseTree.node leaf0056Reverse leaf0057Reverse
theorem node00_0028Scan : node00_0028.scanTree (State.two 10000041760017453169 10000041761157129792)=some (State.two 10000043258940250000 10000043259019757192) := scan_node leaf0056Scan leaf0057Scan
theorem node00_0028Size : node00_0028.size=512 := by
  change leaf0056.size+leaf0057.size=512
  rw [leaf0056Size,leaf0057Size]

def node00_0029 : RankTree := .node 256 leaf0058 leaf0059
theorem node00_0029Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0029 := ReverseTree.node leaf0058Reverse leaf0059Reverse
theorem node00_0029Scan : node00_0029.scanTree (State.two 10000043258940250000 10000043259019757192)=some (State.two 10000044761660744648 10000044764187728644) := scan_node leaf0058Scan leaf0059Scan
theorem node00_0029Size : node00_0029.size=512 := by
  change leaf0058.size+leaf0059.size=512
  rw [leaf0058Size,leaf0059Size]

def node00_0030 : RankTree := .node 256 leaf0060 leaf0061
theorem node00_0030Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0030 := ReverseTree.node leaf0060Reverse leaf0061Reverse
theorem node00_0030Scan : node00_0030.scanTree (State.two 10000044761660744648 10000044764187728644)=some (State.two 10000046256860575683 10000046263110750625) := scan_node leaf0060Scan leaf0061Scan
theorem node00_0030Size : node00_0030.size=512 := by
  change leaf0060.size+leaf0061.size=512
  rw [leaf0060Size,leaf0061Size]

def node00_0031 : RankTree := .node 256 leaf0062 leaf0063
theorem node00_0031Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0031 := ReverseTree.node leaf0062Reverse leaf0063Reverse
theorem node00_0031Scan : node00_0031.scanTree (State.two 10000046256860575683 10000046263110750625)=some (State.two 10000047755918246697 10000047762033884944) := scan_node leaf0062Scan leaf0063Scan
theorem node00_0031Size : node00_0031.size=512 := by
  change leaf0062.size+leaf0063.size=512
  rw [leaf0062Size,leaf0063Size]

def node00_0032 : RankTree := .node 256 leaf0064 leaf0065
theorem node00_0032Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0032 := ReverseTree.node leaf0064Reverse leaf0065Reverse
theorem node00_0032Scan : node00_0032.scanTree (State.two 10000047755918246697 10000047762033884944)=some (State.two 10000049273606273401 10000049279930844304) := scan_node leaf0064Scan leaf0065Scan
theorem node00_0032Size : node00_0032.size=512 := by
  change leaf0064.size+leaf0065.size=512
  rw [leaf0064Size,leaf0065Size]

def node00_0033 : RankTree := .node 256 leaf0066 leaf0067
theorem node00_0033Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0033 := ReverseTree.node leaf0066Reverse leaf0067Reverse
theorem node00_0033Scan : node00_0033.scanTree (State.two 10000049273606273401 10000049279930844304)=some (State.two 10000050759880490596 10000050762993581007) := scan_node leaf0066Scan leaf0067Scan
theorem node00_0033Size : node00_0033.size=512 := by
  change leaf0066.size+leaf0067.size=512
  rw [leaf0066Size,leaf0067Size]

def node00_0034 : RankTree := .node 256 leaf0068 leaf0069
theorem node00_0034Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0034 := ReverseTree.node leaf0068Reverse leaf0069Reverse
theorem node00_0034Scan : node00_0034.scanTree (State.two 10000050759880490596 10000050762993581007)=some (State.two 10000052256978784800 10000052258803961929) := scan_node leaf0068Scan leaf0069Scan
theorem node00_0034Size : node00_0034.size=512 := by
  change leaf0068.size+leaf0069.size=512
  rw [leaf0068Size,leaf0069Size]

def node00_0035 : RankTree := .node 256 leaf0070 leaf0071
theorem node00_0035Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0035 := ReverseTree.node leaf0070Reverse leaf0071Reverse
theorem node00_0035Scan : node00_0035.scanTree (State.two 10000052256978784800 10000052258803961929)=some (State.two 10000053741731856392 10000053744588000000) := scan_node leaf0070Scan leaf0071Scan
theorem node00_0035Size : node00_0035.size=512 := by
  change leaf0070.size+leaf0071.size=512
  rw [leaf0070Size,leaf0071Size]

def node00_0036 : RankTree := .node 256 leaf0072 leaf0073
theorem node00_0036Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0036 := ReverseTree.node leaf0072Reverse leaf0073Reverse
theorem node00_0036Scan : node00_0036.scanTree (State.two 10000053741731856392 10000053744588000000)=some (State.two 10000055226485038208 10000055228578830000) := scan_node leaf0072Scan leaf0073Scan
theorem node00_0036Size : node00_0036.size=512 := by
  change leaf0072.size+leaf0073.size=512
  rw [leaf0072Size,leaf0073Size]

def node00_0037 : RankTree := .node 256 leaf0074 leaf0075
theorem node00_0037Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0037 := ReverseTree.node leaf0074Reverse leaf0075Reverse
theorem node00_0037Scan : node00_0037.scanTree (State.two 10000055226485038208 10000055228578830000)=some (State.two 10000056729126924800 10000056730276756900) := scan_node leaf0074Scan leaf0075Scan
theorem node00_0037Size : node00_0037.size=512 := by
  change leaf0074.size+leaf0075.size=512
  rw [leaf0074Size,leaf0075Size]

def node00_0038 : RankTree := .node 256 leaf0076 leaf0077
theorem node00_0038Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0038 := ReverseTree.node leaf0076Reverse leaf0077Reverse
theorem node00_0038Scan : node00_0038.scanTree (State.two 10000056729126924800 10000056730276756900)=some (State.two 10000058225064075000 10000058229200675689) := scan_node leaf0076Scan leaf0077Scan
theorem node00_0038Size : node00_0038.size=512 := by
  change leaf0076.size+leaf0077.size=512
  rw [leaf0076Size,leaf0077Size]

def node00_0039 : RankTree := .node 256 leaf0078 leaf0079
theorem node00_0039Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0039 := ReverseTree.node leaf0078Reverse leaf0079Reverse
theorem node00_0039Scan : node00_0039.scanTree (State.two 10000058225064075000 10000058229200675689)=some (State.two 10000059709150984201 10000059714113371056) := scan_node leaf0078Scan leaf0079Scan
theorem node00_0039Size : node00_0039.size=512 := by
  change leaf0078.size+leaf0079.size=512
  rw [leaf0078Size,leaf0079Size]

def node00_0040 : RankTree := .node 256 leaf0080 leaf0081
theorem node00_0040Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0040 := ReverseTree.node leaf0080Reverse leaf0081Reverse
theorem node00_0040Scan : node00_0040.scanTree (State.two 10000059709150984201 10000059714113371056)=some (State.two 10000061157478528900 10000061162363611872) := scan_node leaf0080Scan leaf0081Scan
theorem node00_0040Size : node00_0040.size=512 := by
  change leaf0080.size+leaf0081.size=512
  rw [leaf0080Size,leaf0081Size]

def node00_0041 : RankTree := .node 256 leaf0082 leaf0083
theorem node00_0041Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0041 := ReverseTree.node leaf0082Reverse leaf0083Reverse
theorem node00_0041Scan : node00_0041.scanTree (State.two 10000061157478528900 10000061162363611872)=some (State.two 10000062637429054096 10000062643605416263) := scan_node leaf0082Scan leaf0083Scan
theorem node00_0041Size : node00_0041.size=512 := by
  change leaf0082.size+leaf0083.size=512
  rw [leaf0082Size,leaf0083Size]

def node00_0042 : RankTree := .node 256 leaf0084 leaf0085
theorem node00_0042Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0042 := ReverseTree.node leaf0084Reverse leaf0085Reverse
theorem node00_0042Scan : node00_0042.scanTree (State.two 10000062637429054096 10000062643605416263)=some (State.two 10000064099229241472 10000064101127145125) := scan_node leaf0084Scan leaf0085Scan
theorem node00_0042Size : node00_0042.size=512 := by
  change leaf0084.size+leaf0085.size=512
  rw [leaf0084Size,leaf0085Size]

def node00_0043 : RankTree := .node 256 leaf0086 leaf0087
theorem node00_0043Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0043 := ReverseTree.node leaf0086Reverse leaf0087Reverse
theorem node00_0043Scan : node00_0043.scanTree (State.two 10000064099229241472 10000064101127145125)=some (State.two 10000065581554422744 10000065583983192200) := scan_node leaf0086Scan leaf0087Scan
theorem node00_0043Size : node00_0043.size=512 := by
  change leaf0086.size+leaf0087.size=512
  rw [leaf0086Size,leaf0087Size]

def node00_0044 : RankTree := .node 256 leaf0088 leaf0089
theorem node00_0044Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0044 := ReverseTree.node leaf0088Reverse leaf0089Reverse
theorem node00_0044Scan : node00_0044.scanTree (State.two 10000065581554422744 10000065583983192200)=some (State.two 10000067097751070384 10000067102468958852) := scan_node leaf0088Scan leaf0089Scan
theorem node00_0044Size : node00_0044.size=512 := by
  change leaf0088.size+leaf0089.size=512
  rw [leaf0088Size,leaf0089Size]

def node00_0045 : RankTree := .node 256 leaf0090 leaf0091
theorem node00_0045Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0045 := ReverseTree.node leaf0090Reverse leaf0091Reverse
theorem node00_0045Scan : node00_0045.scanTree (State.two 10000067097751070384 10000067102468958852)=some (State.two 10000068607157239808 10000068607828866064) := scan_node leaf0090Scan leaf0091Scan
theorem node00_0045Size : node00_0045.size=512 := by
  change leaf0090.size+leaf0091.size=512
  rw [leaf0090Size,leaf0091Size]

def node00_0046 : RankTree := .node 256 leaf0092 leaf0093
theorem node00_0046Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0046 := ReverseTree.node leaf0092Reverse leaf0093Reverse
theorem node00_0046Scan : node00_0046.scanTree (State.two 10000068607157239808 10000068607828866064)=some (State.two 10000070068806210121 10000070074022918688) := scan_node leaf0092Scan leaf0093Scan
theorem node00_0046Size : node00_0046.size=512 := by
  change leaf0092.size+leaf0093.size=512
  rw [leaf0092Size,leaf0093Size]

def node00_0047 : RankTree := .node 256 leaf0094 leaf0095
theorem node00_0047Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0047 := ReverseTree.node leaf0094Reverse leaf0095Reverse
theorem node00_0047Scan : node00_0047.scanTree (State.two 10000070068806210121 10000070074022918688)=some (State.two 10000071540888705152 10000071542432816784) := scan_node leaf0094Scan leaf0095Scan
theorem node00_0047Size : node00_0047.size=512 := by
  change leaf0094.size+leaf0095.size=512
  rw [leaf0094Size,leaf0095Size]

def node00_0048 : RankTree := .node 256 leaf0096 leaf0097
theorem node00_0048Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0048 := ReverseTree.node leaf0096Reverse leaf0097Reverse
theorem node00_0048Scan : node00_0048.scanTree (State.two 10000071540888705152 10000071542432816784)=some (State.two 10000073022384110436 10000073025643208328) := scan_node leaf0096Scan leaf0097Scan
theorem node00_0048Size : node00_0048.size=512 := by
  change leaf0096.size+leaf0097.size=512
  rw [leaf0096Size,leaf0097Size]

def node00_0049 : RankTree := .node 256 leaf0098 leaf0099
theorem node00_0049Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0049 := ReverseTree.node leaf0098Reverse leaf0099Reverse
theorem node00_0049Scan : node00_0049.scanTree (State.two 10000073022384110436 10000073025643208328)=some (State.two 10000074504939303384 10000074508660092481) := scan_node leaf0098Scan leaf0099Scan
theorem node00_0049Size : node00_0049.size=512 := by
  change leaf0098.size+leaf0099.size=512
  rw [leaf0098Size,leaf0099Size]

def node00_0050 : RankTree := .node 256 leaf0100 leaf0101
theorem node00_0050Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0050 := ReverseTree.node leaf0100Reverse leaf0101Reverse
theorem node00_0050Scan : node00_0050.scanTree (State.two 10000074504939303384 10000074508660092481)=some (State.two 10000076000144400000 10000076001260764329) := scan_node leaf0100Scan leaf0101Scan
theorem node00_0050Size : node00_0050.size=512 := by
  change leaf0100.size+leaf0101.size=512
  rw [leaf0100Size,leaf0101Size]

def node00_0051 : RankTree := .node 256 leaf0102 leaf0103
theorem node00_0051Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0051 := ReverseTree.node leaf0102Reverse leaf0103Reverse
theorem node00_0051Scan : node00_0051.scanTree (State.two 10000076000144400000 10000076001260764329)=some (State.two 10000077519472813948 10000077525077816293) := scan_node leaf0102Scan leaf0103Scan
theorem node00_0051Size : node00_0051.size=512 := by
  change leaf0102.size+leaf0103.size=512
  rw [leaf0102Size,leaf0103Size]

def node00_0052 : RankTree := .node 256 leaf0104 leaf0105
theorem node00_0052Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0052 := ReverseTree.node leaf0104Reverse leaf0105Reverse
theorem node00_0052Scan : node00_0052.scanTree (State.two 10000077519472813948 10000077525077816293)=some (State.two 10000079021726583552 10000079024409924025) := scan_node leaf0104Scan leaf0105Scan
theorem node00_0052Size : node00_0052.size=512 := by
  change leaf0104.size+leaf0105.size=512
  rw [leaf0104Size,leaf0105Size]

def node00_0053 : RankTree := .node 256 leaf0106 leaf0107
theorem node00_0053Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0053 := ReverseTree.node leaf0106Reverse leaf0107Reverse
theorem node00_0053Scan : node00_0053.scanTree (State.two 10000079021726583552 10000079024409924025)=some (State.two 10000080517010932881 10000080520971840800) := scan_node leaf0106Scan leaf0107Scan
theorem node00_0053Size : node00_0053.size=512 := by
  change leaf0106.size+leaf0107.size=512
  rw [leaf0106Size,leaf0107Size]

def node00_0054 : RankTree := .node 256 leaf0108 leaf0109
theorem node00_0054Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0054 := ReverseTree.node leaf0108Reverse leaf0109Reverse
theorem node00_0054Scan : node00_0054.scanTree (State.two 10000080517010932881 10000080520971840800)=some (State.two 10000081990638309376 10000081990994048000) := scan_node leaf0108Scan leaf0109Scan
theorem node00_0054Size : node00_0054.size=512 := by
  change leaf0108.size+leaf0109.size=512
  rw [leaf0108Size,leaf0109Size]

def node00_0055 : RankTree := .node 256 leaf0110 leaf0111
theorem node00_0055Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0055 := ReverseTree.node leaf0110Reverse leaf0111Reverse
theorem node00_0055Scan : node00_0055.scanTree (State.two 10000081990638309376 10000081990994048000)=some (State.two 10000083458297320587 10000083464265794449) := scan_node leaf0110Scan leaf0111Scan
theorem node00_0055Size : node00_0055.size=512 := by
  change leaf0110.size+leaf0111.size=512
  rw [leaf0110Size,leaf0111Size]

def node00_0056 : RankTree := .node 256 leaf0112 leaf0113
theorem node00_0056Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0056 := ReverseTree.node leaf0112Reverse leaf0113Reverse
theorem node00_0056Scan : node00_0056.scanTree (State.two 10000083458297320587 10000083464265794449)=some (State.two 10000084918919641569 10000084921571821568) := scan_node leaf0112Scan leaf0113Scan
theorem node00_0056Size : node00_0056.size=512 := by
  change leaf0112.size+leaf0113.size=512
  rw [leaf0112Size,leaf0113Size]

def node00_0057 : RankTree := .node 256 leaf0114 leaf0115
theorem node00_0057Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0057 := ReverseTree.node leaf0114Reverse leaf0115Reverse
theorem node00_0057Scan : node00_0057.scanTree (State.two 10000084918919641569 10000084921571821568)=some (State.two 10000086418482582253 10000086421571981532) := scan_node leaf0114Scan leaf0115Scan
theorem node00_0057Size : node00_0057.size=512 := by
  change leaf0114.size+leaf0115.size=512
  rw [leaf0114Size,leaf0115Size]

def node00_0058 : RankTree := .node 256 leaf0116 leaf0117
theorem node00_0058Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0058 := ReverseTree.node leaf0116Reverse leaf0117Reverse
theorem node00_0058Scan : node00_0058.scanTree (State.two 10000086418482582253 10000086421571981532)=some (State.two 10000087908971547272 10000087910447233600) := scan_node leaf0116Scan leaf0117Scan
theorem node00_0058Size : node00_0058.size=512 := by
  change leaf0116.size+leaf0117.size=512
  rw [leaf0116Size,leaf0117Size]

def node00_0059 : RankTree := .node 256 leaf0118 leaf0119
theorem node00_0059Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0059 := ReverseTree.node leaf0118Reverse leaf0119Reverse
theorem node00_0059Scan : node00_0059.scanTree (State.two 10000087908971547272 10000087910447233600)=some (State.two 10000089434671823601 10000089439453501587) := scan_node leaf0118Scan leaf0119Scan
theorem node00_0059Size : node00_0059.size=512 := by
  change leaf0118.size+leaf0119.size=512
  rw [leaf0118Size,leaf0119Size]

def node00_0060 : RankTree := .node 256 leaf0120 leaf0121
theorem node00_0060Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0060 := ReverseTree.node leaf0120Reverse leaf0121Reverse
theorem node00_0060Scan : node00_0060.scanTree (State.two 10000089434671823601 10000089439453501587)=some (State.two 10000090951174577763 10000090952571945681) := scan_node leaf0120Scan leaf0121Scan
theorem node00_0060Size : node00_0060.size=512 := by
  change leaf0120.size+leaf0121.size=512
  rw [leaf0120Size,leaf0121Size]

def node00_0061 : RankTree := .node 256 leaf0122 leaf0123
theorem node00_0061Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0061 := ReverseTree.node leaf0122Reverse leaf0123Reverse
theorem node00_0061Scan : node00_0061.scanTree (State.two 10000090951174577763 10000090952571945681)=some (State.two 10000092415804198400 10000092416904912200) := scan_node leaf0122Scan leaf0123Scan
theorem node00_0061Size : node00_0061.size=512 := by
  change leaf0122.size+leaf0123.size=512
  rw [leaf0122Size,leaf0123Size]

def node00_0062 : RankTree := .node 256 leaf0124 leaf0125
theorem node00_0062Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0062 := ReverseTree.node leaf0124Reverse leaf0125Reverse
theorem node00_0062Scan : node00_0062.scanTree (State.two 10000092415804198400 10000092416904912200)=some (State.two 10000093908890057283 10000093912477515081) := scan_node leaf0124Scan leaf0125Scan
theorem node00_0062Size : node00_0062.size=512 := by
  change leaf0124.size+leaf0125.size=512
  rw [leaf0124Size,leaf0125Size]

def node00_0063 : RankTree := .node 256 leaf0126 leaf0127
theorem node00_0063Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0063 := ReverseTree.node leaf0126Reverse leaf0127Reverse
theorem node00_0063Scan : node00_0063.scanTree (State.two 10000093908890057283 10000093912477515081)=some (State.two 10000095392430464049 10000095397522409144) := scan_node leaf0126Scan leaf0127Scan
theorem node00_0063Size : node00_0063.size=512 := by
  change leaf0126.size+leaf0127.size=512
  rw [leaf0126Size,leaf0127Size]

end Erdos938Finite.Data
