import Lean938Data.Leaves128
import Lean938Data.Leaves129
import Lean938Data.Leaves130
import Lean938Data.Leaves131
import Lean938Data.Leaves132
import Lean938Data.Leaves133
import Lean938Data.Leaves134
import Lean938Data.Leaves135
import Lean938Data.Leaves136
import Lean938Data.Leaves137
import Lean938Data.Leaves138
import Lean938Data.Leaves139
import Lean938Data.Leaves140
import Lean938Data.Leaves141
import Lean938Data.Leaves142
import Lean938Data.Leaves143

namespace Erdos938Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def node00_0512 : RankTree := .node 256 leaf1024 leaf1025
theorem node00_0512Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0512 := ReverseTree.node leaf1024Reverse leaf1025Reverse
theorem node00_0512Scan : node00_0512.scanTree (State.two 10000763108534100872 10000763108843203125)=some (State.two 10000764601691696704 10000764608016493809) := scan_node leaf1024Scan leaf1025Scan
theorem node00_0512Size : node00_0512.size=512 := by
  change leaf1024.size+leaf1025.size=512
  rw [leaf1024Size,leaf1025Size]

def node00_0513 : RankTree := .node 256 leaf1026 leaf1027
theorem node00_0513Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0513 := ReverseTree.node leaf1026Reverse leaf1027Reverse
theorem node00_0513Scan : node00_0513.scanTree (State.two 10000764601691696704 10000764608016493809)=some (State.two 10000766075369476225 10000766077509012300) := scan_node leaf1026Scan leaf1027Scan
theorem node00_0513Size : node00_0513.size=512 := by
  change leaf1026.size+leaf1027.size=512
  rw [leaf1026Size,leaf1027Size]

def node00_0514 : RankTree := .node 256 leaf1028 leaf1029
theorem node00_0514Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0514 := ReverseTree.node leaf1028Reverse leaf1029Reverse
theorem node00_0514Scan : node00_0514.scanTree (State.two 10000766075369476225 10000766077509012300)=some (State.two 10000767593320950625 10000767598730419232) := scan_node leaf1028Scan leaf1029Scan
theorem node00_0514Size : node00_0514.size=512 := by
  change leaf1028.size+leaf1029.size=512
  rw [leaf1028Size,leaf1029Size]

def node00_0515 : RankTree := .node 256 leaf1030 leaf1031
theorem node00_0515Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0515 := ReverseTree.node leaf1030Reverse leaf1031Reverse
theorem node00_0515Scan : node00_0515.scanTree (State.two 10000767593320950625 10000767598730419232)=some (State.two 10000769060674152049 10000769065647363200) := scan_node leaf1030Scan leaf1031Scan
theorem node00_0515Size : node00_0515.size=512 := by
  change leaf1030.size+leaf1031.size=512
  rw [leaf1030Size,leaf1031Size]

def node00_0516 : RankTree := .node 256 leaf1032 leaf1033
theorem node00_0516Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0516 := ReverseTree.node leaf1032Reverse leaf1033Reverse
theorem node00_0516Scan : node00_0516.scanTree (State.two 10000769060674152049 10000769065647363200)=some (State.two 10000770559651456036 10000770560588039652) := scan_node leaf1032Scan leaf1033Scan
theorem node00_0516Size : node00_0516.size=512 := by
  change leaf1032.size+leaf1033.size=512
  rw [leaf1032Size,leaf1033Size]

def node00_0517 : RankTree := .node 256 leaf1034 leaf1035
theorem node00_0517Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0517 := ReverseTree.node leaf1034Reverse leaf1035Reverse
theorem node00_0517Scan : node00_0517.scanTree (State.two 10000770559651456036 10000770560588039652)=some (State.two 10000772028509373144 10000772033329674529) := scan_node leaf1034Scan leaf1035Scan
theorem node00_0517Size : node00_0517.size=512 := by
  change leaf1034.size+leaf1035.size=512
  rw [leaf1034Size,leaf1035Size]

def node00_0518 : RankTree := .node 256 leaf1036 leaf1037
theorem node00_0518Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0518 := ReverseTree.node leaf1036Reverse leaf1037Reverse
theorem node00_0518Scan : node00_0518.scanTree (State.two 10000772028509373144 10000772033329674529)=some (State.two 10000773535023788272 10000773537777377523) := scan_node leaf1036Scan leaf1037Scan
theorem node00_0518Size : node00_0518.size=512 := by
  change leaf1036.size+leaf1037.size=512
  rw [leaf1036Size,leaf1037Size]

def node00_0519 : RankTree := .node 256 leaf1038 leaf1039
theorem node00_0519Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0519 := ReverseTree.node leaf1038Reverse leaf1039Reverse
theorem node00_0519Scan : node00_0519.scanTree (State.two 10000773535023788272 10000773537777377523)=some (State.two 10000775018635239601 10000775022762399752) := scan_node leaf1038Scan leaf1039Scan
theorem node00_0519Size : node00_0519.size=512 := by
  change leaf1038.size+leaf1039.size=512
  rw [leaf1038Size,leaf1039Size]

def node00_0520 : RankTree := .node 256 leaf1040 leaf1041
theorem node00_0520Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0520 := ReverseTree.node leaf1040Reverse leaf1041Reverse
theorem node00_0520Scan : node00_0520.scanTree (State.two 10000775018635239601 10000775022762399752)=some (State.two 10000776493517091776 10000776495593799243) := scan_node leaf1040Scan leaf1041Scan
theorem node00_0520Size : node00_0520.size=512 := by
  change leaf1040.size+leaf1041.size=512
  rw [leaf1040Size,leaf1041Size]

def node00_0521 : RankTree := .node 256 leaf1042 leaf1043
theorem node00_0521Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0521 := ReverseTree.node leaf1042Reverse leaf1043Reverse
theorem node00_0521Scan : node00_0521.scanTree (State.two 10000776493517091776 10000776495593799243)=some (State.two 10000777974486723872 10000777974502174128) := scan_node leaf1042Scan leaf1043Scan
theorem node00_0521Size : node00_0521.size=512 := by
  change leaf1042.size+leaf1043.size=512
  rw [leaf1042Size,leaf1043Size]

def node00_0522 : RankTree := .node 256 leaf1044 leaf1045
theorem node00_0522Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0522 := ReverseTree.node leaf1044Reverse leaf1045Reverse
theorem node00_0522Scan : node00_0522.scanTree (State.two 10000777974486723872 10000777974502174128)=some (State.two 10000779466124187000 10000779471295215409) := scan_node leaf1044Scan leaf1045Scan
theorem node00_0522Size : node00_0522.size=512 := by
  change leaf1044.size+leaf1045.size=512
  rw [leaf1044Size,leaf1045Size]

def node00_0523 : RankTree := .node 256 leaf1046 leaf1047
theorem node00_0523Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0523 := ReverseTree.node leaf1046Reverse leaf1047Reverse
theorem node00_0523Scan : node00_0523.scanTree (State.two 10000779466124187000 10000779471295215409)=some (State.two 10000780944974090496 10000780947121258368) := scan_node leaf1046Scan leaf1047Scan
theorem node00_0523Size : node00_0523.size=512 := by
  change leaf1046.size+leaf1047.size=512
  rw [leaf1046Size,leaf1047Size]

def node00_0524 : RankTree := .node 256 leaf1048 leaf1049
theorem node00_0524Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0524 := ReverseTree.node leaf1048Reverse leaf1049Reverse
theorem node00_0524Scan : node00_0524.scanTree (State.two 10000780944974090496 10000780947121258368)=some (State.two 10000782439961940000 10000782443952285129) := scan_node leaf1048Scan leaf1049Scan
theorem node00_0524Size : node00_0524.size=512 := by
  change leaf1048.size+leaf1049.size=512
  rw [leaf1048Size,leaf1049Size]

def node00_0525 : RankTree := .node 256 leaf1050 leaf1051
theorem node00_0525Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0525 := ReverseTree.node leaf1050Reverse leaf1051Reverse
theorem node00_0525Scan : node00_0525.scanTree (State.two 10000782439961940000 10000782443952285129)=some (State.two 10000783931604413768 10000783936605788881) := scan_node leaf1050Scan leaf1051Scan
theorem node00_0525Size : node00_0525.size=512 := by
  change leaf1050.size+leaf1051.size=512
  rw [leaf1050Size,leaf1051Size]

def node00_0526 : RankTree := .node 256 leaf1052 leaf1053
theorem node00_0526Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0526 := ReverseTree.node leaf1052Reverse leaf1053Reverse
theorem node00_0526Scan : node00_0526.scanTree (State.two 10000783931604413768 10000783936605788881)=some (State.two 10000785436074050000 10000785441909011409) := scan_node leaf1052Scan leaf1053Scan
theorem node00_0526Size : node00_0526.size=512 := by
  change leaf1052.size+leaf1053.size=512
  rw [leaf1052Size,leaf1053Size]

def node00_0527 : RankTree := .node 256 leaf1054 leaf1055
theorem node00_0527Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0527 := ReverseTree.node leaf1054Reverse leaf1055Reverse
theorem node00_0527Scan : node00_0527.scanTree (State.two 10000785436074050000 10000785441909011409)=some (State.two 10000786925421087732 10000786927161414475) := scan_node leaf1054Scan leaf1055Scan
theorem node00_0527Size : node00_0527.size=512 := by
  change leaf1054.size+leaf1055.size=512
  rw [leaf1054Size,leaf1055Size]

def node00_0528 : RankTree := .node 256 leaf1056 leaf1057
theorem node00_0528Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0528 := ReverseTree.node leaf1056Reverse leaf1057Reverse
theorem node00_0528Scan : node00_0528.scanTree (State.two 10000786925421087732 10000786927161414475)=some (State.two 10000788427216577761 10000788433541382400) := scan_node leaf1056Scan leaf1057Scan
theorem node00_0528Size : node00_0528.size=512 := by
  change leaf1056.size+leaf1057.size=512
  rw [leaf1056Size,leaf1057Size]

def node00_0529 : RankTree := .node 256 leaf1058 leaf1059
theorem node00_0529Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0529 := ReverseTree.node leaf1058Reverse leaf1059Reverse
theorem node00_0529Scan : node00_0529.scanTree (State.two 10000788427216577761 10000788433541382400)=some (State.two 10000789934201260992 10000789937231715072) := scan_node leaf1058Scan leaf1059Scan
theorem node00_0529Size : node00_0529.size=512 := by
  change leaf1058.size+leaf1059.size=512
  rw [leaf1058Size,leaf1059Size]

def node00_0530 : RankTree := .node 256 leaf1060 leaf1061
theorem node00_0530Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0530 := ReverseTree.node leaf1060Reverse leaf1061Reverse
theorem node00_0530Scan : node00_0530.scanTree (State.two 10000789934201260992 10000789937231715072)=some (State.two 10000791399874978521 10000791406199784100) := scan_node leaf1060Scan leaf1061Scan
theorem node00_0530Size : node00_0530.size=512 := by
  change leaf1060.size+leaf1061.size=512
  rw [leaf1060Size,leaf1061Size]

def node00_0531 : RankTree := .node 256 leaf1062 leaf1063
theorem node00_0531Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0531 := ReverseTree.node leaf1062Reverse leaf1063Reverse
theorem node00_0531Scan : node00_0531.scanTree (State.two 10000791399874978521 10000791406199784100)=some (State.two 10000792872581575400 10000792873554732484) := scan_node leaf1062Scan leaf1063Scan
theorem node00_0531Size : node00_0531.size=512 := by
  change leaf1062.size+leaf1063.size=512
  rw [leaf1062Size,leaf1063Size]

def node00_0532 : RankTree := .node 256 leaf1064 leaf1065
theorem node00_0532Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0532 := ReverseTree.node leaf1064Reverse leaf1065Reverse
theorem node00_0532Scan : node00_0532.scanTree (State.two 10000792872581575400 10000792873554732484)=some (State.two 10000794385408895068 10000794391508240644) := scan_node leaf1064Scan leaf1065Scan
theorem node00_0532Size : node00_0532.size=512 := by
  change leaf1064.size+leaf1065.size=512
  rw [leaf1064Size,leaf1065Size]

def node00_0533 : RankTree := .node 256 leaf1066 leaf1067
theorem node00_0533Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0533 := ReverseTree.node leaf1066Reverse leaf1067Reverse
theorem node00_0533Scan : node00_0533.scanTree (State.two 10000794385408895068 10000794391508240644)=some (State.two 10000795881623627528 10000795884162636004) := scan_node leaf1066Scan leaf1067Scan
theorem node00_0533Size : node00_0533.size=512 := by
  change leaf1066.size+leaf1067.size=512
  rw [leaf1066Size,leaf1067Size]

def node00_0534 : RankTree := .node 256 leaf1068 leaf1069
theorem node00_0534Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0534 := ReverseTree.node leaf1068Reverse leaf1069Reverse
theorem node00_0534Scan : node00_0534.scanTree (State.two 10000795881623627528 10000795884162636004)=some (State.two 10000797364644315948 10000797366431902752) := scan_node leaf1068Scan leaf1069Scan
theorem node00_0534Size : node00_0534.size=512 := by
  change leaf1068.size+leaf1069.size=512
  rw [leaf1068Size,leaf1069Size]

def node00_0535 : RankTree := .node 256 leaf1070 leaf1071
theorem node00_0535Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0535 := ReverseTree.node leaf1070Reverse leaf1071Reverse
theorem node00_0535Scan : node00_0535.scanTree (State.two 10000797364644315948 10000797366431902752)=some (State.two 10000798844172529156 10000798844914969616) := scan_node leaf1070Scan leaf1071Scan
theorem node00_0535Size : node00_0535.size=512 := by
  change leaf1070.size+leaf1071.size=512
  rw [leaf1070Size,leaf1071Size]

def node00_0536 : RankTree := .node 256 leaf1072 leaf1073
theorem node00_0536Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0536 := ReverseTree.node leaf1072Reverse leaf1073Reverse
theorem node00_0536Scan : node00_0536.scanTree (State.two 10000798844172529156 10000798844914969616)=some (State.two 10000800359399645047 10000800362126490436) := scan_node leaf1072Scan leaf1073Scan
theorem node00_0536Size : node00_0536.size=512 := by
  change leaf1072.size+leaf1073.size=512
  rw [leaf1072Size,leaf1073Size]

def node00_0537 : RankTree := .node 256 leaf1074 leaf1075
theorem node00_0537Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0537 := ReverseTree.node leaf1074Reverse leaf1075Reverse
theorem node00_0537Scan : node00_0537.scanTree (State.two 10000800359399645047 10000800362126490436)=some (State.two 10000801867430949136 10000801873755758025) := scan_node leaf1074Scan leaf1075Scan
theorem node00_0537Size : node00_0537.size=512 := by
  change leaf1074.size+leaf1075.size=512
  rw [leaf1074Size,leaf1075Size]

def node00_0538 : RankTree := .node 256 leaf1076 leaf1077
theorem node00_0538Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0538 := ReverseTree.node leaf1076Reverse leaf1077Reverse
theorem node00_0538Scan : node00_0538.scanTree (State.two 10000801867430949136 10000801873755758025)=some (State.two 10000803369371148000 10000803370444690928) := scan_node leaf1076Scan leaf1077Scan
theorem node00_0538Size : node00_0538.size=512 := by
  change leaf1076.size+leaf1077.size=512
  rw [leaf1076Size,leaf1077Size]

def node00_0539 : RankTree := .node 256 leaf1078 leaf1079
theorem node00_0539Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0539 := ReverseTree.node leaf1078Reverse leaf1079Reverse
theorem node00_0539Scan : node00_0539.scanTree (State.two 10000803369371148000 10000803370444690928)=some (State.two 10000804846416157225 10000804852740967056) := scan_node leaf1078Scan leaf1079Scan
theorem node00_0539Size : node00_0539.size=512 := by
  change leaf1078.size+leaf1079.size=512
  rw [leaf1078Size,leaf1079Size]

def node00_0540 : RankTree := .node 256 leaf1080 leaf1081
theorem node00_0540Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0540 := ReverseTree.node leaf1080Reverse leaf1081Reverse
theorem node00_0540Scan : node00_0540.scanTree (State.two 10000804846416157225 10000804852740967056)=some (State.two 10000806313772091609 10000806320096901904) := scan_node leaf1080Scan leaf1081Scan
theorem node00_0540Size : node00_0540.size=512 := by
  change leaf1080.size+leaf1081.size=512
  rw [leaf1080Size,leaf1081Size]

def node00_0541 : RankTree := .node 256 leaf1082 leaf1083
theorem node00_0541Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0541 := ReverseTree.node leaf1082Reverse leaf1083Reverse
theorem node00_0541Scan : node00_0541.scanTree (State.two 10000806313772091609 10000806320096901904)=some (State.two 10000807806427376689 10000807812752187456) := scan_node leaf1082Scan leaf1083Scan
theorem node00_0541Size : node00_0541.size=512 := by
  change leaf1082.size+leaf1083.size=512
  rw [leaf1082Size,leaf1083Size]

def node00_0542 : RankTree := .node 256 leaf1084 leaf1085
theorem node00_0542Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0542 := ReverseTree.node leaf1084Reverse leaf1085Reverse
theorem node00_0542Scan : node00_0542.scanTree (State.two 10000807806427376689 10000807812752187456)=some (State.two 10000809261133905769 10000809261656087472) := scan_node leaf1084Scan leaf1085Scan
theorem node00_0542Size : node00_0542.size=512 := by
  change leaf1084.size+leaf1085.size=512
  rw [leaf1084Size,leaf1085Size]

def node00_0543 : RankTree := .node 256 leaf1086 leaf1087
theorem node00_0543Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0543 := ReverseTree.node leaf1086Reverse leaf1087Reverse
theorem node00_0543Scan : node00_0543.scanTree (State.two 10000809261133905769 10000809261656087472)=some (State.two 10000810783379146752 10000810784603462908) := scan_node leaf1086Scan leaf1087Scan
theorem node00_0543Size : node00_0543.size=512 := by
  change leaf1086.size+leaf1087.size=512
  rw [leaf1086Size,leaf1087Size]

def node00_0544 : RankTree := .node 256 leaf1088 leaf1089
theorem node00_0544Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0544 := ReverseTree.node leaf1088Reverse leaf1089Reverse
theorem node00_0544Scan : node00_0544.scanTree (State.two 10000810783379146752 10000810784603462908)=some (State.two 10000812286077798528 10000812290718712464) := scan_node leaf1088Scan leaf1089Scan
theorem node00_0544Size : node00_0544.size=512 := by
  change leaf1088.size+leaf1089.size=512
  rw [leaf1088Size,leaf1089Size]

def node00_0545 : RankTree := .node 256 leaf1090 leaf1091
theorem node00_0545Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0545 := ReverseTree.node leaf1090Reverse leaf1091Reverse
theorem node00_0545Scan : node00_0545.scanTree (State.two 10000812286077798528 10000812290718712464)=some (State.two 10000813783374443584 10000813788776563200) := scan_node leaf1090Scan leaf1091Scan
theorem node00_0545Size : node00_0545.size=512 := by
  change leaf1090.size+leaf1091.size=512
  rw [leaf1090Size,leaf1091Size]

def node00_0546 : RankTree := .node 256 leaf1092 leaf1093
theorem node00_0546Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0546 := ReverseTree.node leaf1092Reverse leaf1093Reverse
theorem node00_0546Scan : node00_0546.scanTree (State.two 10000813783374443584 10000813788776563200)=some (State.two 10000815269705472969 10000815273586167752) := scan_node leaf1092Scan leaf1093Scan
theorem node00_0546Size : node00_0546.size=512 := by
  change leaf1092.size+leaf1093.size=512
  rw [leaf1092Size,leaf1093Size]

def node00_0547 : RankTree := .node 256 leaf1094 leaf1095
theorem node00_0547Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0547 := ReverseTree.node leaf1094Reverse leaf1095Reverse
theorem node00_0547Scan : node00_0547.scanTree (State.two 10000815269705472969 10000815273586167752)=some (State.two 10000816758599110927 10000816762159146125) := scan_node leaf1094Scan leaf1095Scan
theorem node00_0547Size : node00_0547.size=512 := by
  change leaf1094.size+leaf1095.size=512
  rw [leaf1094Size,leaf1095Size]

def node00_0548 : RankTree := .node 256 leaf1096 leaf1097
theorem node00_0548Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0548 := ReverseTree.node leaf1096Reverse leaf1097Reverse
theorem node00_0548Scan : node00_0548.scanTree (State.two 10000816758599110927 10000816762159146125)=some (State.two 10000818247144082000 10000818248692677156) := scan_node leaf1096Scan leaf1097Scan
theorem node00_0548Size : node00_0548.size=512 := by
  change leaf1096.size+leaf1097.size=512
  rw [leaf1096Size,leaf1097Size]

def node00_0549 : RankTree := .node 256 leaf1098 leaf1099
theorem node00_0549Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0549 := ReverseTree.node leaf1098Reverse leaf1099Reverse
theorem node00_0549Scan : node00_0549.scanTree (State.two 10000818247144082000 10000818248692677156)=some (State.two 10000819781620677900 10000819781683473800) := scan_node leaf1098Scan leaf1099Scan
theorem node00_0549Size : node00_0549.size=512 := by
  change leaf1098.size+leaf1099.size=512
  rw [leaf1098Size,leaf1099Size]

def node00_0550 : RankTree := .node 256 leaf1100 leaf1101
theorem node00_0550Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0550 := ReverseTree.node leaf1100Reverse leaf1101Reverse
theorem node00_0550Scan : node00_0550.scanTree (State.two 10000819781620677900 10000819781683473800)=some (State.two 10000821240174519144 10000821240329955049) := scan_node leaf1100Scan leaf1101Scan
theorem node00_0550Size : node00_0550.size=512 := by
  change leaf1100.size+leaf1101.size=512
  rw [leaf1100Size,leaf1101Size]

def node00_0551 : RankTree := .node 256 leaf1102 leaf1103
theorem node00_0551Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0551 := ReverseTree.node leaf1102Reverse leaf1103Reverse
theorem node00_0551Scan : node00_0551.scanTree (State.two 10000821240174519144 10000821240329955049)=some (State.two 10000822745635985025 10000822751303682888) := scan_node leaf1102Scan leaf1103Scan
theorem node00_0551Size : node00_0551.size=512 := by
  change leaf1102.size+leaf1103.size=512
  rw [leaf1102Size,leaf1103Size]

def node00_0552 : RankTree := .node 256 leaf1104 leaf1105
theorem node00_0552Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0552 := ReverseTree.node leaf1104Reverse leaf1105Reverse
theorem node00_0552Scan : node00_0552.scanTree (State.two 10000822745635985025 10000822751303682888)=some (State.two 10000824206668416576 10000824212993232529) := scan_node leaf1104Scan leaf1105Scan
theorem node00_0552Size : node00_0552.size=512 := by
  change leaf1104.size+leaf1105.size=512
  rw [leaf1104Size,leaf1105Size]

def node00_0553 : RankTree := .node 256 leaf1106 leaf1107
theorem node00_0553Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0553 := ReverseTree.node leaf1106Reverse leaf1107Reverse
theorem node00_0553Scan : node00_0553.scanTree (State.two 10000824206668416576 10000824212993232529)=some (State.two 10000825718299486225 10000825720924332872) := scan_node leaf1106Scan leaf1107Scan
theorem node00_0553Size : node00_0553.size=512 := by
  change leaf1106.size+leaf1107.size=512
  rw [leaf1106Size,leaf1107Size]

def node00_0554 : RankTree := .node 256 leaf1108 leaf1109
theorem node00_0554Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0554 := ReverseTree.node leaf1108Reverse leaf1109Reverse
theorem node00_0554Scan : node00_0554.scanTree (State.two 10000825718299486225 10000825720924332872)=some (State.two 10000827204631402500 10000827205734823200) := scan_node leaf1108Scan leaf1109Scan
theorem node00_0554Size : node00_0554.size=512 := by
  change leaf1108.size+leaf1109.size=512
  rw [leaf1108Size,leaf1109Size]

def node00_0555 : RankTree := .node 256 leaf1110 leaf1111
theorem node00_0555Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0555 := ReverseTree.node leaf1110Reverse leaf1111Reverse
theorem node00_0555Scan : node00_0555.scanTree (State.two 10000827204631402500 10000827205734823200)=some (State.two 10000828684638611856 10000828684693275075) := scan_node leaf1110Scan leaf1111Scan
theorem node00_0555Size : node00_0555.size=512 := by
  change leaf1110.size+leaf1111.size=512
  rw [leaf1110Size,leaf1111Size]

def node00_0556 : RankTree := .node 256 leaf1112 leaf1113
theorem node00_0556Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0556 := ReverseTree.node leaf1112Reverse leaf1113Reverse
theorem node00_0556Scan : node00_0556.scanTree (State.two 10000828684638611856 10000828684693275075)=some (State.two 10000830158321112889 10000830163605508800) := scan_node leaf1112Scan leaf1113Scan
theorem node00_0556Size : node00_0556.size=512 := by
  change leaf1112.size+leaf1113.size=512
  rw [leaf1112Size,leaf1113Size]

def node00_0557 : RankTree := .node 256 leaf1114 leaf1115
theorem node00_0557Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0557 := ReverseTree.node leaf1114Reverse leaf1115Reverse
theorem node00_0557Scan : node00_0557.scanTree (State.two 10000830158321112889 10000830163605508800)=some (State.two 10000831650978177409 10000831657302995716) := scan_node leaf1114Scan leaf1115Scan
theorem node00_0557Size : node00_0557.size=512 := by
  change leaf1114.size+leaf1115.size=512
  rw [leaf1114Size,leaf1115Size]

def node00_0558 : RankTree := .node 256 leaf1116 leaf1117
theorem node00_0558Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0558 := ReverseTree.node leaf1116Reverse leaf1117Reverse
theorem node00_0558Scan : node00_0558.scanTree (State.two 10000831650978177409 10000831657302995716)=some (State.two 10000833162867175752 10000833164974595504) := scan_node leaf1116Scan leaf1117Scan
theorem node00_0558Size : node00_0558.size=512 := by
  change leaf1116.size+leaf1117.size=512
  rw [leaf1116Size,leaf1117Size]

def node00_0559 : RankTree := .node 256 leaf1118 leaf1119
theorem node00_0559Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0559 := ReverseTree.node leaf1118Reverse leaf1119Reverse
theorem node00_0559Scan : node00_0559.scanTree (State.two 10000833162867175752 10000833164974595504)=some (State.two 10000834656326771816 10000834658320935375) := scan_node leaf1118Scan leaf1119Scan
theorem node00_0559Size : node00_0559.size=512 := by
  change leaf1118.size+leaf1119.size=512
  rw [leaf1118Size,leaf1119Size]

def node00_0560 : RankTree := .node 256 leaf1120 leaf1121
theorem node00_0560Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0560 := ReverseTree.node leaf1120Reverse leaf1121Reverse
theorem node00_0560Scan : node00_0560.scanTree (State.two 10000834656326771816 10000834658320935375)=some (State.two 10000836144984991788 10000836146722701748) := scan_node leaf1120Scan leaf1121Scan
theorem node00_0560Size : node00_0560.size=512 := by
  change leaf1120.size+leaf1121.size=512
  rw [leaf1120Size,leaf1121Size]

def node00_0561 : RankTree := .node 256 leaf1122 leaf1123
theorem node00_0561Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0561 := ReverseTree.node leaf1122Reverse leaf1123Reverse
theorem node00_0561Scan : node00_0561.scanTree (State.two 10000836144984991788 10000836146722701748)=some (State.two 10000837640582010000 10000837646906830201) := scan_node leaf1122Scan leaf1123Scan
theorem node00_0561Size : node00_0561.size=512 := by
  change leaf1122.size+leaf1123.size=512
  rw [leaf1122Size,leaf1123Size]

def node00_0562 : RankTree := .node 256 leaf1124 leaf1125
theorem node00_0562Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0562 := ReverseTree.node leaf1124Reverse leaf1125Reverse
theorem node00_0562Scan : node00_0562.scanTree (State.two 10000837640582010000 10000837646906830201)=some (State.two 10000839137890596872 10000839139564453569) := scan_node leaf1124Scan leaf1125Scan
theorem node00_0562Size : node00_0562.size=512 := by
  change leaf1124.size+leaf1125.size=512
  rw [leaf1124Size,leaf1125Size]

def node00_0563 : RankTree := .node 256 leaf1126 leaf1127
theorem node00_0563Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0563 := ReverseTree.node leaf1126Reverse leaf1127Reverse
theorem node00_0563Scan : node00_0563.scanTree (State.two 10000839137890596872 10000839139564453569)=some (State.two 10000840629555984600 10000840632222188329) := scan_node leaf1126Scan leaf1127Scan
theorem node00_0563Size : node00_0563.size=512 := by
  change leaf1126.size+leaf1127.size=512
  rw [leaf1126Size,leaf1127Size]

def node00_0564 : RankTree := .node 256 leaf1128 leaf1129
theorem node00_0564Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0564 := ReverseTree.node leaf1128Reverse leaf1129Reverse
theorem node00_0564Scan : node00_0564.scanTree (State.two 10000840629555984600 10000840632222188329)=some (State.two 10000842143854499344 10000842148345360500) := scan_node leaf1128Scan leaf1129Scan
theorem node00_0564Size : node00_0564.size=512 := by
  change leaf1128.size+leaf1129.size=512
  rw [leaf1128Size,leaf1129Size]

def node00_0565 : RankTree := .node 256 leaf1130 leaf1131
theorem node00_0565Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0565 := ReverseTree.node leaf1130Reverse leaf1131Reverse
theorem node00_0565Scan : node00_0565.scanTree (State.two 10000842143854499344 10000842148345360500)=some (State.two 10000843617791524000 10000843623862814116) := scan_node leaf1130Scan leaf1131Scan
theorem node00_0565Size : node00_0565.size=512 := by
  change leaf1130.size+leaf1131.size=512
  rw [leaf1130Size,leaf1131Size]

def node00_0566 : RankTree := .node 256 leaf1132 leaf1133
theorem node00_0566Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0566 := ReverseTree.node leaf1132Reverse leaf1133Reverse
theorem node00_0566Scan : node00_0566.scanTree (State.two 10000843617791524000 10000843623862814116)=some (State.two 10000845116520883524 10000845117057570075) := scan_node leaf1132Scan leaf1133Scan
theorem node00_0566Size : node00_0566.size=512 := by
  change leaf1132.size+leaf1133.size=512
  rw [leaf1132Size,leaf1133Size]

def node00_0567 : RankTree := .node 256 leaf1134 leaf1135
theorem node00_0567Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0567 := ReverseTree.node leaf1134Reverse leaf1135Reverse
theorem node00_0567Scan : node00_0567.scanTree (State.two 10000845116520883524 10000845117057570075)=some (State.two 10000846595971018800 10000846596529418256) := scan_node leaf1134Scan leaf1135Scan
theorem node00_0567Size : node00_0567.size=512 := by
  change leaf1134.size+leaf1135.size=512
  rw [leaf1134Size,leaf1135Size]

def node00_0568 : RankTree := .node 256 leaf1136 leaf1137
theorem node00_0568Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0568 := ReverseTree.node leaf1136Reverse leaf1137Reverse
theorem node00_0568Scan : node00_0568.scanTree (State.two 10000846595971018800 10000846596529418256)=some (State.two 10000848076538062500 10000848082539772872) := scan_node leaf1136Scan leaf1137Scan
theorem node00_0568Size : node00_0568.size=512 := by
  change leaf1136.size+leaf1137.size=512
  rw [leaf1136Size,leaf1137Size]

def node00_0569 : RankTree := .node 256 leaf1138 leaf1139
theorem node00_0569Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0569 := ReverseTree.node leaf1138Reverse leaf1139Reverse
theorem node00_0569Scan : node00_0569.scanTree (State.two 10000848076538062500 10000848082539772872)=some (State.two 10000849600820584081 10000849602944504101) := scan_node leaf1138Scan leaf1139Scan
theorem node00_0569Size : node00_0569.size=512 := by
  change leaf1138.size+leaf1139.size=512
  rw [leaf1138Size,leaf1139Size]

def node00_0570 : RankTree := .node 256 leaf1140 leaf1141
theorem node00_0570Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0570 := ReverseTree.node leaf1140Reverse leaf1141Reverse
theorem node00_0570Scan : node00_0570.scanTree (State.two 10000849600820584081 10000849602944504101)=some (State.two 10000851065576772912 10000851068179801729) := scan_node leaf1140Scan leaf1141Scan
theorem node00_0570Size : node00_0570.size=512 := by
  change leaf1140.size+leaf1141.size=512
  rw [leaf1140Size,leaf1141Size]

def node00_0571 : RankTree := .node 256 leaf1142 leaf1143
theorem node00_0571Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0571 := ReverseTree.node leaf1142Reverse leaf1143Reverse
theorem node00_0571Scan : node00_0571.scanTree (State.two 10000851065576772912 10000851068179801729)=some (State.two 10000852547778904064 10000852548188776849) := scan_node leaf1142Scan leaf1143Scan
theorem node00_0571Size : node00_0571.size=512 := by
  change leaf1142.size+leaf1143.size=512
  rw [leaf1142Size,leaf1143Size]

def node00_0572 : RankTree := .node 256 leaf1144 leaf1145
theorem node00_0572Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0572 := ReverseTree.node leaf1144Reverse leaf1145Reverse
theorem node00_0572Scan : node00_0572.scanTree (State.two 10000852547778904064 10000852548188776849)=some (State.two 10000854039678343200 10000854040847512249) := scan_node leaf1144Scan leaf1145Scan
theorem node00_0572Size : node00_0572.size=512 := by
  change leaf1144.size+leaf1145.size=512
  rw [leaf1144Size,leaf1145Size]

def node00_0573 : RankTree := .node 256 leaf1146 leaf1147
theorem node00_0573Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0573 := ReverseTree.node leaf1146Reverse leaf1147Reverse
theorem node00_0573Scan : node00_0573.scanTree (State.two 10000854039678343200 10000854040847512249)=some (State.two 10000855533506359041 10000855535183525808) := scan_node leaf1146Scan leaf1147Scan
theorem node00_0573Size : node00_0573.size=512 := by
  change leaf1146.size+leaf1147.size=512
  rw [leaf1146Size,leaf1147Size]

def node00_0574 : RankTree := .node 256 leaf1148 leaf1149
theorem node00_0574Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0574 := ReverseTree.node leaf1148Reverse leaf1149Reverse
theorem node00_0574Scan : node00_0574.scanTree (State.two 10000855533506359041 10000855535183525808)=some (State.two 10000857048130548864 10000857048998289356) := scan_node leaf1148Scan leaf1149Scan
theorem node00_0574Size : node00_0574.size=512 := by
  change leaf1148.size+leaf1149.size=512
  rw [leaf1148Size,leaf1149Size]

def node00_0575 : RankTree := .node 256 leaf1150 leaf1151
theorem node00_0575Reverse : ReverseTree 10000000000000000001 10001000000000000000 node00_0575 := ReverseTree.node leaf1150Reverse leaf1151Reverse
theorem node00_0575Scan : node00_0575.scanTree (State.two 10000857048130548864 10000857048998289356)=some (State.two 10000858529895074888 10000858531474040409) := scan_node leaf1150Scan leaf1151Scan
theorem node00_0575Size : node00_0575.size=512 := by
  change leaf1150.size+leaf1151.size=512
  rw [leaf1150Size,leaf1151Size]

end Erdos938Finite.Data
