import UlamSixSemSample
import UlamSixRootInfo0
import UlamSixRootInfo1
import UlamSixRootInfo2
import UlamSixRootInfo3
import UlamSixRootInfo4
import UlamSixRootInfo5
import UlamSixRootInfo6
import UlamSixAdj0
import UlamSixAdj1
import UlamSixAdj2
import UlamSixAdj3
import UlamSixAdj4
import UlamSixAdj5
import UlamSixAdj6
import UlamSixAdj7
import UlamSixAdj8
import UlamSixAdj9
import UlamSixAdj10
import UlamSixAdj11
import UlamSixAdj12
import UlamSixAdj13
import UlamSixAdj14
import UlamSixAdj15
import UlamSixAdj16
import UlamSixAdj17
import UlamSixAdj18
import UlamSixAdj19
import UlamSixAdj20
import UlamSixAdj21
import UlamSixAdj22
import UlamSixAdj23
import UlamSixAdj24
import UlamSixAdj25
namespace UlamSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem root_info_checked (q : Fin 72) : rootInfoGroup q = true := by
  fin_cases q
  · exact rootInfo0
  · exact rootInfo1
  · exact rootInfo2
  · exact rootInfo3
  · exact rootInfo4
  · exact rootInfo5
  · exact rootInfo6
  · exact rootInfo7
  · exact rootInfo8
  · exact rootInfo9
  · exact rootInfo10
  · exact rootInfo11
  · exact rootInfo12
  · exact rootInfo13
  · exact rootInfo14
  · exact rootInfo15
  · exact rootInfo16
  · exact rootInfo17
  · exact rootInfo18
  · exact rootInfo19
  · exact rootInfo20
  · exact rootInfo21
  · exact rootInfo22
  · exact rootInfo23
  · exact rootInfo24
  · exact rootInfo25
  · exact rootInfo26
  · exact rootInfo27
  · exact rootInfo28
  · exact rootInfo29
  · exact rootInfo30
  · exact rootInfo31
  · exact rootInfo32
  · exact rootInfo33
  · exact rootInfo34
  · exact rootInfo35
  · exact rootInfo36
  · exact rootInfo37
  · exact rootInfo38
  · exact rootInfo39
  · exact rootInfo40
  · exact rootInfo41
  · exact rootInfo42
  · exact rootInfo43
  · exact rootInfo44
  · exact rootInfo45
  · exact rootInfo46
  · exact rootInfo47
  · exact rootInfo48
  · exact rootInfo49
  · exact rootInfo50
  · exact rootInfo51
  · exact rootInfo52
  · exact rootInfo53
  · exact rootInfo54
  · exact rootInfo55
  · exact rootInfo56
  · exact rootInfo57
  · exact rootInfo58
  · exact rootInfo59
  · exact rootInfo60
  · exact rootInfo61
  · exact rootInfo62
  · exact rootInfo63
  · exact rootInfo64
  · exact rootInfo65
  · exact rootInfo66
  · exact rootInfo67
  · exact rootInfo68
  · exact rootInfo69
  · exact rootInfo70
  · exact rootInfo71
theorem root_info_verified (a : Global) : rootInfo a = true := root_info_all root_info_checked a
theorem root_exact (a : Global) : a ∈ rootVertices ↔ Near4 (allPerms 0) (allPerms a) :=
  root_membership a (root_info_verified a)
theorem radius_exact (a : Global) : a ∈ radiusCenters ↔ Near5 (allPerms 0) (allPerms a) :=
  radius_membership a (root_info_verified a)
theorem rootP_exact (a : Global) : a ∈ rootP ↔ a ≠ 0 ∧ a ∈ rootVertices :=
  rootP_membership a (root_info_verified a)
theorem adjacency_checked (i : RootIndex) : adjRowOK i = true := by
  fin_cases i
  · exact adjRow0
  · exact adjRow1
  · exact adjRow2
  · exact adjRow3
  · exact adjRow4
  · exact adjRow5
  · exact adjRow6
  · exact adjRow7
  · exact adjRow8
  · exact adjRow9
  · exact adjRow10
  · exact adjRow11
  · exact adjRow12
  · exact adjRow13
  · exact adjRow14
  · exact adjRow15
  · exact adjRow16
  · exact adjRow17
  · exact adjRow18
  · exact adjRow19
  · exact adjRow20
  · exact adjRow21
  · exact adjRow22
  · exact adjRow23
  · exact adjRow24
  · exact adjRow25
  · exact adjRow26
  · exact adjRow27
  · exact adjRow28
  · exact adjRow29
  · exact adjRow30
  · exact adjRow31
  · exact adjRow32
  · exact adjRow33
  · exact adjRow34
  · exact adjRow35
  · exact adjRow36
  · exact adjRow37
  · exact adjRow38
  · exact adjRow39
  · exact adjRow40
  · exact adjRow41
  · exact adjRow42
  · exact adjRow43
  · exact adjRow44
  · exact adjRow45
  · exact adjRow46
  · exact adjRow47
  · exact adjRow48
  · exact adjRow49
  · exact adjRow50
  · exact adjRow51
  · exact adjRow52
  · exact adjRow53
  · exact adjRow54
  · exact adjRow55
  · exact adjRow56
  · exact adjRow57
  · exact adjRow58
  · exact adjRow59
  · exact adjRow60
  · exact adjRow61
  · exact adjRow62
  · exact adjRow63
  · exact adjRow64
  · exact adjRow65
  · exact adjRow66
  · exact adjRow67
  · exact adjRow68
  · exact adjRow69
  · exact adjRow70
  · exact adjRow71
  · exact adjRow72
  · exact adjRow73
  · exact adjRow74
  · exact adjRow75
  · exact adjRow76
  · exact adjRow77
  · exact adjRow78
  · exact adjRow79
  · exact adjRow80
  · exact adjRow81
  · exact adjRow82
  · exact adjRow83
  · exact adjRow84
  · exact adjRow85
  · exact adjRow86
  · exact adjRow87
  · exact adjRow88
  · exact adjRow89
  · exact adjRow90
  · exact adjRow91
  · exact adjRow92
  · exact adjRow93
  · exact adjRow94
  · exact adjRow95
  · exact adjRow96
  · exact adjRow97
  · exact adjRow98
  · exact adjRow99
  · exact adjRow100
  · exact adjRow101
  · exact adjRow102
  · exact adjRow103
  · exact adjRow104
  · exact adjRow105
  · exact adjRow106
  · exact adjRow107
  · exact adjRow108
  · exact adjRow109
  · exact adjRow110
  · exact adjRow111
  · exact adjRow112
  · exact adjRow113
  · exact adjRow114
  · exact adjRow115
  · exact adjRow116
  · exact adjRow117
  · exact adjRow118
  · exact adjRow119
  · exact adjRow120
  · exact adjRow121
  · exact adjRow122
  · exact adjRow123
  · exact adjRow124
  · exact adjRow125
  · exact adjRow126
  · exact adjRow127
  · exact adjRow128
  · exact adjRow129
  · exact adjRow130
  · exact adjRow131
  · exact adjRow132
  · exact adjRow133
  · exact adjRow134
  · exact adjRow135
  · exact adjRow136
  · exact adjRow137
  · exact adjRow138
  · exact adjRow139
  · exact adjRow140
  · exact adjRow141
  · exact adjRow142
  · exact adjRow143
  · exact adjRow144
  · exact adjRow145
  · exact adjRow146
  · exact adjRow147
  · exact adjRow148
  · exact adjRow149
  · exact adjRow150
  · exact adjRow151
  · exact adjRow152
  · exact adjRow153
  · exact adjRow154
  · exact adjRow155
  · exact adjRow156
  · exact adjRow157
  · exact adjRow158
  · exact adjRow159
  · exact adjRow160
  · exact adjRow161
  · exact adjRow162
  · exact adjRow163
  · exact adjRow164
  · exact adjRow165
  · exact adjRow166
  · exact adjRow167
  · exact adjRow168
  · exact adjRow169
  · exact adjRow170
  · exact adjRow171
  · exact adjRow172
  · exact adjRow173
  · exact adjRow174
  · exact adjRow175
  · exact adjRow176
  · exact adjRow177
  · exact adjRow178
  · exact adjRow179
  · exact adjRow180
  · exact adjRow181
  · exact adjRow182
  · exact adjRow183
  · exact adjRow184
  · exact adjRow185
  · exact adjRow186
  · exact adjRow187
  · exact adjRow188
  · exact adjRow189
  · exact adjRow190
  · exact adjRow191
  · exact adjRow192
  · exact adjRow193
  · exact adjRow194
  · exact adjRow195
  · exact adjRow196
  · exact adjRow197
  · exact adjRow198
  · exact adjRow199
  · exact adjRow200
  · exact adjRow201
  · exact adjRow202
  · exact adjRow203
  · exact adjRow204
  · exact adjRow205
  · exact adjRow206
theorem adjacent_exact (a b : Global) (ha : a ∈ rootVertices) (hb : b ∈ rootVertices) :
    adjacent a b = true ↔ a ≠ b ∧ Near4 (allPerms a) (allPerms b) :=
  adj_on_root adjacency_checked a b ha hb
end UlamSix

