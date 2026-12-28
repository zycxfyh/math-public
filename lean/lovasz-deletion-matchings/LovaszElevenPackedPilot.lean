import LovaszElevenPackedData00
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPartialClosure ElevenMasks
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem pilotClose : checkCloseRow (groupEdges false false false) table00.parts 0 #[26,36,46,56,66,10,14,18,22,4,6,8,2,3,1]=true := by decide +kernel
theorem pilotPair : checkPairRow table00 0 #[1218,1567,1420,1512,1291,1579,1334,1531,1394,1497,1234,1570,1430,1515,1244,1571,1351,1398,1261,1518,1315,1400,1285,1459,1330,1373,1219,858,1421,557,1292,945,1335,680,207,474,1220,859,1422,558,1246,884,1263,598,27,391,1222,861,1338,209,1237,872,1265,250,29,152,1225,562,1297,212,1240,574,1250,234,32,98,1229,366,69,125,0,371,5,134,14,82]=true := by decide +kernel
theorem pilotGood : checkGood table00 0 1=true := by decide +kernel
theorem pilotBad : checkBad table00 0 1=true := by decide +kernel
end LovaszMin.ElevenPackedData
