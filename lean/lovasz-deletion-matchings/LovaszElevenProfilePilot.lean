import LovaszElevenProfileData1
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem col1_0 : columnBlock table11 col1 0 2=true := by decide +kernel
theorem alt1_0 : altBlock true false table11 col1 alt1 0 8=true := by decide +kernel
theorem elig1_0 : eligibilityBlock true table11 elig1 0=true := by decide +kernel
theorem res1_0 : residualBlock true false table10 table11 res1 0 4=true := by decide +kernel
theorem row1_0 : checkRowBlock table10 table11 alt1 elig1 res1 0 #[⟨1249809,3,0,0⟩,
⟨789258,3,0,0⟩,
⟨1248781,3,0,0⟩,
⟨1447188,3,0,0⟩,
⟨789258,3,0,0⟩,
⟨1379853,3,0,0⟩,
⟨1249809,3,0,0⟩,
⟨1115139,3,0,0⟩,
⟨591879,3,0,0⟩,
⟨1249809,3,0,0⟩,
⟨94842851857,5,0,0⟩,
⟨1447188,3,0,0⟩,
⟨789258,3,0,0⟩,
⟨1379853,3,0,0⟩,
⟨1249809,3,0,0⟩,
⟨1115139,3,0,0⟩,
⟨591879,3,0,0⟩,
⟨1249809,3,0,0⟩,
⟨94842851857,5,0,0⟩,
⟨1447188,3,0,0⟩,
⟨1442819,3,0,0⟩,
⟨591879,3,0,0⟩,
⟨150878950676,5,0,0⟩,
⟨137943717140,5,0,0⟩,
⟨1576461,3,0,0⟩,
⟨789258,3,0,0⟩,
⟨1248781,3,0,0⟩,
⟨591879,3,0,0⟩,
⟨1972247,3,0,0⟩,
⟨591879,3,0,0⟩,
⟨789258,3,0,0⟩,
⟨1576461,3,0,0⟩]=true := by decide +kernel
end LovaszMin.ElevenPackedData
