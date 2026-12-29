import RankFiveQ1SharpFourLineLower

noncomputable section
namespace RankFiveQ1MinWitnessDimension
open RankFiveQ1SharpFourWitnessBridge RankFiveSharpFourWitness RankFiveSplitTransport
open RankFiveAmbientCoordinates RankFiveOriginal

theorem dimension_six:Module.finrank ℚ Sflat=6:=by
  let L:=splitEquiv wt (b 0) (b 1) Sflat witness_conditions.split
  have h:=L.finrank_eq
  change Module.finrank ℚ (ℚ×(ℚ×Sflat))=Module.finrank ℚ (Fin 8→ℚ) at h
  simp at h
  omega

#check @RankFiveQ1SharpFourLineLower.no_cubic_any_basis
#print axioms dimension_six
end RankFiveQ1MinWitnessDimension