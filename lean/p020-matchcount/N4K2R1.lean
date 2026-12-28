import MatchPacked
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def N4K2R1tile0 : Array Raw := #[⟨1,0,228,30,[]⟩,
⟨54,0,225,228,[]⟩,
⟨0,1,225,228,[458,970,970,970,970,158]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩,
⟨1,0,228,30,[]⟩]
def N4K2R1rows (i : Nat) : Row 2 := decodeRow 2 (by decide) (((match i / 20 with
  | 0 => N4K2R1tile0
  | _ => #[])[i % 20]?).getD rawDefault)
def N4K2R1tree : Tree 2 := (.ask 0 2 (.ask 0 1 (.leaf 1) (.leaf 0)) (.ask 2 3 (.leaf 3) (.leaf 2)))
theorem N4K2R1chk0 : checkRange (1 : Key 2) (some 1) N4K2R1rows 0 20 = true := by decide
theorem N4K2R1all (q : Fin 1) : checkRange (1 : Key 2) (some 1) N4K2R1rows (q.val*20) 20 = true := by
  fin_cases q
  · exact N4K2R1chk0
theorem N4K2R1exact : Exact (1 : Key 2) (some 1) 2 := by
  apply exact_certified N4K2R1rows 20 2 N4K2R1tree
  · intro i hi
    have hq : i/20<1 := by omega
    exact range_sound (N4K2R1all ⟨i/20,hq⟩) (by omega) (by omega)
  · decide
  · decide
  · decide
  · decide
  · decide
end MatchingCount

