import MatchPacked
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def N4K2R0tile0 : Array Raw := #[⟨3,0,57,216,[]⟩,
⟨364,0,198,210,[]⟩,
⟨360,0,198,210,[]⟩,
⟨7,0,216,120,[]⟩,
⟨292,0,201,198,[]⟩,
⟨20,0,210,120,[]⟩,
⟨72,0,198,210,[]⟩,
⟨1,1,201,216,[0,458,362,868,964,1476]⟩,
⟨2,1,57,54,[458,0,1994,2410,2922,3229]⟩,
⟨0,2,201,198,[4042,4554,4458,4548,4452,3742]⟩,
⟨3,0,57,216,[]⟩,
⟨3,0,57,216,[]⟩,
⟨3,0,57,216,[]⟩,
⟨3,0,57,216,[]⟩,
⟨3,0,57,216,[]⟩,
⟨3,0,57,216,[]⟩,
⟨3,0,57,216,[]⟩,
⟨3,0,57,216,[]⟩,
⟨3,0,57,216,[]⟩,
⟨3,0,57,216,[]⟩]
def N4K2R0rows (i : Nat) : Row 2 := decodeRow 2 (by decide) (((match i / 20 with
  | 0 => N4K2R0tile0
  | _ => #[])[i % 20]?).getD rawDefault)
def N4K2R0tree : Tree 2 := (.ask 0 1 (.ask 2 3 (.ask 0 2 (.leaf 2) (.leaf 0)) (.ask 0 3 (.leaf 3) (.leaf 0))) (.ask 2 3 (.ask 1 2 (.leaf 2) (.leaf 1)) (.ask 1 3 (.leaf 3) (.leaf 1))))
theorem N4K2R0chk0 : checkRange (1 : Key 2) (some 0) N4K2R0rows 0 20 = true := by decide
theorem N4K2R0all (q : Fin 1) : checkRange (1 : Key 2) (some 0) N4K2R0rows (q.val*20) 20 = true := by
  fin_cases q
  · exact N4K2R0chk0
theorem N4K2R0exact : Exact (1 : Key 2) (some 0) 3 := by
  apply exact_certified N4K2R0rows 20 9 N4K2R0tree
  · intro i hi
    have hq : i/20<1 := by omega
    exact range_sound (N4K2R0all ⟨i/20,hq⟩) (by omega) (by omega)
  · decide
  · decide
  · decide
  · decide
  · decide
end MatchingCount

