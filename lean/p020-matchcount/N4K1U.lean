import MatchPacked
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def N4K1Utile0 : Array Raw := #[⟨3,0,228,57,[]⟩,
⟨19,0,228,57,[]⟩,
⟨20,0,228,225,[]⟩,
⟨1,1,228,201,[0,458,362,970,874,1338]⟩,
⟨0,2,228,225,[1994,1970,1778,1958,1766,1694]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩,
⟨3,0,228,57,[]⟩]
def N4K1Urows (i : Nat) : Row 2 := decodeRow 2 (by decide) (((match i / 20 with
  | 0 => N4K1Utile0
  | _ => #[])[i % 20]?).getD rawDefault)
def N4K1Utree : Tree 2 := (.ask 0 1 (.ask 0 2 (.ask 0 3 (.leaf 0) (.leaf 3)) (.ask 2 3 (.leaf 2) (.leaf 3))) (.ask 1 2 (.ask 1 3 (.leaf 1) (.leaf 3)) (.ask 2 3 (.leaf 2) (.leaf 3))))
theorem N4K1Uchk0 : checkRange (0 : Key 2) none N4K1Urows 0 20 = true := by decide
theorem N4K1Uall (q : Fin 1) : checkRange (0 : Key 2) none N4K1Urows (q.val*20) 20 = true := by
  fin_cases q
  · exact N4K1Uchk0
theorem N4K1Uexact : Exact (0 : Key 2) none 3 := by
  apply exact_certified N4K1Urows 20 4 N4K1Utree
  · intro i hi
    have hq : i/20<1 := by omega
    exact range_sound (N4K1Uall ⟨i/20,hq⟩) (by omega) (by omega)
  · decide
  · decide
  · decide
  · decide
  · decide
end MatchingCount

