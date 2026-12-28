import MatchPacked
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def N2K1Utile0 : Array Raw := #[⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩,
⟨0,0,2,1,[]⟩]
def N2K1Urows (i : Nat) : Row 1 := decodeRow 1 (by decide) (((match i / 20 with
  | 0 => N2K1Utile0
  | _ => #[])[i % 20]?).getD rawDefault)
def N2K1Utree : Tree 1 := (.ask 0 1 (.leaf 0) (.leaf 1))
theorem N2K1Uchk0 : checkRange (0 : Key 1) none N2K1Urows 0 20 = true := by decide
theorem N2K1Uall (q : Fin 1) : checkRange (0 : Key 1) none N2K1Urows (q.val*20) 20 = true := by
  fin_cases q
  · exact N2K1Uchk0
theorem N2K1Uexact : Exact (0 : Key 1) none 1 := by
  apply exact_certified N2K1Urows 20 0 N2K1Utree
  · intro i hi
    have hq : i/20<1 := by omega
    exact range_sound (N2K1Uall ⟨i/20,hq⟩) (by omega) (by omega)
  · decide
  · decide
  · decide
  · decide
  · decide
end MatchingCount

