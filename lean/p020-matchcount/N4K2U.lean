import MatchPacked
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def N4K2Utile0 : Array Raw := #[⟨7,0,228,216,[]⟩,
⟨19,0,57,228,[]⟩,
⟨23,0,228,120,[]⟩,
⟨310,0,225,228,[]⟩,
⟨293,0,201,228,[]⟩,
⟨22,0,225,228,[]⟩,
⟨3,1,57,228,[0,0,458,970,1386,1338]⟩,
⟨19,1,57,228,[0,0,1482,0,1777,2409]⟩,
⟨20,1,225,228,[1482,3018,0,0,2916,2470]⟩,
⟨1,2,201,228,[0,3530,3434,4042,3946,4410]⟩,
⟨0,3,225,228,[5066,5042,4850,5030,4838,4766]⟩,
⟨7,0,228,216,[]⟩,
⟨7,0,228,216,[]⟩,
⟨7,0,228,216,[]⟩,
⟨7,0,228,216,[]⟩,
⟨7,0,228,216,[]⟩,
⟨7,0,228,216,[]⟩,
⟨7,0,228,216,[]⟩,
⟨7,0,228,216,[]⟩,
⟨7,0,228,216,[]⟩]
def N4K2Urows (i : Nat) : Row 2 := decodeRow 2 (by decide) (((match i / 20 with
  | 0 => N4K2Utile0
  | _ => #[])[i % 20]?).getD rawDefault)
def N4K2Utree : Tree 2 := (.ask 0 1 (.ask 2 3 (.ask 0 2 (.ask 1 2 (.leaf 1) (.leaf 2)) (.ask 0 3 (.leaf 0) (.leaf 3))) (.ask 0 3 (.ask 1 3 (.leaf 1) (.leaf 3)) (.ask 0 2 (.leaf 0) (.leaf 2)))) (.ask 2 3 (.ask 1 2 (.ask 0 2 (.leaf 0) (.leaf 2)) (.ask 1 3 (.leaf 1) (.leaf 3))) (.ask 1 3 (.ask 0 3 (.leaf 0) (.leaf 3)) (.ask 1 2 (.leaf 1) (.leaf 2)))))
theorem N4K2Uchk0 : checkRange (1 : Key 2) none N4K2Urows 0 20 = true := by decide
theorem N4K2Uall (q : Fin 1) : checkRange (1 : Key 2) none N4K2Urows (q.val*20) 20 = true := by
  fin_cases q
  · exact N4K2Uchk0
theorem N4K2Uexact : Exact (1 : Key 2) none 4 := by
  apply exact_certified N4K2Urows 20 10 N4K2Utree
  · intro i hi
    have hq : i/20<1 := by omega
    exact range_sound (N4K2Uall ⟨i/20,hq⟩) (by omega) (by omega)
  · decide
  · decide
  · decide
  · decide
  · decide
end MatchingCount

