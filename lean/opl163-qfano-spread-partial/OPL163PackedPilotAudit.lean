import OPL163PackedPilot
namespace OPL163
#print axioms unpack_xor
#print axioms unpack_packed
#print axioms laterFast_eq
#print axioms good3Fast_eq
#print axioms good4Fast_eq
#print axioms fastRow_triple
#print axioms fastRow_quad
#print axioms rowFast0
example : good3Fast 39 46 50 = 2 := by decide
example : good4Fast 31 36 43 48 = 7 := by decide
end OPL163
