import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/- UNCOMPILED generic finite-dimensional nilpotence compression. -/
namespace P036F3Irreducible
variable {K W:Type*}[DivisionRing K][AddCommGroup W][Module K W][FiniteDimensional K W]
theorem nil_six_dim_three (f:Module.End K W)(hn:f^6=0)(hd:Module.finrank K W≤3):f^3=0:=by
  have hle:=Module.End.ker_pow_le_ker_pow_finrank f 6
  have he:=Module.End.ker_pow_eq_ker_pow_finrank_of_le (f:=f) (m:=3) hd
  apply LinearMap.ext
  intro x
  have hx:x∈LinearMap.ker (f^6):=by rw [hn];simp
  have hy:=hle hx
  rw [←he] at hy
  exact LinearMap.mem_ker.mp hy
#print axioms nil_six_dim_three
end P036F3Irreducible
