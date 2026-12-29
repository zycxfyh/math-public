import RankFiveQ1QuotientSquare

noncomputable section
namespace RankFiveQ1DistinctOneA
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1QuotientSquare
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- Distinct roots yield cross itself zero on the quadratic subspace,
not merely its square; this is the distinct branch of the already
verified two-A projection lemma. -/
theorem cross_zero_distinct (B:E)(ε r s:K)(hrs:r≠s)(y:W)
    (hp:quad B (-(r+s)) (r*s) y=0)
    (hn:let C:=cross B ε; C (C (C (C y)))=0) :
    cross B ε y=0 := by
  let C:=cross B ε
  let u:=B y-s • y
  let v:=B y-r • y
  have hu:B u=r • u:=by
    apply sub_eq_zero.mp
    rw [←quad_factored B r s y]
    exact hp
  have hv:B v=s • v:=by
    apply sub_eq_zero.mp
    rw [←quad_factored B s r y]
    simpa [add_comm s r,mul_comm s r] using hp
  have hu0:C u=0:=cross_nil_eigen B ε r u hu (cross_four_on_shift B ε s y hn)
  have hv0:C v=0:=cross_nil_eigen B ε s v hv (cross_four_on_shift B ε r y hn)
  have hd:u-v=(r-s) • y:=by dsimp [u,v]; module
  have hh:=congrArg C hd
  rw [map_sub,map_smul,hu0,hv0,sub_zero] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr hrs)

theorem one_A_into_kernel (A B:E)(ε r s:K)(hrs:r≠s)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0) :
    ∀x,quad B (-(r+s)) (r*s) (A x)=0 := by
  let p:=-(r+s)
  let q:=r*s
  have hPA(x:W):quad B p q (A x)=-cross B ε (quad B p q x):=by
    have hh:=ha 0 x
    simp only [zero_smul,mul_zero,add_zero,one_smul,map_add,quad_cross_commutes] at hh
    exact eq_neg_of_add_eq_zero_left hh
  intro x
  have hh:=cross_zero_distinct B ε r s hrs (quad B p q x) (hP2 x)
    (projected_cross_four A B ε p q hPA hA x)
  rw [hPA,hh,neg_zero]

#print axioms cross_zero_distinct
#print axioms one_A_into_kernel
end RankFiveQ1DistinctOneA
