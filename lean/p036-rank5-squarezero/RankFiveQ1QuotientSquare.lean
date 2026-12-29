import RankFiveQ1SpectralSquare
import RankFiveQ1DoubleWord
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section
namespace RankFiveQ1QuotientSquare
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1DoubleWord
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Extract just the two roots of the monic quadratic, including the
double-root case. No Jordan normal form or primary decomposition. -/
theorem split_quadratic [IsAlgClosed K] (p q:K) :
    ∃r s:K,p=-(r+s) ∧ q=r*s := by
  let f:Polynomial K:=Polynomial.X^2+Polynomial.C p*Polynomial.X+Polynomial.C q
  have hf:f.degree≠0:=by
    have h:f.coeff 2=1:=by simp [f,Polynomial.coeff_add]
    intro hd
    have hz:f.coeff 2=0:=Polynomial.coeff_eq_zero_of_degree_lt (by rw [hd]; norm_num)
    rw [h] at hz
    exact one_ne_zero hz
  obtain ⟨r,hr⟩:=IsAlgClosed.exists_root f hf
  have he:r^2+p*r+q=0:=by simpa [f,Polynomial.IsRoot] using hr
  refine ⟨r,-p-r,?_,?_⟩
  · ring
  · linear_combination he

theorem quad_factored (B:Module.End K W)(r s:K)(y:W):
    quad B (-(r+s)) (r*s) y=
      B (B y-s • y)-r • (B y-s • y) := by
  simp [quad_apply,map_sub,map_smul,smul_sub,smul_smul] <;> module

theorem cross_eigen (B:Module.End K W) (ε r:K) (y:W) (h:B y=r • y):
    cross B ε y=((r-ε)*(2*r-1)) • y := by
  simp [cross_apply,map_sub,map_smul,h,smul_smul,smul_sub] <;> module

theorem cross_nil_eigen (B:Module.End K W) (ε r:K) (y:W) (h:B y=r • y)
    (hn:let C:=cross B ε; C (C (C (C y)))=0) :
    cross B ε y=0 := by
  let C:=cross B ε
  let c:K:=(r-ε)*(2*r-1)
  have hc:C y=c • y:=cross_eigen B ε r y h
  have h2:C (C y)=(c*c) • y:=by
    calc
      _=C (c • y):=by rw [hc]
      _=_:=by rw [map_smul,hc,smul_smul]
  have h3:C (C (C y))=(c*c*c) • y:=by
    calc
      _=C ((c*c) • y):=by rw [h2]
      _=_:=by rw [map_smul,hc,smul_smul]
  have h4:C (C (C (C y)))=c^4 • y:=by
    calc
      _=C ((c*c*c) • y):=by rw [h3]
      _=_:=by rw [map_smul,hc,smul_smul]; congr 1 <;> ring
  have hz:c^4 • y=0:=h4.symm.trans hn
  by_cases h0:c=0
  · change C y=0
    rw [hc,h0,zero_smul]
  · have hy: y=0:=(smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ h0)
    rw [hy,map_zero]

theorem cross_four_on_shift (B:Module.End K W) (ε r:K) (y:W)
    (hn:let C:=cross B ε; C (C (C (C y)))=0) :
    let C:=cross B ε
    C (C (C (C (B y-r • y))))=0 := by
  dsimp at hn ⊢
  simp only [map_sub,map_smul,cross_commutes,hn,map_zero,smul_zero,sub_self]

/-- Exact pointwise quadratic result. A nilpotent polynomial of a
quadratically annihilated vector kills after two powers, after one if
roots are distinct. This is the only quotient spectral step needed. -/
theorem cross_square_on_quadratic (B:Module.End K W) (ε r s:K) (y:W)
    (hp:quad B (-(r+s)) (r*s) y=0)
    (hn:let C:=cross B ε; C (C (C (C y)))=0) :
    let C:=cross B ε
    C (C y)=0 := by
  let C:=cross B ε
  change C (C y)=0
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
  by_cases hrs:r=s
  · subst s
    let c:K:=(r-ε)*(2*r-1)
    let k:K:=4*r-2*ε-1
    have hC:C y=c • y+k • v:=by
      change cross B ε y=_
      have he:B (B y)=r • B y+r • (B y-r • y):=by
        have hh:B (B y)-r • B y=r • (B y-r • y):=by simpa [v,map_sub,map_smul] using hv
        calc
          _=r • (B y-r • y)+r • B y:=sub_eq_iff_eq_add.mp hh
          _=_:=by abel
      simp [cross_apply,he,v,c,k,map_sub,map_smul,smul_add,smul_sub,smul_smul] <;> module
    have h2:C (C y)=c • C y:=by
      calc
        _=C (c • y+k • v):=congrArg C hC
        _=_:=by rw [map_add,map_smul,map_smul,hv0,smul_zero,add_zero]
    have h3:C (C (C y))=(c*c) • C y:=by
      calc
        _=C (c • C y):=congrArg C h2
        _=_:=by rw [map_smul,h2,smul_smul]
    have h4:C (C (C (C y)))=(c*(c*c)) • C y:=by
      calc
        _=C ((c*c) • C y):=congrArg C h3
        _=_:=by rw [map_smul,h2,smul_smul]; congr 1 <;> ring
    by_cases hc:c=0
    · simpa [hc] using h2
    · have hz:(c*(c*c)) • C y=0:=h4.symm.trans hn
      have hy:C y=0:=(smul_eq_zero.mp hz).resolve_left (mul_ne_zero hc (mul_ne_zero hc hc))
      rw [hy,map_zero]
  · have hd:u-v=(r-s) • y:=by dsimp [u,v]; module
    have hh:=congrArg C hd
    rw [map_sub,map_smul,hu0,hv0,sub_zero] at hh
    have hz:C y=0:=(smul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr hrs)
    rw [hz,map_zero]

theorem projected_cross_four (A B:Module.End K W) (ε p q:K)
    (h:∀x,quad B p q (A x)=-cross B ε (quad B p q x))
    (hn:FourZero A) (x:W) :
    let C:=cross B ε
    C (C (C (C (quad B p q x))))=0 := by
  let P:=quad B p q
  let C:=cross B ε
  have hh:=h (A (A (A x)))
  rw [h (A (A x)),h (A x),h x,hn x,map_zero] at hh
  simpa [P,C,map_neg] using hh.symm

theorem image_cross_square [IsAlgClosed K] (A B:Module.End K W) (ε p q:K)
    (h:∀x,quad B p q (A x)=-cross B ε (quad B p q x))
    (hn:FourZero A) (hs:∀x,quad B p q (quad B p q x)=0) (x:W) :
    let C:=cross B ε
    C (C (quad B p q x))=0 := by
  obtain ⟨r,s,hr,hs'⟩:=split_quadratic p q
  have hp:=hs x
  rw [hr,hs'] at hp ⊢
  apply cross_square_on_quadratic B ε r s _ hp
  simpa [hr,hs'] using projected_cross_four A B ε p q h hn x

/-- Read right-to-left. One A makes P-image land in ker C; two A
make P-image zero, regardless of the number of intervening B's. -/
theorem one_A_image (A B:Module.End K W) (ε p q:K)
    (h:∀x,quad B p q (A x)=-cross B ε (quad B p q x))
    (hc:∀x,cross B ε (cross B ε (quad B p q x))=0)
    (l:List Bool)(hl:1≤l.count true)(x:W):
    cross B ε (quad B p q (word A B l x))=0 := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    cases a
    · have h1:1≤l.count true:=by simpa using hl
      change cross B ε (quad B p q (B (word A B l x)))=0
      rw [quad_commutes,cross_commutes,ih h1,map_zero]
    · change cross B ε (quad B p q (A (word A B l x)))=0
      rw [h,map_neg,hc,neg_zero]

theorem two_A_image (A B:Module.End K W) (ε p q:K)
    (h:∀x,quad B p q (A x)=-cross B ε (quad B p q x))
    (hc:∀x,cross B ε (cross B ε (quad B p q x))=0)
    (l:List Bool)(hl:2≤l.count true)(x:W):
    quad B p q (word A B l x)=0 := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    cases a
    · have h2:2≤l.count true:=by simpa using hl
      change quad B p q (B (word A B l x))=0
      rw [quad_commutes,ih h2,map_zero]
    · have h1:1≤l.count true:=by
        have hh:(true::l).count true=l.count true+1:=by simp
        rw [hh] at hl
        omega
      change quad B p q (A (word A B l x))=0
      rw [h,one_A_image A B ε p q h hc l h1 x,neg_zero]

#print axioms split_quadratic
#print axioms cross_square_on_quadratic
#print axioms image_cross_square
#print axioms two_A_image
end RankFiveQ1QuotientSquare
