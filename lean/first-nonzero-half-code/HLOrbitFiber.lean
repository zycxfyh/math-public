import HLHalfCompare

/- Static successor, not yet checked. Imports only published standalone
   first-nonzero-half-code definitions/metrics, not the private image study.
   No generalized two-sided impossibility is claimed by this module. -/
namespace HLHalf.Fiber
open HLHalf

def zeroRows (xs : List Int) : List (Int×Int) := xs.map fun z => (z,-z)
def zeroCodes (xs : List Nat) : List (Int×Nat) := xs.map fun z => (0,z)
def sums (xs : List (Int×Int)) : List Int := xs.map fun z => z.1+z.2
def intL1 (xs ys : List Int) : Int :=
  (List.zipWith (fun a b=>ab (a-b)) xs ys).sum
def signDist (xs ys : List Int) : Int :=
  min (intL1 xs ys) (intL1 xs (ys.map Neg.neg))
def natL1 (xs ys : List Nat) : Int :=
  intL1 (xs.map fun (a:Nat)=>Int.ofNat a) (ys.map fun (b:Nat)=>Int.ofNat b)

theorem zeroRows_length (xs : List Int) : (zeroRows xs).length=xs.length:=by
  simp [zeroRows]
theorem zeroCodes_length (xs : List Nat) : (zeroCodes xs).length=xs.length:=by
  simp [zeroCodes]
theorem zeroRows_fst (xs : List Int) : (zeroRows xs).map Prod.fst=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>change x::(zeroRows xs).map Prod.fst=x::xs; rw [ih]
theorem zeroCodes_snd (xs : List Nat) : (zeroCodes xs).map Prod.snd=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>change x::(zeroCodes xs).map Prod.snd=x::xs; rw [ih]

theorem zeroRows_sums (xs : List Int) :
    sums (zeroRows xs)=List.replicate xs.length 0:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change (x+(-x))::sums (zeroRows xs)=List.replicate (xs.length+1) 0
    rw [ih,List.replicate_succ]
    congr 1
    omega

theorem zeroCodes_fst (xs : List Nat) :
    (zeroCodes xs).map Prod.fst=List.replicate xs.length 0:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change 0::(zeroCodes xs).map Prod.fst=List.replicate (xs.length+1) 0
    rw [ih,List.replicate_succ]

theorem rows_of_zero_sums (xs : List (Int×Int))
    (h : sums xs=List.replicate xs.length 0):
    zeroRows (xs.map Prod.fst)=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨a,b⟩
    change (a+b)::sums xs=List.replicate (xs.length+1) 0 at h
    rw [List.replicate_succ] at h
    have hpair:=List.cons.inj h
    have hb:b= -a:=by omega
    change (a,-a)::zeroRows (xs.map Prod.fst)=(a,b)::xs
    rw [ih hpair.2,hb]

theorem codes_of_zero_fst (xs : List (Int×Nat))
    (h:xs.map Prod.fst=List.replicate xs.length 0):
    zeroCodes (xs.map Prod.snd)=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨a,b⟩
    change a::xs.map Prod.fst=List.replicate (xs.length+1) 0 at h
    rw [List.replicate_succ] at h
    have hpair:=List.cons.inj h
    change (0,b)::zeroCodes (xs.map Prod.snd)=(a,b)::xs
    rw [ih hpair.2,hpair.1]

theorem zeroRows_swap (xs : List Int) :
    (zeroRows xs).map swapPair=zeroRows (xs.map Neg.neg):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change (-x,x)::(zeroRows xs).map swapPair=(-x,-(-x))::zeroRows (xs.map Neg.neg)
    rw [ih]
    congr 1
    apply Prod.ext <;> omega

theorem zeroRows_exchanged (xs : List Int) :
    exchanged (zeroRows xs)=zeroRows (xs.map Neg.neg):=
  zeroRows_swap xs

theorem zeroRows_orbit (xs ys : List Int) :
    rowOrbit (zeroRows xs) (zeroRows ys) ↔ xs=ys ∨ xs=ys.map Neg.neg:=by
  unfold rowOrbit
  rw [zeroRows_exchanged]
  constructor
  · intro h
    rcases h with h|h
    · left; simpa [zeroRows_fst] using congrArg (List.map Prod.fst) h
    · right; simpa [zeroRows_fst] using congrArg (List.map Prod.fst) h
  · intro h; rcases h with h|h
    · left; exact congrArg zeroRows h
    · right; exact congrArg zeroRows h

theorem zeroRows_dist (xs ys : List Int) :
    rowDist (zeroRows xs) (zeroRows ys)=2*intL1 xs ys:=by
  induction xs generalizing ys with
  | nil=>rfl
  | cons x xs ih=>
    cases ys with
    | nil=>rfl
    | cons y ys=>
      change ab (x-y)+ab ((-x)-(-y))+rowDist (zeroRows xs) (zeroRows ys)=
         2*(ab (x-y)+intL1 xs ys)
      rw [ih]
      rw [show -x - -y = -(x-y) by omega,ab_neg]
      omega

theorem zeroRows_quotDist (xs ys : List Int):
    quotDist (zeroRows xs) (zeroRows ys)=2*signDist xs ys:=by
  unfold quotDist signDist
  rw [zeroRows_swap,zeroRows_dist,zeroRows_dist]
  omega

theorem zeroCodes_dist (xs ys : List Nat):
    natOutDist (zeroCodes xs) (zeroCodes ys)=natL1 xs ys:=by
  induction xs generalizing ys with
  | nil=>rfl
  | cons x xs ih=>
    cases ys with
    | nil=>rfl
    | cons y ys=>
      change ab (0-0)+ab ((x:Int)-(y:Int))+natOutDist (zeroCodes xs) (zeroCodes ys)=
        ab ((x:Int)-(y:Int))+natL1 xs ys
      rw [ih]
      simp [ab]

-- Exactly a fixed-n map with the claimed properties; not an assertion of existence.
-- No hypothesis on values outside length n is needed.
structure Coding (n:Nat) where
  f : List (Int×Int) → List (Int×Nat)
  length_f : ∀ xs, xs.length=n→(f xs).length=n
  preserves_sum : ∀ xs, xs.length=n→(f xs).map Prod.fst=sums xs
  orbit_exact : ∀ xs ys, xs.length=n→ys.length=n→(f xs=f ys ↔ rowOrbit xs ys)
  onto : ∀ ys, ys.length=n→∃ xs, xs.length=n ∧ f xs=ys

variable {n:Nat}
def restrict (c:Coding n)(xs:List Int):List Nat:=(c.f (zeroRows xs)).map Prod.snd

theorem restrict_length (c:Coding n)(xs:List Int)(h:xs.length=n):
    (restrict c xs).length=n:=by
  have hf:=c.length_f (zeroRows xs) ((zeroRows_length xs).trans h)
  simpa [restrict] using hf

theorem restrict_exact_code (c:Coding n)(xs:List Int)(h:xs.length=n):
    zeroCodes (restrict c xs)=c.f (zeroRows xs):=by
  have hl: (zeroRows xs).length=n:=(zeroRows_length xs).trans h
  have hs:=c.preserves_sum (zeroRows xs) hl
  rw [zeroRows_sums] at hs
  have hlen:=c.length_f (zeroRows xs) hl
  have hz:(c.f (zeroRows xs)).map Prod.fst=List.replicate (c.f (zeroRows xs)).length 0:=by
    rw [hs,hlen,h]
  exact codes_of_zero_fst _ hz

theorem restrict_orbit (c:Coding n)(xs ys:List Int)(hx:xs.length=n)(hy:ys.length=n):
    restrict c xs=restrict c ys ↔ xs=ys ∨ xs=ys.map Neg.neg:=by
  have h1:(zeroRows xs).length=n:=(zeroRows_length xs).trans hx
  have h2:(zeroRows ys).length=n:=(zeroRows_length ys).trans hy
  constructor
  · intro h
    have hc:=congrArg zeroCodes h
    rw [restrict_exact_code c xs hx,restrict_exact_code c ys hy] at hc
    exact (zeroRows_orbit xs ys).mp ((c.orbit_exact _ _ h1 h2).mp hc)
  · intro h
    have hc: c.f (zeroRows xs)=c.f (zeroRows ys):=
      (c.orbit_exact _ _ h1 h2).mpr ((zeroRows_orbit xs ys).mpr h)
    exact congrArg (List.map Prod.snd) hc

theorem restrict_onto (c:Coding n)(ys:List Nat)(hy:ys.length=n):
    ∃ xs:List Int,xs.length=n ∧ restrict c xs=ys:=by
  obtain ⟨zs,hz,hf⟩:=c.onto (zeroCodes ys) ((zeroCodes_length ys).trans hy)
  have hs:=c.preserves_sum zs hz
  rw [hf,zeroCodes_fst,hy,←hz] at hs
  have hr:zeroRows (zs.map Prod.fst)=zs:=rows_of_zero_sums _ hs.symm
  refine ⟨zs.map Prod.fst,by simpa using hz,?_⟩
  unfold restrict
  rw [hr,hf,zeroCodes_snd]

theorem restrict_forward (c:Coding n)(C:Int)
    (hf:∀ xs ys,xs.length=n→ys.length=n→natOutDist (c.f xs) (c.f ys)≤C*quotDist xs ys)
    (xs ys:List Int)(hx:xs.length=n)(hy:ys.length=n):
    natL1 (restrict c xs) (restrict c ys)≤C*(2*signDist xs ys):=by
  have h:=hf (zeroRows xs) (zeroRows ys)
    ((zeroRows_length xs).trans hx) ((zeroRows_length ys).trans hy)
  rw [zeroRows_quotDist,←restrict_exact_code c xs hx,←restrict_exact_code c ys hy,zeroCodes_dist] at h
  exact h

theorem restrict_reverse (c:Coding n)(C:Int)
    (hf:∀ xs ys,xs.length=n→ys.length=n→quotDist xs ys≤C*natOutDist (c.f xs) (c.f ys))
    (xs ys:List Int)(hx:xs.length=n)(hy:ys.length=n):
    2*signDist xs ys≤C*natL1 (restrict c xs) (restrict c ys):=by
  have h:=hf (zeroRows xs) (zeroRows ys)
    ((zeroRows_length xs).trans hx) ((zeroRows_length ys).trans hy)
  rw [zeroRows_quotDist,←restrict_exact_code c xs hx,←restrict_exact_code c ys hy,zeroCodes_dist] at h
  exact h

#print axioms zeroRows_quotDist
#print axioms zeroCodes_dist
#print axioms restrict_orbit
#print axioms restrict_onto
#print axioms restrict_forward
#print axioms restrict_reverse
end HLHalf.Fiber

