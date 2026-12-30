import HLHalfForwardOriginal
import HLOrbitGridOriginal

/- UNCOMPILED candidate. Sharpness is a three-point exact obstruction,
   not a conjectured asymptotic lower bound. -/
namespace HLHalf.ForwardSharp
open HLHalf HLHalf.Fiber HLHalf.ForwardOriginal

theorem intL1_nonneg (xs ys:List Int): 0 ≤ intL1 xs ys := by
  induction xs generalizing ys with
  | nil => simp [intL1]
  | cons x xs ih =>
    cases ys with
    | nil => simp [intL1]
    | cons y ys =>
      change 0≤ab (x-y)+intL1 xs ys
      have ha:=ab_nonneg (x-y)
      have hh:=ih ys
      omega

theorem natL1_nonneg (xs ys:List Nat):0≤natL1 xs ys :=
  intL1_nonneg _ _

theorem natL1_zero_eq (xs ys : List Nat)(h:xs.length=ys.length)
    (hz:natL1 xs ys=0):xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hl:xs.length=ys.length:=by simpa using h
      change ab ((x:Int)-(y:Int))+natL1 xs ys=0 at hz
      have h1:=ab_nonneg ((x:Int)-(y:Int))
      have h2:=natL1_nonneg xs ys
      have h3:natL1 xs ys=0:=by omega
      have h4:x=y:=by unfold ab at hz; omega
      simp [h4,ih ys hl h3]

theorem natOutDist_split (xs ys : List (Int×Nat)) :
    natOutDist xs ys=intL1 (xs.map Prod.fst) (ys.map Prod.fst)+
      natL1 (xs.map Prod.snd) (ys.map Prod.snd) := by
  induction xs generalizing ys with
  | nil => simp [natOutDist,outDist,natCode,rowDist,intL1,natL1]
  | cons x xs ih =>
    cases ys with
    | nil => simp [natOutDist,outDist,natCode,rowDist,intL1,natL1]
    | cons y ys =>
      rcases x with ⟨s,a⟩
      rcases y with ⟨t,b⟩
      change pairDist (s,(a:Int)) (t,(b:Int))+natOutDist xs ys=
        ab (s-t)+intL1 (xs.map Prod.fst) (ys.map Prod.fst)+
        (ab ((a:Int)-(b:Int))+natL1 (xs.map Prod.snd) (ys.map Prod.snd))
      rw [ih]
      simp only [pairDist,Prod.fst,Prod.snd]
      omega

theorem pair_maps_inj (xs ys:List (Int×Nat))
    (hf:xs.map Prod.fst=ys.map Prod.fst)
    (hs:xs.map Prod.snd=ys.map Prod.snd):xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hf
    | cons y ys =>
      have h1:=List.cons.inj hf
      have h2:=List.cons.inj hs
      have hp:x=y:=Prod.ext h1.1 h2.1
      rw [hp,ih ys h1.2 h2.2]

theorem quot_padding_one (m:Nat)(x y:Int×Int) :
    quotDist (padded m [x]) (padded m [y])=oneDist x y := by
  unfold quotDist
  rw [swap_padding]
  rw [dist_same_zeros _ _ (by simp),dist_same_zeros _ _ (by simp)]
  simp [rowDist,oneDist]

theorem sum_padding_one (m:Nat)(x:Int×Int) :
    sums (padded m [x])=(x.1+x.2)::List.replicate m 0 := by
  simp [sums,padded]

theorem intL1_zero_pad (m:Nat) : intL1 (List.replicate m 0) (List.replicate m 0)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [List.replicate_succ,intL1,ab] using ih

theorem force_same_codes {n : Nat}(c:Coding n)(C:Int)(hC:C≤1)
    (hf : ∀ xs ys,xs.length=n→ys.length=n→
      natOutDist (c.f xs) (c.f ys)≤C*quotDist xs ys)
    (xs ys:List (Int×Int))(hx:xs.length=n)(hy:ys.length=n)
    (hd:quotDist xs ys=1)(hs:intL1 (sums xs) (sums ys)=1) :
    (c.f xs).map Prod.snd=(c.f ys).map Prod.snd := by
  have hb:=hf xs ys hx hy
  rw [hd,mul_one,natOutDist_split,c.preserves_sum xs hx,c.preserves_sum ys hy,hs] at hb
  have hn:=natL1_nonneg ((c.f xs).map Prod.snd) ((c.f ys).map Prod.snd)
  have hl:((c.f xs).map Prod.snd).length=((c.f ys).map Prod.snd).length:=by
    simp [c.length_f xs hx,c.length_f ys hy]
  apply natL1_zero_eq _ _ hl
  omega

theorem forward_constant_ge_two {n:Nat}(hn:1≤n)(c:Coding n)(C:Int)
    (hf : ∀ xs ys,xs.length=n→ys.length=n→
      natOutDist (c.f xs) (c.f ys)≤C*quotDist xs ys) : 2≤C := by
  obtain ⟨m,rfl⟩ : ∃ m:Nat,n=m+1 := ⟨n-1,by omega⟩
  by_contra hC
  have hc:C≤1:=by omega
  let x:=padded m [(0,0)]
  let z:=padded m [(1,0)]
  let y:=padded m [(1,-1)]
  have hx:x.length=m+1:=by simp [x,padded]
  have hy:y.length=m+1:=by simp [y,padded]
  have hz:z.length=m+1:=by simp [z,padded]
  have hxz:quotDist x z=1:=by
    change quotDist (padded m [(0,0)]) (padded m [(1,0)])=1
    rw [quot_padding_one]; decide
  have hzy:quotDist z y=1:=by
    change quotDist (padded m [(1,0)]) (padded m [(1,-1)])=1
    rw [quot_padding_one]; decide
  have sx:sums x=0::List.replicate m 0:=by simpa [x] using sum_padding_one m (0,0)
  have sz:sums z=1::List.replicate m 0:=by simpa [z] using sum_padding_one m (1,0)
  have sy:sums y=0::List.replicate m 0:=by simpa [y] using sum_padding_one m (1,-1)
  have hsxz:intL1 (sums x) (sums z)=1:=by
    rw [sx,sz]
    change ab (0-1)+intL1 (List.replicate m 0) (List.replicate m 0)=1
    rw [intL1_zero_pad]; decide
  have hszy:intL1 (sums z) (sums y)=1:=by
    rw [sz,sy]
    change ab (1-0)+intL1 (List.replicate m 0) (List.replicate m 0)=1
    rw [intL1_zero_pad]; decide
  have h1:=force_same_codes c C hc hf x z hx hz hxz hsxz
  have h2:=force_same_codes c C hc hf z y hz hy hzy hszy
  have hs:(c.f x).map Prod.fst=(c.f y).map Prod.fst:=by
    rw [c.preserves_sum x hx,c.preserves_sum y hy,sx,sy]
  have he:=pair_maps_inj _ _ hs (h1.trans h2)
  have horb:rowOrbit x y:=(c.orbit_exact x y hx hy).mp he
  simpa [rowOrbit,x,y,padded,exchanged] using horb

theorem sharp_forward_constant (n:Nat)(hn:1≤n) :
    IsLeast {C:Int | ∃ c:Coding n, ∀ xs ys,xs.length=n→ys.length=n→
      natOutDist (c.f xs) (c.f ys)≤C*quotDist xs ys} 2 := by
  refine ⟨⟨stableCoding n,stableCoding_forward n⟩,?_⟩
  rintro C ⟨c,hf⟩
  exact forward_constant_ge_two hn c C hf

theorem stable_no_reverse {n:Nat}(hn:2≤n)(D:Int)(hD:0<D)
    (hr:∀ xs ys,xs.length=n→ys.length=n→
      quotDist xs ys≤D*natOutDist ((stableCoding n).f xs) ((stableCoding n).f ys)) :
    False :=
  HLHalf.GridOriginal.no_two_sided_list_coding hn (stableCoding n) 2 D (by decide) hD
    (stableCoding_forward n) hr
end HLHalf.ForwardSharp
