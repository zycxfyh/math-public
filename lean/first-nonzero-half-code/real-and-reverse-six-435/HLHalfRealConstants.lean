import HLHalfForwardSharp
import HLHalfReverseTwoLower

/- UNCOMPILED successor: the coding and distance functions are unchanged.
   Only comparison constants are allowed to be arbitrary real numbers. -/
namespace HLHalf.RealConstants
open HLHalf HLHalf.Fiber HLHalf.ReverseMetric

def ForwardReal {n:Nat}(c:Coding n)(C:ℝ):Prop:=
  ∀ xs ys,xs.length=n→ys.length=n→
    (natOutDist (c.f xs) (c.f ys):ℝ)≤C*(quotDist xs ys:ℝ)
def ReverseReal {n:Nat}(c:Coding n)(D:ℝ):Prop:=
  ∀ xs ys,xs.length=n→ys.length=n→
    (quotDist xs ys:ℝ)≤D*(natOutDist (c.f xs) (c.f ys):ℝ)

theorem quot_nonneg (xs ys:List (Int×Int)):0≤quotDist xs ys:=by
  have h1:=row_nonneg xs ys
  have h2:=row_nonneg xs (ys.map swapPair)
  unfold quotDist
  omega
theorem natout_nonneg (xs ys:List (Int×Nat)):0≤natOutDist xs ys:=by
  unfold natOutDist outDist
  exact row_nonneg _ _
theorem no_two_sided_real {n:Nat}(hn:2≤n)(c:Coding n)(C D:ℝ)
    (hf:ForwardReal c C)(hr:ReverseReal c D):False:=by
  obtain ⟨k,hk⟩:=exists_nat_gt (max C D)
  let K:Int:=(k:Int)+1
  have hK:0<K:=by dsimp [K];omega
  have hKr:(K:ℝ)=(k:ℝ)+1:=by simp [K]
  have hC:C≤(K:ℝ):=by rw [hKr];have h:=le_max_left C D;linarith
  have hD:D≤(K:ℝ):=by rw [hKr];have h:=le_max_right C D;linarith
  apply HLHalf.GridOriginal.no_two_sided_list_coding hn c K K (by omega) hK
  · intro xs ys hx hy
    have hq:0≤(quotDist xs ys:ℝ):=by exact_mod_cast quot_nonneg xs ys
    have h: (natOutDist (c.f xs) (c.f ys):ℝ)≤(K:ℝ)*(quotDist xs ys:ℝ):=
      le_trans (hf xs ys hx hy) (mul_le_mul_of_nonneg_right hC hq)
    exact_mod_cast h
  · intro xs ys hx hy
    have hq:0≤(natOutDist (c.f xs) (c.f ys):ℝ):=by exact_mod_cast natout_nonneg (c.f xs) (c.f ys)
    have h: (quotDist xs ys:ℝ)≤(K:ℝ)*(natOutDist (c.f xs) (c.f ys):ℝ):=
      le_trans (hr xs ys hx hy) (mul_le_mul_of_nonneg_right hD hq)
    exact_mod_cast h

theorem restrict_reverse_real {n:Nat}(c:Coding n)(D:ℝ)(hr:ReverseReal c D)
    (xs ys:List Int)(hx:xs.length=n)(hy:ys.length=n):
    ((2*signDist xs ys:Int):ℝ)≤D*(natL1 (restrict c xs) (restrict c ys):ℝ):=by
  have h:=hr (zeroRows xs) (zeroRows ys)
    ((zeroRows_length xs).trans hx) ((zeroRows_length ys).trans hy)
  rw [zeroRows_quotDist,←restrict_exact_code c xs hx,←restrict_exact_code c ys hy,zeroCodes_dist] at h
  exact h

theorem length_one {α:Type}(xs:List α)(h:xs.length=1):∃x,xs=[x]:=by
  cases xs with
  | nil=>simp at h
  | cons x xs=>
    have hx:xs=[]:=by simpa using h
    subst xs
    exact ⟨x,rfl⟩

def oneCoding : Coding 1 where
  f:=encodeNat
  length_f:=fun xs h=>(encodeNat_length xs).trans h
  orbit_exact:=fun xs ys _ _=>encodeNat_eq_iff_rows xs ys
  onto:=fixed_length_surj 1
  preserves_sum:=by
    intro xs hx
    obtain ⟨a,rfl⟩:=length_one xs hx
    have h:=congrArg (List.map Prod.fst) (one_actual_code a)
    simpa [natCode,oneCode,sums,List.map_map,Function.comp_def] using h

theorem oneCoding_both : ForwardReal oneCoding 2 ∧ ReverseReal oneCoding 2:=by
  constructor
  · intro xs ys hx hy
    obtain ⟨a,rfl⟩:=length_one xs hx
    obtain ⟨b,rfl⟩:=length_one ys hy
    exact_mod_cast (n1_actual_two_bounds a b).1
  · intro xs ys hx hy
    obtain ⟨a,rfl⟩:=length_one xs hx
    obtain ⟨b,rfl⟩:=length_one ys hy
    exact_mod_cast (n1_actual_two_bounds a b).2

end HLHalf.RealConstants
