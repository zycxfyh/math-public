import HLHalfRealConstants

/- UNCOMPILED. Reuse the actual ForwardSharp three-point and fiber lemmas.
   Only the conversion of a real bound at a unit edge is new. -/
namespace HLHalf.RealForward
open HLHalf HLHalf.Fiber HLHalf.ForwardSharp HLHalf.ForwardOriginal HLHalf.RealConstants

theorem force_same_codes_real {n:Nat}(c:Coding n)(C:ℝ)(hC:C<2)(hf:ForwardReal c C)
    (xs ys:List (Int×Int))(hx:xs.length=n)(hy:ys.length=n)
    (hd:quotDist xs ys=1)(hs:intL1 (sums xs) (sums ys)=1):
    (c.f xs).map Prod.snd=(c.f ys).map Prod.snd:=by
  have hb:=hf xs ys hx hy
  rw [hd,natOutDist_split,c.preserves_sum xs hx,c.preserves_sum ys hy,hs] at hb
  have hn:=natL1_nonneg ((c.f xs).map Prod.snd) ((c.f ys).map Prod.snd)
  have h' : ((1+natL1 ((c.f xs).map Prod.snd) ((c.f ys).map Prod.snd):Int):ℝ)<(2:ℝ):=by
    simp only [Int.cast_one,mul_one] at hb
    exact lt_of_le_of_lt hb hC
  have h'' : 1+natL1 ((c.f xs).map Prod.snd) ((c.f ys).map Prod.snd)<2:=by exact_mod_cast h'
  have hl:((c.f xs).map Prod.snd).length=((c.f ys).map Prod.snd).length:=by
    simp [c.length_f xs hx,c.length_f ys hy]
  exact natL1_zero_eq _ _ hl (by omega)

theorem forward_real_ge_two {n:Nat}(hn:1≤n)(c:Coding n)(C:ℝ)(hf:ForwardReal c C):2≤C:=by
  obtain ⟨m,rfl⟩:∃ m:Nat,n=m+1:=⟨n-1,by omega⟩
  by_contra hC
  have hc:C<2:=lt_of_not_ge hC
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
  have h1:=force_same_codes_real c C hc hf x z hx hz hxz hsxz
  have h2:=force_same_codes_real c C hc hf z y hz hy hzy hszy
  have hs:(c.f x).map Prod.fst=(c.f y).map Prod.fst:=by
    rw [c.preserves_sum x hx,c.preserves_sum y hy,sx,sy]
  have he:=pair_maps_inj _ _ hs (h1.trans h2)
  have horb:rowOrbit x y:=(c.orbit_exact x y hx hy).mp he
  simpa [rowOrbit,x,y,padded,exchanged] using horb

theorem sharp_forward_real (n:Nat)(hn:1≤n):
    IsLeast {C:ℝ | ∃ c:Coding n,ForwardReal c C} 2:=by
  refine ⟨⟨stableCoding n,?_⟩,?_⟩
  · intro xs ys hx hy
    exact_mod_cast stableCoding_forward n xs ys hx hy
  · rintro C ⟨c,hf⟩
    exact forward_real_ge_two hn c C hf
end HLHalf.RealForward
