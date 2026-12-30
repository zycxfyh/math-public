import HLHalfRealConstants

/- UNCOMPILED. The exactly verified one-direction lattice obstruction is
   consumed without recompilation. No new topology or graph lemma. -/
namespace HLHalf.RealReverse
open HLHalf HLHalf.Fiber HLHalf.RealConstants
open HLHalf.ReverseTwo HLHalf.ReverseTwoLocal HLHalf.ReverseTwoLower HLHalf.ReverseOriginal

theorem inverse_real_ge_four (c:Coding 2)(D:ℝ)(hr:ReverseReal c D):4≤D:=by
  classical
  by_contra hD
  have hD':D<4:=lt_of_not_ge hD
  let j:NPair→ZPair:=fun p=>Classical.choose (pair_preimage c p)
  have hj:∀p,restrict c (zl (j p))=nl p:=fun p=>Classical.choose_spec (pair_preimage c p)
  have hi:OrbitInj j:=by
    intro p q hpq
    apply nl_inj
    rw [←hj p,←hj q]
    exact (restrict_pair_orbit c _ _).mpr hpq
  have hs:∀z:ZPair,∃p:NPair,ZOrbit (j p) z:=by
    intro z
    have hlen:=restrict_length c (zl z) (by simp [zl])
    obtain ⟨a,b,hab⟩:=length_two _ hlen
    refine ⟨(a,b),(restrict_pair_orbit c _ _).mp ?_⟩
    rw [hj]
    exact hab.symm
  have he:EdgePreserving j:=by
    intro p q hpq
    have h:=restrict_reverse_real c D hr (zl (j p)) (zl (j q)) (by simp [zl]) (by simp [zl])
    rw [hj p,hj q,zd_list,nd_list] at h
    change nd p q=1 at hpq
    rw [hpq] at h
    simp only [Int.cast_one,mul_one] at h
    have hlt:((2*zd (j p) (j q):Int):ℝ)<(4:ℝ):=lt_of_le_of_lt h hD'
    have hlt':2*zd (j p) (j q)<4:=by exact_mod_cast hlt
    have hp:0≤zd (j p) (j q):=zd_nonneg _ _
    have hz:zd (j p) (j q)≠0:=by
      intro hz
      exact nearN_distinct hpq (hi _ _ (zd_zero_orbit _ _ hz))
    change zd (j p) (j q)=1
    omega
  exact no_adjacent_orbit_bijection j hi hs he

theorem sharp_inverse_real_two:
    IsLeast {D:ℝ | ∃c:Coding 2,ReverseReal c D} 4:=by
  refine ⟨⟨reverseCoding 2,?_⟩,?_⟩
  · intro xs ys hx hy
    exact_mod_cast reverseCoding_two xs ys hx hy
  · rintro D ⟨c,hr⟩
    exact inverse_real_ge_four c D hr

theorem inverse_real_ge_two_one (c:Coding 1)(D:ℝ)(hr:ReverseReal c D):2≤D:=by
  obtain ⟨xs,hxs,hx⟩:=restrict_onto c [0] (by decide)
  obtain ⟨ys,hys,hy⟩:=restrict_onto c [1] (by decide)
  obtain ⟨a,rfl⟩:=length_one xs hxs
  obtain ⟨b,rfl⟩:=length_one ys hys
  have ho:¬(a=b∨a= -b):=by
    intro h
    have hh:([a]:List Int)=[b]∨[a]=([b]:List Int).map Neg.neg:=by simpa using h
    have hz:restrict c [a]=restrict c [b]:=(restrict_orbit c _ _ hxs hys).mpr hh
    rw [hx,hy] at hz
    exact (by decide : ([0]:List Nat)≠[1]) hz
  have hdist:1≤signDist [a] [b]:=by
    simp [signDist,intL1,ab]
    omega
  have hge:2≤2*signDist [a] [b]:=by omega
  have hge':(2:ℝ)≤((2*signDist [a] [b]:Int):ℝ):=by exact_mod_cast hge
  have hh:=restrict_reverse_real c D hr [a] [b] hxs hys
  rw [hx,hy,show natL1 [0] [1]=1 by decide] at hh
  simpa using le_trans hge' hh

theorem sharp_inverse_real_one:
    IsLeast {D:ℝ | ∃c:Coding 1,ReverseReal c D} 2:=by
  refine ⟨⟨oneCoding,oneCoding_both.2⟩,?_⟩
  rintro D ⟨c,hr⟩
  exact inverse_real_ge_two_one c D hr

theorem upper_inverse_real_eight (n:Nat):ReverseReal (reverseCoding n) 8:=by
  intro xs ys hx hy
  exact_mod_cast reverseCoding_reverse n xs ys hx hy
end HLHalf.RealReverse
