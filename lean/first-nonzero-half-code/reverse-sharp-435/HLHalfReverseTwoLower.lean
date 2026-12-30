import HLHalfReverseTwoLocal
import HLHalfReverseTwo

/- UNCOMPILED candidate. Original zero-sum fiber transport to local obstruction;
   no continuity, topology, or reverse-edge preservation assumptions. -/
namespace HLHalf.ReverseTwoLower
open HLHalf HLHalf.Fiber HLHalf.ReverseOriginal HLHalf.ReverseTwo
open HLHalf.ReverseTwoLocal

def zl (p:ZPair):List Int:=[p.1,p.2]
def nl (p:NPair):List Nat:=[p.1,p.2]

theorem nl_inj {p q:NPair}(h:nl p=nl q):p=q:=by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp [nl] at h
  exact Prod.ext h.1 h.2
theorem restrict_pair_orbit (c:Coding 2)(p q:ZPair):
    restrict c (zl p)=restrict c (zl q) ↔ ZOrbit p q:=by
  rw [restrict_orbit c _ _ (by simp [zl]) (by simp [zl])]
  rcases p with ⟨a,b⟩
  rcases q with ⟨u,v⟩
  simp [zl,ZOrbit,zneg,Prod.mk.injEq]
theorem zd_list (p q:ZPair):signDist (zl p) (zl q)=zd p q:=by
  rcases p with ⟨a,b⟩
  rcases q with ⟨u,v⟩
  simp [signDist,intL1,zl,zd,pairDist,zneg]
theorem nd_list (p q:NPair):natL1 (nl p) (nl q)=nd p q:=by
  rcases p with ⟨a,b⟩
  rcases q with ⟨u,v⟩
  simp [natL1,intL1,nl,nd]
theorem nearN_distinct {p q:NPair}(h:NNear p q):p≠q:=by
  intro h'
  subst q
  rcases p with ⟨a,b⟩
  simp [NNear,nd,ab] at h
theorem pair_preimage (c:Coding 2)(p:NPair):
    ∃ z:ZPair,restrict c (zl z)=nl p:=by
  obtain ⟨xs,hx,hc⟩:=restrict_onto c (nl p) (by simp [nl])
  obtain ⟨a,b,rfl⟩:=length_two xs hx
  exact ⟨(a,b),hc⟩

theorem inverse_bound_at_least_four (c:Coding 2)(D:Int)
    (hr:∀xs ys,xs.length=2→ys.length=2→quotDist xs ys≤D*natOutDist (c.f xs) (c.f ys)):
    4≤D:=by
  classical
  by_contra hD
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
    have h:=restrict_reverse c D hr (zl (j p)) (zl (j q)) (by simp [zl]) (by simp [zl])
    rw [hj p,hj q,zd_list,nd_list] at h
    change nd p q=1 at hpq
    rw [hpq] at h
    have hp:0≤zd (j p) (j q):=zd_nonneg _ _
    have hz:zd (j p) (j q)≠0:=by
      intro hz
      exact nearN_distinct hpq (hi _ _ (zd_zero_orbit _ _ hz))
    change zd (j p) (j q)=1
    omega
  exact no_adjacent_orbit_bijection j hi hs he

theorem sharp_inverse_constant_two:
    IsLeast {D:Int | ∃ c:Coding 2,
      ∀xs ys,xs.length=2→ys.length=2→quotDist xs ys≤D*natOutDist (c.f xs) (c.f ys)} 4:=by
  refine ⟨⟨reverseCoding 2,reverseCoding_two⟩,?_⟩
  intro D h
  obtain ⟨c,hr⟩:=h
  exact inverse_bound_at_least_four c D hr

end HLHalf.ReverseTwoLower
