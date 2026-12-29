import RadiusProduct
open Finset
open SimpleGraph
namespace AbelianCayleyBound
variable {V:Type*} [Fintype V]

-- Every prefix of a shortest native walk is a shortest walk.
theorem shortest_prefix_dist {Y:SimpleGraph V} {u v:V} (p:Y.Walk u v)
    (hp:p.length=Y.dist u v) (i:Nat) (hi:i≤p.length) :
    Y.dist u (p.getVert i)=i := by
  have H:=SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  rw [p.take_length,min_eq_left hi] at H
  exact H.symm

-- The every-third closed-neighborhood packing; no external diameter bound as axiom.
open Classical in
theorem degree_distance_packing (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat)
    (hmin:∀v:V,f≤Y.degree v) (u v:V) :
    (Y.dist u v/3+1)*(f+1)≤Fintype.card V := by
  obtain ⟨p,hp⟩:=hY.exists_walk_length_eq_dist u v
  let I:=Finset.range (p.length/3+1)
  let c:=fun i:Nat=>p.getVert (3*i)
  let N:=fun i:Nat=>insert (c i) (Y.neighborFinset (c i))
  have hcenter:∀i∈I,Y.dist u (c i)=3*i:=by
    intro i hi
    have hi':i<p.length/3+1:=mem_range.mp hi
    exact shortest_prefix_dist p hp (3*i) (by omega)
  have hc:∀i∈I,f+1≤(N i).card:=by
    intro i hi
    dsimp [N]
    rw [card_insert_of_notMem (Y.notMem_neighborFinset_self _),SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.add_le_add_right (hmin _) _
  have hdist:∀i∈I,∀z∈N i,Y.dist u z≤3*i+1 ∧ 3*i≤Y.dist u z+1:=by
    intro i hi z hz
    have hci:=hcenter i hi
    have Hz:z=c i ∨ Y.Adj (c i) z:=by
      rcases mem_insert.mp hz with h|h
      · exact Or.inl h
      · exact Or.inr (by simpa only [SimpleGraph.mem_neighborFinset] using h)
    rcases Hz with h|h
    · rw [h,hci];omega
    · have H:=h.diff_dist_adj (u:=u)
      rw [hci] at H
      omega
  have hd:(I:Set Nat).PairwiseDisjoint N:=by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    have H:=hdist i hi z hzi
    have H':=hdist j hj z hzj
    omega
  have Hsum:(∑ i ∈ I,(f+1))≤∑ i∈I,(N i).card:=sum_le_sum hc
  rw [←card_biUnion hd] at Hsum
  have Hunion:=card_le_univ (I.biUnion N)
  have Hconst:(∑ i ∈ I,(f+1))=(p.length/3+1)*(f+1):=by
    simp [I]
  rw [Hconst,hp] at Hsum
  exact Hsum.trans Hunion

open Classical in
theorem degree_diameter_bound (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat)
    (hmin:∀v:V,f≤Y.degree v) (u v:V) :
    Y.dist u v≤3*(Fintype.card V/(f+1))-1 := by
  have H:=degree_distance_packing Y hY f hmin u v
  have Hl:Y.dist u v/3+1≤Fintype.card V/(f+1):=
    (Nat.le_div_iff_mul_le (by omega:0<f+1)).mpr H
  omega

open Classical in
theorem degree_diameter_walk (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat)
    (hmin:∀v:V,f≤Y.degree v) (u v:V) :
    ∃p:Y.Walk u v,p.length≤3*(Fintype.card V/(f+1))-1 := by
  obtain ⟨p,hp⟩:=hY.exists_walk_length_eq_dist u v
  exact ⟨p,hp.le.trans (degree_diameter_bound Y hY f hmin u v)⟩

#print axioms shortest_prefix_dist
#print axioms degree_distance_packing
#print axioms degree_diameter_bound
#print axioms degree_diameter_walk
end AbelianCayleyBound