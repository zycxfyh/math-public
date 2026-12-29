import LargeFactorTerminal
open Finset
open SimpleGraph
namespace AbelianCayleyBound
variable {V:Type*} [Fintype V]

-- Last center placed at the actual endpoint, leaving a precisely counted gap.
open Classical in
theorem degree_distance_remainder (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat)
    (hmin:∀v:V,f≤Y.degree v) (u v:V) (hd:3≤Y.dist u v) :
    (Y.dist u v/3+1)*(f+1)+Y.dist u v%3≤Fintype.card V := by
  obtain ⟨p,hp⟩:=hY.exists_walk_length_eq_dist u v
  let d:=p.length
  let k:=d/3
  let r:=d%3
  have hk:1≤k:=by dsimp [k,d];omega
  have hr:r<3:=by dsimp [r];omega
  have hkr:d=3*k+r:=by dsimp [k,r];omega
  let I:=Finset.range (k+1)
  let j:=fun i:Nat=>if i<k then 3*i else d
  let c:=fun i:Nat=>p.getVert (j i)
  let N:=fun i:Nat=>insert (c i) (Y.neighborFinset (c i))
  let E:=Finset.range r
  let a:=fun i:Nat=>3*(k-1)+2+i
  let b:=fun i:Nat=>p.getVert (a i)
  have hji:∀i∈I,j i≤d:=by
    intro i hi
    dsimp [j]
    split <;> omega
  have hcdepth:∀i∈I,Y.dist u (c i)=j i:=by
    intro i hi
    exact shortest_prefix_dist p hp (j i) (hji i hi)
  have hab:∀i∈E,a i≤d:=by
    intro i hi
    have H:i<r:=mem_range.mp hi
    dsimp [a];omega
  have hbdepth:∀i∈E,Y.dist u (b i)=a i:=by
    intro i hi
    exact shortest_prefix_dist p hp (a i) (hab i hi)
  have hsep:∀i∈I,∀l∈I,i≠l→j i+3≤j l∨j l+3≤j i:=by
    intro i hi l hl hne
    have hi':i<k+1:=mem_range.mp hi
    have hl':l<k+1:=mem_range.mp hl
    dsimp [j]
    split <;> split <;> omega
  have hgap:∀i∈E,∀l∈I,j l+2≤a i∨a i+2≤j l:=by
    intro i hi l hl
    have hi':i<r:=mem_range.mp hi
    have hl':l<k+1:=mem_range.mp hl
    dsimp [j,a]
    split <;> omega
  have hN:∀i∈I,f+1≤(N i).card:=by
    intro i hi
    dsimp [N]
    rw [card_insert_of_notMem (Y.notMem_neighborFinset_self _),SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.add_le_add_right (hmin _) _
  have hdist:∀i∈I,∀z∈N i,Y.dist u z≤j i+1 ∧ j i≤Y.dist u z+1:=by
    intro i hi z hz
    have hci:=hcdepth i hi
    have Hz:z=c i ∨ Y.Adj (c i) z:=by
      rcases mem_insert.mp hz with h|h
      · exact Or.inl h
      · exact Or.inr (by simpa only [SimpleGraph.mem_neighborFinset] using h)
    rcases Hz with h|h
    · rw [h,hci];omega
    · have H:=h.diff_dist_adj (u:=u)
      rw [hci] at H
      omega
  have hdis:(I:Set Nat).PairwiseDisjoint N:=by
    intro i hi l hl hne
    apply Finset.disjoint_left.mpr
    intro z hzi hzl
    have H:=hdist i hi z hzi
    have H':=hdist l hl z hzl
    have Hs:=hsep i hi l hl hne
    omega
  have HE:(E.image b).card=r:=by
    rw [card_image_of_injOn]
    · simp [E]
    · intro i hi l hl eq
      have H:=hbdepth i hi
      have H':=hbdepth l hl
      rw [eq] at H
      dsimp [a] at H H'
      omega
  have HD:Disjoint (E.image b) (I.biUnion N):=by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    obtain ⟨l,hl,hzl⟩:=mem_biUnion.mp hz'
    have H:=hdist l hl (b i) hzl
    have H':=hbdepth i hi
    have Hs:=hgap i hi l hl
    omega
  have Hsum:(∑ i∈I,(f+1))≤∑i∈I,(N i).card:=sum_le_sum hN
  rw [←card_biUnion hdis] at Hsum
  have Hconst:(∑ i∈I,(f+1))=(k+1)*(f+1):=by simp [I]
  rw [Hconst] at Hsum
  have Htot:=card_le_univ ((E.image b)∪(I.biUnion N))
  rw [card_union_of_disjoint HD,HE] at Htot
  have Hfin:(k+1)*(f+1)+r≤Fintype.card V:=by omega
  simpa [r,k,d,hp] using Hfin

-- The q=1 case is kept separate: d<=2 is the ordinary packing bound.
open Classical in
theorem degree_diameter_improved (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat)
    (hmin:∀v:V,f≤Y.degree v) (hq:2≤Fintype.card V/(f+1)) (u v:V) :
    Y.dist u v≤3*(Fintype.card V/(f+1))-3+min 2 (Fintype.card V%(f+1)) := by
  let q:=Fintype.card V/(f+1)
  let y:=f+1
  let d:=Y.dist u v
  have H:=degree_diameter_bound Y hY f hmin u v
  change d≤3*q-1 at H
  change d≤3*q-3+min 2 (Fintype.card V%y)
  have hq':2≤q:=hq
  by_cases hd:3≤d
  · have Hr:=degree_distance_remainder Y hY f hmin u v hd
    by_cases he:d/3+1=q
    · have H0:(d/3+1)*y+d%3≤Fintype.card V:=Hr
      rw [he] at H0
      have Eq:=Nat.mod_add_div (Fintype.card V) y
      have H1:d%3≤Fintype.card V%y:=by change (Fintype.card V/y)*y+d%3≤Fintype.card V at H0; rw [Nat.mul_comm (Fintype.card V/y) y] at H0; omega
      have H2:d%3≤2:=by omega
      have H3:d%3≤min 2 (Fintype.card V%y):=le_min H2 H1
      omega
    · omega
  · omega

#print axioms degree_distance_remainder
#print axioms degree_diameter_improved
end AbelianCayleyBound