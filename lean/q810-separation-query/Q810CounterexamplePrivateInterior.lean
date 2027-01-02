import Q810CounterexamplePrivateInteriorBase
import Q810CounterexamplePrivateCross

namespace Q810.Counterexample
open Finset SimpleGraph

theorem ne_of_block_ne {n : ℕ} {x y : Label n}
    (h:blockOf x≠blockOf y) : x≠y:=fun he=>h (congrArg (@blockOf n) he)

/-- The three actual core edges in graphG. -/
theorem graphG_ab {n : ℕ} (Y : CoverData n) :
    (graphG Y).Adj (leftLabel Y.root) (midB n):=by
  apply (graphG_adj_cases Y _ _).mpr
  exact Or.inr (Or.inl ((SimpleGraph.edge_adj _ _ _ _).mpr
    ⟨Or.inl ⟨rfl,rfl⟩,ne_of_block_ne (by simp)⟩))
theorem graphG_bc {n : ℕ} (Y : CoverData n) :
    (graphG Y).Adj (midB n) (midC n):=by
  apply (graphG_adj_cases Y _ _).mpr
  exact Or.inr (Or.inr (Or.inl ((SimpleGraph.edge_adj _ _ _ _).mpr
    ⟨Or.inl ⟨rfl,rfl⟩,ne_of_block_ne (by simp)⟩)))
theorem graphG_cd {n : ℕ} (Y : CoverData n) :
    (graphG Y).Adj (midC n) (rightLabel Y.root):=by
  apply (graphG_adj_cases Y _ _).mpr
  exact Or.inr (Or.inr (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr
    ⟨Or.inl ⟨rfl,rfl⟩,ne_of_block_ne (by simp)⟩)))

/-- Adjacent-side event: target root absent; other interior vertex and
opposite root present. Exact probability 1/8, with two independent
rooted-size observables. -/
theorem private_interior_adjacent_generic {n : ℕ} (Y : CoverData n)
    (E D : SideData Y) (hdiff:E.block≠D.block)
    (z w : Label n) (u : Fin n) (hu:u≠Y.root)
    (hzE:blockOf z≠E.block) (hzD:blockOf z≠D.block)
    (hwE:blockOf w≠E.block) (hwD:blockOf w≠D.block)
    (hzw:blockOf z≠blockOf w)
    (hnon:¬(graphG Y).Adj z (E.label u))
    (hzwAdj:(graphG Y).Adj z w) (hwDAdj:(graphG Y).Adj w (D.label Y.root))
    (hsep:∀ S:Finset (Label n), E.label Y.root∉S →
      ¬sameComp (graphG Y) S z (E.label u)) :
    2*rootMean Y < normDistance (graphG Y) (Q810.edgeToggle (graphG Y) z (E.label u)) := by
  classical
  obtain ⟨v,huv,havoid⟩:=cavity_away_from_vertex Y hu
  let a:=arcOf Y huv
  let f:=sideWordMap Y E u
  let P:Finset (Label n):={w,D.label Y.root}
  let A:Finset (Label n):={E.label Y.root}
  have hzxu:z≠E.label u:=ne_of_block_ne (by simpa [E.block_label] using hzE)
  have hwz:w≠z:=ne_of_block_ne hzw.symm
  have hwxu:w≠E.label u:=ne_of_block_ne (by simpa [E.block_label] using hwE)
  have hDrz:D.label Y.root≠z:=ne_of_block_ne (by simpa [D.block_label] using hzD.symm)
  have hDrxu:D.label Y.root≠E.label u:=ne_of_block_ne (by simpa [D.block_label,E.block_label] using hdiff.symm)
  have hErz:E.label Y.root≠z:=ne_of_block_ne (by simpa [E.block_label] using hzE.symm)
  have hErxu:E.label Y.root≠E.label u:=fun he=>hu (E.inj he).symm
  have hErw:E.label Y.root≠w:=ne_of_block_ne (by simpa [E.block_label] using hwE.symm)
  have hErDr:E.label Y.root≠D.label Y.root:=ne_of_block_ne (by simpa [E.block_label,D.block_label] using hdiff)
  have hwDr:w≠D.label Y.root:=ne_of_block_ne (by simpa [D.block_label] using hwD)
  have hP:P⊆Finset.univ\({z,E.label u}∪∅):=by
    intro j hj
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [hwz,hwxu]⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [hDrz,hDrxu]⟩
  have hA:A⊆Finset.univ\({z,E.label u}∪∅):=by
    simp [A,hErz,hErxu]
  have hPA:Disjoint P A:=by
    simp [P,A,hErw,hErDr,Ne.symm hErw,Ne.symm hErDr]
  have hF:(pathDomain a).image f⊆Finset.univ\(({z,E.label u}∪P)∪(∅∪A)):=by
    apply sideWord_free Y E huv
    intro q hq
    simp only [P,A,Finset.empty_union,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with ((rfl|rfl)|(rfl|rfl))|rfl
    · exact Or.inl hzE
    · exact Or.inr ⟨u,rfl,root_not_wordImage Y huv⟩
    · exact Or.inl hwE
    · exact Or.inl (by simpa [D.block_label] using hdiff.symm)
    · exact Or.inr ⟨Y.root,rfl,havoid⟩
  have hU:rootFreeDomain Y D⊆Finset.univ\(({z,E.label u}∪P)∪(∅∪A)):=by
    apply rootFree_free Y D
    intro q hq
    simp only [P,A,Finset.empty_union,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with ((rfl|rfl)|(rfl|rfl))|rfl
    · exact Or.inl hzD
    · exact Or.inl (by simpa [E.block_label] using hdiff)
    · exact Or.inl hwD
    · exact Or.inr rfl
    · exact Or.inl (by simpa [E.block_label] using hdiff)
  have hssep:∀ S:Finset (Label n), ({z,E.label u}:Finset _)⊆S→P⊆S→Disjoint S A →
      ¬sameComp (graphG Y) S z (E.label u):=by
    intro S _ _ hd
    apply hsep S
    intro h
    exact (Finset.disjoint_left.mp hd h) (by simp [A])
  have hsconn:∀ S:Finset (Label n), ({z,E.label u}:Finset _)⊆S→P⊆S→Disjoint S A →
      sameComp (graphG Y) S z (D.label Y.root):=by
    intro S hs hp _
    have hz:z∈S:=hs (by simp)
    have hw:w∈S:=hp (by simp [P])
    have hDr:D.label Y.root∈S:=hp (by simp [P])
    exact attachRel_trans (attachRel_edge hz hw hzwAdj) (attachRel_edge hw hDr hwDAdj)
  have hh:=private_interior_event_lower Y E D hdiff u z hzxu hnon
    P A hP hA hPA huv hF hU hssep hsconn
  have hpc:P.card=2:=by simp [P,hwDr]
  have hac:A.card=1:=by simp [A]
  rw [hpc,hac] at hh
  have hh':(25/8:ℚ)*rootMean Y≤
      normDistance (graphG Y) (Q810.edgeToggle (graphG Y) z (E.label u)):=by
    calc
      _ = (1/(2:ℚ)^(2+1))*(25*rootMean Y) := by
        rw [←mul_assoc]
        congr 1
        norm_num
      _ ≤ _ := hh
  have hpos:0<rootMean Y:=(by norm_num : (0:ℚ)<25).trans_le (root_mean n Y).1
  have hstrict:2*rootMean Y<(25/8:ℚ)*rootMean Y:=
    mul_lt_mul_of_pos_right (by norm_num) hpos
  exact hstrict.trans_le hh'

/-- Opposite-side event: other interior vertex absent and adjacent root
retained. Exact probability 1/4. -/
theorem private_interior_opposite_generic {n : ℕ} (Y : CoverData n)
    (E D : SideData Y) (hdiff:E.block≠D.block)
    (z w : Label n) (u : Fin n)
    (hzE:blockOf z≠E.block) (hzD:blockOf z≠D.block)
    (hwE:blockOf w≠E.block) (hwD:blockOf w≠D.block)
    (hzw:blockOf z≠blockOf w)
    (hnon:¬(graphG Y).Adj z (E.label u))
    (hzDAdj:(graphG Y).Adj z (D.label Y.root))
    (hsep:∀ S:Finset (Label n), w∉S →
      ¬sameComp (graphG Y) S z (E.label u)) :
    2*rootMean Y < normDistance (graphG Y) (Q810.edgeToggle (graphG Y) z (E.label u)) := by
  classical
  obtain ⟨v,huv⟩:=cover_has_neighbor Y u
  let a:=arcOf Y huv
  let f:=sideWordMap Y E u
  let P:Finset (Label n):={D.label Y.root}
  let A:Finset (Label n):={w}
  have hzxu:z≠E.label u:=ne_of_block_ne (by simpa [E.block_label] using hzE)
  have hwz:w≠z:=ne_of_block_ne hzw.symm
  have hwxu:w≠E.label u:=ne_of_block_ne (by simpa [E.block_label] using hwE)
  have hDrz:D.label Y.root≠z:=ne_of_block_ne (by simpa [D.block_label] using hzD.symm)
  have hDrxu:D.label Y.root≠E.label u:=ne_of_block_ne (by simpa [D.block_label,E.block_label] using hdiff.symm)
  have hwDr:w≠D.label Y.root:=ne_of_block_ne (by simpa [D.block_label] using hwD)
  have hP:P⊆Finset.univ\({z,E.label u}∪∅):=by simp [P,hDrz,hDrxu]
  have hA:A⊆Finset.univ\({z,E.label u}∪∅):=by simp [A,hwz,hwxu]
  have hPA:Disjoint P A:=by simp [P,A,hwDr,Ne.symm hwDr]
  have hF:(pathDomain a).image f⊆Finset.univ\(({z,E.label u}∪P)∪(∅∪A)):=by
    apply sideWord_free Y E huv
    intro q hq
    simp only [P,A,Finset.empty_union,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with ((rfl|rfl)|rfl)|rfl
    · exact Or.inl hzE
    · exact Or.inr ⟨u,rfl,root_not_wordImage Y huv⟩
    · exact Or.inl (by simpa [D.block_label] using hdiff.symm)
    · exact Or.inl hwE
  have hU:rootFreeDomain Y D⊆Finset.univ\(({z,E.label u}∪P)∪(∅∪A)):=by
    apply rootFree_free Y D
    intro q hq
    simp only [P,A,Finset.empty_union,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with ((rfl|rfl)|rfl)|rfl
    · exact Or.inl hzD
    · exact Or.inl (by simpa [E.block_label] using hdiff)
    · exact Or.inr rfl
    · exact Or.inl hwD
  have hssep:∀ S:Finset (Label n), ({z,E.label u}:Finset _)⊆S→P⊆S→Disjoint S A →
      ¬sameComp (graphG Y) S z (E.label u):=by
    intro S _ _ hd
    apply hsep S
    intro h
    exact (Finset.disjoint_left.mp hd h) (by simp [A])
  have hsconn:∀ S:Finset (Label n), ({z,E.label u}:Finset _)⊆S→P⊆S→Disjoint S A →
      sameComp (graphG Y) S z (D.label Y.root):=by
    intro S hs hp _
    exact attachRel_edge (hs (by simp)) (hp (by simp [P])) hzDAdj
  have hh:=private_interior_event_lower Y E D hdiff u z hzxu hnon
    P A hP hA hPA huv hF hU hssep hsconn
  have hpc:P.card=1:=by simp [P]
  have hac:A.card=1:=by simp [A]
  rw [hpc,hac] at hh
  have hh':(25/4:ℚ)*rootMean Y≤
      normDistance (graphG Y) (Q810.edgeToggle (graphG Y) z (E.label u)):=by
    calc
      _ = (1/(2:ℚ)^(1+1))*(25*rootMean Y) := by
        rw [←mul_assoc]
        congr 1
        norm_num
      _ ≤ _ := hh
  have hpos:0<rootMean Y:=(by decide : (0:ℚ)<25).trans_le (root_mean n Y).1
  exact (mul_lt_mul_of_pos_right (by norm_num : (2:ℚ)<25/4) hpos).trans_le hh'

/-- b to a private left-copy vertex. -/
theorem private_b_left {n : ℕ} (Y : CoverData n) (u : Fin n) (hu:u≠Y.root) :
    2*rootMean Y < normDistance (graphG Y)
      (Q810.edgeToggle (graphG Y) (midB n) (leftLabel u)) := by
  apply private_interior_adjacent_generic Y (leftSide Y) (rightSide Y) (by change (0:Fin 4)≠3;decide)
    (midB n) (midC n) u hu
  · simp [leftSide]
  · simp [rightSide]
  · simp [leftSide]
  · simp [rightSide]
  · simp
  · intro h
    have hh:=graphG_left_cross Y h.symm (block_left u) (by simp)
    exact hu (leftLabel_inj n hh.1)
  · exact graphG_bc Y
  · exact graphG_cd Y
  · intro S ha h
    have hh:=left_isolated_on_absence Y S (Or.inl ha) h
    simp [leftSide] at hh

/-- c to a private right-copy vertex. -/
theorem private_c_right {n : ℕ} (Y : CoverData n) (u : Fin n) (hu:u≠Y.root) :
    2*rootMean Y < normDistance (graphG Y)
      (Q810.edgeToggle (graphG Y) (midC n) (rightLabel u)) := by
  apply private_interior_adjacent_generic Y (rightSide Y) (leftSide Y) (by change (3:Fin 4)≠0;decide)
    (midC n) (midB n) u hu
  · simp [rightSide]
  · simp [leftSide]
  · simp [rightSide]
  · simp [leftSide]
  · simp
  · intro h
    have hh:=graphG_right_cross Y h.symm (block_right u) (by simp)
    exact hu (rightLabel_inj n hh.1)
  · exact (graphG_bc Y).symm
  · exact (graphG_ab Y).symm
  · intro S ha h
    have hh:=right_isolated_on_absence Y S (Or.inl ha) h
    simp [rightSide] at hh

/-- b to the opposite right-copy vertex (even its root). -/
theorem private_b_right {n : ℕ} (Y : CoverData n) (u : Fin n) :
    2*rootMean Y < normDistance (graphG Y)
      (Q810.edgeToggle (graphG Y) (midB n) (rightLabel u)) := by
  apply private_interior_opposite_generic Y (rightSide Y) (leftSide Y) (by change (3:Fin 4)≠0;decide)
    (midB n) (midC n) u
  · simp [rightSide]
  · simp [leftSide]
  · simp [rightSide]
  · simp [leftSide]
  · simp
  · intro h
    have hh:=graphG_right_cross Y h.symm (block_right u) (by simp)
    have he:=congrArg (@blockOf n) hh.2
    simp at he
  · exact (graphG_ab Y).symm
  · intro S ha h
    have hh:=right_isolated_on_absence Y S (Or.inr ha) h
    simp [rightSide] at hh

/-- c to the opposite left-copy vertex (even its root). -/
theorem private_c_left {n : ℕ} (Y : CoverData n) (u : Fin n) :
    2*rootMean Y < normDistance (graphG Y)
      (Q810.edgeToggle (graphG Y) (midC n) (leftLabel u)) := by
  apply private_interior_opposite_generic Y (leftSide Y) (rightSide Y) (by change (0:Fin 4)≠3;decide)
    (midC n) (midB n) u
  · simp [leftSide]
  · simp [rightSide]
  · simp [leftSide]
  · simp [rightSide]
  · simp
  · intro h
    have hh:=graphG_left_cross Y h.symm (block_left u) (by simp)
    have he:=congrArg (@blockOf n) hh.2
    simp at he
  · exact graphG_cd Y
  · intro S ha h
    have hh:=left_isolated_on_absence Y S (Or.inr ha) h
    simp [leftSide] at hh

#print axioms graphG_ab
#print axioms graphG_bc
#print axioms graphG_cd
#print axioms private_interior_adjacent_generic
#print axioms private_interior_opposite_generic
#print axioms private_b_left
#print axioms private_b_right
#print axioms private_c_left
#print axioms private_c_right
end Q810.Counterexample
