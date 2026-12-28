import UlamRows0
import UlamRows1
import UlamRows2
import UlamRows3
import UlamRows4
import UlamRows5
import UlamRows6
import UlamRows7
import UlamRows8
import UlamRows9
import UlamRows10
import UlamRows11
import UlamProof34
namespace UlamFive
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem adj_exact (a b : Vertex) : adjacent a b = true ↔ a ≠ b ∧ shareTriple a b := by
  fin_cases a
  · exact adj_row_example b
  · exact adjRow1 b
  · exact adjRow2 b
  · exact adjRow3 b
  · exact adjRow4 b
  · exact adjRow5 b
  · exact adjRow6 b
  · exact adjRow7 b
  · exact adjRow8 b
  · exact adjRow9 b
  · exact adjRow10 b
  · exact adjRow11 b
  · exact adjRow12 b
  · exact adjRow13 b
  · exact adjRow14 b
  · exact adjRow15 b
  · exact adjRow16 b
  · exact adjRow17 b
  · exact adjRow18 b
  · exact adjRow19 b
  · exact adjRow20 b
  · exact adjRow21 b
  · exact adjRow22 b
  · exact adjRow23 b
  · exact adjRow24 b
  · exact adjRow25 b
  · exact adjRow26 b
  · exact adjRow27 b
  · exact adjRow28 b
  · exact adjRow29 b
  · exact adjRow30 b
  · exact adjRow31 b
  · exact adjRow32 b
  · exact adjRow33 b
  · exact adjRow34 b
  · exact adjRow35 b
  · exact adjRow36 b
  · exact adjRow37 b
  · exact adjRow38 b
  · exact adjRow39 b
  · exact adjRow40 b
  · exact adjRow41 b
  · exact adjRow42 b
  · exact adjRow43 b
  · exact adjRow44 b
  · exact adjRow45 b
  · exact adjRow46 b
  · exact adjRow47 b
  · exact adjRow48 b
  · exact adjRow49 b
  · exact adjRow50 b
  · exact adjRow51 b
  · exact adjRow52 b
  · exact adjRow53 b
  · exact adjRow54 b
  · exact adjRow55 b
  · exact adjRow56 b
  · exact adjRow57 b
  · exact adjRow58 b
  · exact adjRow59 b
  · exact adjRow60 b
  · exact adjRow61 b
  · exact adjRow62 b
  · exact adjRow63 b
  · exact adjRow64 b
  · exact adjRow65 b
  · exact adjRow66 b
  · exact adjRow67 b
  · exact adjRow68 b
  · exact adjRow69 b
  · exact adjRow70 b
  · exact adjRow71 b
  · exact adjRow72 b
  · exact adjRow73 b
  · exact adjRow74 b
  · exact adjRow75 b
  · exact adjRow76 b
  · exact adjRow77 b
  · exact adjRow78 b
  · exact adjRow79 b
  · exact adjRow80 b
  · exact adjRow81 b
  · exact adjRow82 b
  · exact adjRow83 b
  · exact adjRow84 b
  · exact adjRow85 b
  · exact adjRow86 b
  · exact adjRow87 b
  · exact adjRow88 b
  · exact adjRow89 b
  · exact adjRow90 b
  · exact adjRow91 b
  · exact adjRow92 b
  · exact adjRow93 b
  · exact adjRow94 b
  · exact adjRow95 b
  · exact adjRow96 b
  · exact adjRow97 b
  · exact adjRow98 b
  · exact adjRow99 b
  · exact adjRow100 b
  · exact adjRow101 b
  · exact adjRow102 b
  · exact adjRow103 b
  · exact adjRow104 b
  · exact adjRow105 b
  · exact adjRow106 b
  · exact adjRow107 b
  · exact adjRow108 b
  · exact adjRow109 b
  · exact adjRow110 b
  · exact adjRow111 b
  · exact adjRow112 b
  · exact adjRow113 b
  · exact adjRow114 b
  · exact adjRow115 b
  · exact adjRow116 b
  · exact adjRow117 b
  · exact adjRow118 b
  · exact adjRow119 b

theorem rootP_exact : ∀ v : Vertex, v ∈ rootP ↔ adjacent 0 v = true := by decide

theorem root_verified : Goal adjacent cylinders [0] rootP := g0

def Before3 (p : Equiv.Perm (Fin 5)) (x y z : Fin 5) : Prop := p x < p y ∧ p y < p z
def UlamNear2 (p q : Equiv.Perm (Fin 5)) : Prop :=
  ∃ x y z, Before3 p x y z ∧ Before3 q x y z

-- Position function convention: p x is position of symbol x.
-- An ordered common triple is exactly a common subsequence of length ≥3.
theorem near_indices (a b : Vertex) : UlamNear2 (allPerms a) (allPerms b) ↔ shareTriple a b := by
  unfold UlamNear2 shareTriple Before3
  constructor
  · rintro ⟨x,y,z,⟨hx,hy⟩,hz,hw⟩
    exact ⟨x,y,z,hx,hy,hz,hw⟩
  · rintro ⟨x,y,z,hx,hy,hz,hw⟩
    exact ⟨x,y,z,⟨hx,hy⟩,hz,hw⟩

def Relabel (p : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 5) ≃ Equiv.Perm (Fin 5) where
  toFun := fun q => p.symm.trans q
  invFun := fun q => p.trans q
  left_inv := by intro q; ext x; simp
  right_inv := by intro q; ext x; simp

theorem near_relabel (p q r : Equiv.Perm (Fin 5)) :
    UlamNear2 q r → UlamNear2 (Relabel p q) (Relabel p r) := by
  rintro ⟨x,y,z,hq,hr⟩
  refine ⟨p x,p y,p z,?_,?_⟩
  · simpa [Before3,Relabel] using hq
  · simpa [Before3,Relabel] using hr

theorem zero_perm : allPerms (0 : Vertex) = Equiv.refl (Fin 5) := by
  have h : ∀ x : Fin 5, pos 0 x = x := by decide
  ext x
  exact congrArg Fin.val (h x)

theorem cylinder_length : cylinders.length = 10 := by decide
theorem cylinderTriples_length : cylinderTriples.length = 10 := by decide

theorem cyl_member_order : ∀ (i : Fin 10) (v : Vertex),
    v ∈ cylinders[i.val]?.getD [] →
    let t := cylinderTriples[i.val]?.getD (0,0,0)
    pos v t.1 < pos v t.2.1 ∧ pos v t.2.1 < pos v t.2.2 := by decide

theorem original_five_bound (F : Finset (Equiv.Perm (Fin 5)))
    (hF : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → UlamNear2 p q) :
    F.card ≤ 18 ∨ ∃ x y z : Fin 5, ∀ p ∈ F, Before3 p x y z := by
  by_cases he : F.Nonempty
  · obtain ⟨p, hp⟩ := he
    let E := (Relabel p).trans allPerms.symm
    let C := F.map E.toEmbedding
    have hC0 : (0 : Vertex) ∈ C := by
      apply Finset.mem_map.mpr
      refine ⟨p,hp,?_⟩
      apply allPerms.injective
      change allPerms (allPerms.symm (Relabel p p)) = allPerms 0
      rw [allPerms.apply_symm_apply,zero_perm]
      ext x
      simp [Relabel]
    have hC : Clique adjacent C := by
      intro a ha b hb hab
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hb
      have hqr : q ≠ r := fun e => hab (congrArg E e)
      apply (adj_exact _ _).mpr
      refine ⟨hab, (near_indices _ _).mp ?_⟩
      simpa [E] using near_relabel p q r (hF q hq r hr hqr)
    have hP : ∀ a ∈ C, a ∈ ([0] : List Vertex) ∨ a ∈ rootP := by
      intro a ha
      by_cases h : a = 0
      · left; simp [h]
      · right; apply (rootP_exact a).mpr
        exact hC 0 hC0 a ha (Ne.symm h)
    rcases root_verified C hC (by intro v hv; simp at hv; simpa [hv] using hC0) hP with h|⟨i,hi⟩
    · left; simpa [C] using h
    · right
      have hidx : i < 10 := by
        by_contra hh
        have hnone : cylinders[i]? = none := List.getElem?_eq_none (by simpa [cylinder_length] using (Nat.le_of_not_gt hh))
        have hmem := hi 0 hC0
        simp [hnone] at hmem
      let t := cylinderTriples[i]?.getD (0,0,0)
      refine ⟨p.symm t.1,p.symm t.2.1,p.symm t.2.2,?_⟩
      intro q hq
      have hmem : E q ∈ C := Finset.mem_map.mpr ⟨q,hq,rfl⟩
      have hq' := cyl_member_order ⟨i,hidx⟩ (E q) (hi (E q) hmem)
      change Before3 q (p.symm t.1) (p.symm t.2.1) (p.symm t.2.2)
      have htarget : Before3 (allPerms (E q)) t.1 t.2.1 t.2.2 := hq'
      simpa [E,Relabel,Before3] using htarget
  · left
    have h : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [h]
end UlamFive





