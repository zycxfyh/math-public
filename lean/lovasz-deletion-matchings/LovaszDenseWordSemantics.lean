import LovaszDenseWordChecker
import LovaszDenseOriginal

namespace LovaszDenseWitness
open Classical LovaszMin
noncomputable section

def wordRel (E:EdgeId→Edge) (w:Nat) (x y:Vertex) : Prop :=
  ∃ i∈chosen w, ((E i).left=x∧(E i).right=y)∨((E i).right=x∧(E i).left=y)

theorem wordRel_symm {E:EdgeId→Edge} {w:Nat} {x y:Vertex} (h:wordRel E w x y) :
    wordRel E w y x := by
  obtain ⟨i,hi,he⟩:=h
  exact ⟨i,hi,he.elim (fun h=>Or.inr ⟨h.2,h.1⟩) (fun h=>Or.inl ⟨h.2,h.1⟩)⟩

theorem wordRel_not_root {E:EdgeId→Edge} {roots:Colour→Vertex} {w:Nat}
    (hc:check E roots w=true) {x y:Vertex} (h:wordRel E w x y) :
    x≠roots (rootIndex w) := by
  intro he
  obtain ⟨i,hi,hh⟩:=h
  exact root_no_edge_of_check E roots w hc i hi (he ▸ hh.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1))

theorem wordRel_unique {E:EdgeId→Edge} {roots:Colour→Vertex} {w:Nat}
    (hc:check E roots w=true) {x y z:Vertex} (h:wordRel E w x y) (h':wordRel E w x z):y=z := by
  have hx:=wordRel_not_root hc h
  obtain ⟨i,hi,hy⟩:=h
  obtain ⟨j,hj,hz⟩:=h'
  have hi' : i∈chosen w∧incident E x i := ⟨hi,hy.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)⟩
  have hj' : j∈chosen w∧incident E x j := ⟨hj,hz.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)⟩
  have he := (unique_edge_of_check E roots w hc x hx).unique hi' hj'
  subst j
  rcases hy with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hz with ⟨hc,hd⟩|⟨hc,hd⟩ <;> aesop

/-- A true exact word produces a genuine original mate function;
every selected coded edge is traversed in that actual matching. -/
theorem matching_of_word (g:Graph 13) (E:EdgeId→Edge) (roots:Colour→Vertex) (w:Nat)
    (hc:check E roots w=true) (hE:∀ i,g.adj (E i).left (E i).right=true) :
    ∃ p:Vertex→Vertex,Matching g (some (roots (rootIndex w))) p ∧
      (∀ x,x≠roots (rootIndex w)→wordRel E w x (p x)) ∧
      (∀ i∈chosen w,p (E i).left=(E i).right) := by
  let r:=roots (rootIndex w)
  have hex (x:Vertex) (hx:x≠r) : ∃ y,wordRel E w x y := by
    obtain ⟨i,⟨hi,he⟩,_⟩:=unique_edge_of_check E roots w hc x hx
    rcases he with he|he
    · exact ⟨(E i).right,i,hi,Or.inl ⟨he,rfl⟩⟩
    · exact ⟨(E i).left,i,hi,Or.inr ⟨he,rfl⟩⟩
  let p (x:Vertex):=if hx:x=r then x else Classical.choose (hex x hx)
  have hp (x:Vertex) (hx:x≠r):wordRel E w x (p x):=by
    simp only [p,dif_neg hx]
    exact Classical.choose_spec (hex x hx)
  have hfix:p r=r:=by simp [p]
  refine ⟨p,⟨?_,?_⟩,hp,?_⟩
  · intro x he
    have h:=Option.some.inj he
    rw [←h,hfix]
  · intro x hx
    have hn:x≠r:=fun he=>hx (congrArg some he.symm)
    have hrel:=hp x hn
    have hrev:=wordRel_symm hrel
    have hnr:=wordRel_not_root hc hrev
    have hpp:=wordRel_unique hc (hp (p x) hnr) hrev
    refine ⟨fun he=>hnr (Option.some.inj he).symm,hpp,?_⟩
    obtain ⟨i,hi,he⟩:=hrel
    rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
    · simpa [h1,h2] using hE i
    · rw [g.symm]
      simpa [h1,h2] using hE i
  · intro i hi
    have hrel:wordRel E w (E i).left (E i).right:=⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
    exact wordRel_unique hc (hp _ (wordRel_not_root hc hrel)) hrel

/-- A valid reason either contradicts the asserted unique colour-zero
matching, or refutes an asserted forced edge of its original colour.
All coded edges must be actual and unordered-edge IDs injective. -/
theorem word_refutes {g:Graph 13} (E:EdgeId→Edge) (roots:Colour→Vertex) (w:Nat)
    (hc:check E roots w=true) (hE:∀ i,g.adj (E i).left (E i).right=true)
    (hinj:Function.Injective (fun i:EdgeId=>s((E i).left,(E i).right)))
    (p0:Vertex→Vertex) (hzero:∀ i,p0 (E i).left=(E i).right→(E i).colour=0) :
    (∃ p,Matching g (some (roots 0)) p∧p≠p0) ∨
    (∃ i:EdgeId,Perfect (removeEdge g (E i).left (E i).right) (some (roots (E i).colour))) := by
  obtain ⟨p,hp,hrel,hselected⟩:=matching_of_word g E roots w hc hE
  have hreason:reason E w:=(check_sound E roots w hc).2
  unfold reason at hreason
  split at hreason
  · obtain ⟨i,_,hcolour,hi⟩:=hreason
    have havo : p (E i).left≠(E i).right:=by
      intro he
      have hn:(E i).left≠roots (rootIndex w):=by
        intro hh
        have hfix:=hp.1 _ (congrArg some hh.symm)
        rw [he] at hfix
        have hh':(E i).right=(E i).left:=hfix
        have hloop:=hE i
        rw [hh',g.loopless] at hloop
        contradiction
      obtain ⟨j,hj,hjE⟩:=hrel _ hn
      rw [he] at hjE
      have hEq : s((E j).left,(E j).right)=s((E i).left,(E i).right):= by
        apply Sym2.eq_iff.mpr
        exact hjE.elim Or.inl (fun h=>Or.inr ⟨h.2,h.1⟩)
      exact hi (hinj hEq ▸ hj)
    have havo' : p (E i).right≠(E i).left:=fun he=>havo
      ((congrArg p he).symm.trans (LovaszMin.BasisCatalog.mate_involution hp (E i).right))
    exact Or.inr ⟨i,⟨p,by rw [hcolour]; exact matching_survives hp havo havo'⟩⟩
  · obtain ⟨hr,_,i,hi,hne⟩:=hreason
    refine Or.inl ⟨p,by rwa [hr] at hp,?_⟩
    intro he
    exact hne (hzero i (he ▸ hselected i hi))

#print axioms wordRel_unique
#print axioms matching_of_word
#print axioms word_refutes
end
end LovaszDenseWitness
