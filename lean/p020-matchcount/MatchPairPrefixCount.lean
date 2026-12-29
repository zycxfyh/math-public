import MatchPairPrefixState
namespace MatchingCount.PairPrefix
open DenseLeaf WeightedLower FullPair DenseMode

abbrev Categories (m : Nat) := Σ _ : Finset (Fin m), Finset (Fin m)

def categories (m r s : Nat) : Finset (Categories m) :=
  ((Finset.univ : Finset (Fin m)).powersetCard r).sigma
    fun A => (Finset.univ \ A).powersetCard s

def orientedTag {m : Nat} (p : Order m) (z : Categories m) : Tag m :=
  ⟨z.1,⟨z.2,z.2.filter fun i=>p (left i)<p (right i)⟩⟩

theorem cat_tag {m r s : Nat} (p : Order m) (z : Categories m)
    (h:z∈categories m r s) : orientedTag p z∈tags m r s := by
  obtain ⟨hA,hS⟩:=Finset.mem_sigma.mp h
  apply Finset.mem_sigma.mpr
  refine ⟨hA,Finset.mem_sigma.mpr ⟨hS,?_⟩⟩
  exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)

def catEncode {m : Nat} (p : Order m) (z : Categories m) :=
  encode (orientedTag p z)

theorem categories_card (m r s : Nat) :
    (categories m r s).card=m.choose r*(m-r).choose s := by
  classical
  rw [categories,Finset.card_sigma]
  have H : ∀ A∈(Finset.univ : Finset (Fin m)).powersetCard r,
      ((Finset.univ \ A).powersetCard s).card=(m-r).choose s := by
    intro A hA
    rw [Finset.card_powersetCard,Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ,Fintype.card_fin,(Finset.mem_powersetCard.mp hA).2]
  rw [Finset.sum_congr rfl H,Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,
      Finset.card_univ,Fintype.card_fin]
  simp

theorem cat_injective {m r s : Nat} (p : Order m) :
    Set.InjOn (catEncode p) (↑(categories m r s):Set (Categories m)) := by
  intro a ha b hb he
  have H:=encode_injOn (m:=m) (r:=r) (s:=s) (cat_tag p a ha) (cat_tag p b hb) he
  rcases a with ⟨A,S⟩
  rcases b with ⟨A',S'⟩
  have hA : A=A' := congrArg Sigma.fst H
  have hS : S=S' := congrArg (fun t:Tag m=>t.2.1) H
  subst A';subst S';rfl

theorem cat_compatible {m r s : Nat} (p : Order m) (cs : State m)
    (h:CompletePairs cs) (hi:Function.Injective p) (hs:Respects p cs)
    (z:Categories m) (hz:z∈categories m r s) :
    compatible cs (catEncode p z) := by
  intro c hc hx
  have hp:=hs c hc
  have hpair:pairOf c.1=pairOf c.2:=(h.1 c hc).2
  have hne:c.1≠c.2:=(h.1 c hc).1
  rcases pair_same c.1 with h1|h1 <;> rcases pair_same c.2 with h2|h2
  · exact False.elim (hne (h1.trans ((congrArg left hpair).trans h2.symm)))
  · have h2':c.2=right (pairOf c.1):=h2.trans (congrArg right hpair.symm)
    rw [h1,h2'] at hp
    rw [h2',catEncode,right_encode] at hx
    rw [h1,catEncode,left_encode]
    simp [orientedTag,hp] at hx ⊢
    tauto
  · have h2':c.2=left (pairOf c.1):=h2.trans (congrArg left hpair.symm)
    rw [h1,h2'] at hp
    rw [h2',catEncode,left_encode] at hx
    rw [h1,catEncode,right_encode]
    simp [orientedTag,not_lt_of_ge hp.le] at hx ⊢
    tauto
  · exact False.elim (hne (h1.trans ((congrArg right hpair).trans h2.symm)))

theorem cat_legal {m r s : Nat} (p : Order m) (k : Key m)
    (hk:2*r+s=k.val+1) (z:Categories m) (hz:z∈categories m r s) :
    catEncode p z∈legalSets k r := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
  · rw [catEncode,encode_card _ (cat_tag p z hz),hk]
  · rw [catEncode,encoded_full,(tag_mem _ (cat_tag p z hz)).1]

-- Lower bound suffices for the restricted algorithm; exact equality follows
-- by proving every compatible legal B has this unique pair-category encoding.
theorem prefix_potential_lower {m r s : Nat} (k : Key m)
    (hk:2*r+s=k.val+1) (cs:State m) (p:Order m)
    (h:CompletePairs cs) (hi:Function.Injective p) (hs:Respects p cs) :
    m.choose r*(m-r).choose s*2^(k.val-r) ≤ potential k r cs := by
  classical
  let I:Finset (Finset (Key m)):=(categories m r s).image (catEncode p)
  have hsub:I⊆legalSets k r:=by
    intro B hB
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hB
    exact cat_legal p k hk z hz
  have H:∀ B∈I,value k r B cs=2^(k.val-r):=by
    intro B hB
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hB
    have hleg:=cat_legal p k hk z hz
    have hf:feasible k r (catEncode p z) cs:=
      (prefix_feasible_iff k r cs p hi hs _ hleg).mpr (cat_compatible p cs h hi hs z hz)
    simp only [value,hf,if_true,weight,complete_components _ _ h,selected_pair_card k r _ hleg]
    congr 1
    omega
  have Hsum:∑ B∈I,value k r B cs=m.choose r*(m-r).choose s*2^(k.val-r):=by
    rw [Finset.sum_congr rfl H,Finset.sum_const,nsmul_eq_mul]
    change (Finset.image (catEncode p) (categories m r s)).card*_=_
    rw [Finset.card_image_of_injOn (cat_injective p),categories_card]
  rw [←Hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Nat.zero_le _)

#print axioms categories_card
#print axioms cat_compatible
#print axioms prefix_potential_lower
end MatchingCount.PairPrefix
