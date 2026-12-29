import LovaszExactFiveCounts
namespace LovaszMin.ExactFiveGrowth
open Classical
noncomputable section

def stdPair : Fin 4 → Fin 4 := ![1,0,3,2]
def standard (k:Fin 3) : Config :=
  ⟨stdPair,by decide,by decide,
    fun i=>if k=0 then true else i != 0,
    k != 0,
    fun i=>if k=1 then i==0 || i==1 else i==0 || i==2⟩

theorem pair_coord (C:Config) (a c:Fin 4) (hca:c≠a) (hcb:c≠C.pair a) :
    ∃ t:Fin 4 ≃ Fin 4, t 0=a ∧ t 1=C.pair a ∧ t 2=c ∧ t 3=C.pair c ∧
      (∀ i,t (stdPair i)=C.pair (t i)) := by
  have hab : a≠C.pair a := (C.pair_free a).symm
  have hcd : c≠C.pair c := (C.pair_free c).symm
  have hda : C.pair c≠a := by
    intro h
    have he:=C.pair_inv c
    rw [h] at he
    exact hcb he.symm
  have hdb : C.pair c≠C.pair a := by
    intro h
    have e:=congrArg C.pair h
    rw [C.pair_inv,C.pair_inv] at e
    exact hca e
  let f:Fin 4→Fin 4 := ![a,C.pair a,c,C.pair c]
  have inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;>
      first | exact (hab h).elim | exact (hab h.symm).elim |
        exact (hcd h).elim | exact (hcd h.symm).elim |
        exact (hca h).elim | exact (hca h.symm).elim |
        exact (hcb h).elim | exact (hcb h.symm).elim |
        exact (hda h).elim | exact (hda h.symm).elim |
        exact (hdb h).elim | exact (hdb h.symm).elim
  let t:=Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨t,rfl,rfl,rfl,rfl,?_⟩
  intro i
  change f (stdPair i)=C.pair (f i)
  fin_cases i <;> simp [f,stdPair,C.pair_inv]

theorem choose_other (C:Config) (a:Fin 4) : ∃ c:Fin 4,c≠a∧c≠C.pair a := by
  by_contra! h
  have sub : (Finset.univ : Finset (Fin 4)) ⊆ {a,C.pair a} := by
    intro c hc
    by_cases e:c=a
    · simp [e]
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (h c e)))
  have hh := Finset.card_le_card sub
  have H := Finset.card_le_two (a:=a) (b:=C.pair a)
  simp at hh
  omega

theorem bool_all_true (C:Config) (h:(arms C).card=4) : ∀ i,C.arm i=true := by
  have he : arms C=Finset.univ := Finset.eq_univ_of_card _ (by simpa using h)
  intro i
  exact (Finset.mem_filter.mp (he.symm ▸ Finset.mem_univ i : i∈arms C)).2

theorem one_arm_missing (C:Config) (h:(arms C).card=3) :
    ∃ a:Fin 4,∀ i,C.arm i=(i != a) := by
  have hex : ∃ a:Fin 4,C.arm a=false := by
    by_contra! H
    have eq : arms C=Finset.univ := by ext i; simp [arms,Bool.eq_true_of_not_eq_false (H i)]
    simp [eq] at h
  obtain ⟨a,ha⟩:=hex
  have sub : arms C⊆Finset.univ.erase a := by
    intro i hi
    have e := (Finset.mem_filter.mp hi).2
    exact Finset.mem_erase.mpr ⟨fun h=>by rw [h,ha] at e;contradiction,Finset.mem_univ _⟩
  have he := Finset.eq_of_subset_of_card_le sub (by simp [h])
  refine ⟨a,?_⟩
  intro i
  by_cases hi:i=a
  · subst i;simp [ha]
  · have hm : i∈arms C := by rw [he];simp [hi]
    simp [(Finset.mem_filter.mp hm).2,hi]

theorem side_coord_count (C:Config) (t:Fin 4≃Fin 4) :
    (Finset.univ.filter (fun i=>C.side (t i)=true)).card=(sides C).card := by
  let S := Finset.univ.filter (fun i=>C.side (t i)=true)
  have he : S.map t.toEmbedding=sides C := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j,hj,h⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [←h] using (Finset.mem_filter.mp hj).2⟩
    · intro hi
      exact Finset.mem_map.mpr ⟨t.symm i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (Finset.mem_filter.mp hi).2⟩,t.apply_symm_apply i⟩
  rw [←he,Finset.card_map]

/-- Only the 16 four-bit side patterns are checked, independently of any graph. -/
theorem two_sides_bits : ∀ a b c d : Bool,
    (Finset.univ.filter (fun i=>(![a,b,c,d]:Fin 4→Bool) i=true)).card=2 →
    ((a=b ∧ c= !a ∧ d= !a) ∨ (a≠b ∧ ((c=a∧d= !a)∨(d=a∧c= !a)))) := by decide

/-- The finite normal form has three possible parameters: no split/all
four arms; aligned split with three arms; crossed split with three
arms. The equivalence t relabels outer slots and flip may exchange
the two split centers. -/
theorem canonical_config (C:Config)
    (h:(C.split=false ∧ (arms C).card=4)∨(C.split=true∧(arms C).card=3))
    (hs:C.split=true→(sides C).card=2) :
    ∃ (k:Fin 3) (t:Fin 4≃Fin 4) (flip:Bool),
      (∀ i,t (stdPair i)=C.pair (t i)) ∧
      (∀ i,C.arm (t i)=(standard k).arm i) ∧ C.split=(standard k).split ∧
      ((standard k).split=true→∀ i,C.side (t i)=((standard k).side i != flip)) := by
  rcases h with ⟨hsp,harm⟩|⟨hsp,harm⟩
  · obtain ⟨c,hc,hc'⟩:=choose_other C 0
    obtain ⟨t,_,_,_,_,ht⟩:=pair_coord C 0 c hc hc'
    refine ⟨0,t,false,ht,?_,?_,?_⟩
    · intro i;exact bool_all_true C harm _
    · exact hsp
    · intro h; simp [standard] at h
  · obtain ⟨a,harm⟩:=one_arm_missing C harm
    obtain ⟨c,hc,hc'⟩:=choose_other C a
    obtain ⟨t,h0,h1,h2,h3,ht⟩:=pair_coord C a c hc hc'
    have hcard := (side_coord_count C t).trans (hs hsp)
    have eq : (fun i=>C.side (t i)) = ![C.side a,C.side (C.pair a),C.side c,C.side (C.pair c)] := by
      funext i;fin_cases i <;> simp [h0,h1,h2,h3]
    have H := congrArg (fun F : Fin 4→Bool => (Finset.univ.filter fun i=>F i=true).card) eq
    have hcvec : (Finset.univ.filter (fun i=>(![C.side a,C.side (C.pair a),C.side c,C.side (C.pair c)]:Fin 4→Bool) i=true)).card=2 := H.symm.trans hcard
    have armok (k:Fin 3) (hk:k≠0) (T:Fin 4≃Fin 4) (h0:T 0=a) :
        ∀ i,C.arm (T i)=(standard k).arm i := by
      intro i
      have hiff:T i=a ↔ i=0 := by rw [←h0,T.injective.eq_iff]
      by_cases hi:i=0
      · simp [harm,standard,hk,hi,h0]
      · have hn:T i≠a:=fun h=>hi (hiff.mp h)
        simp [harm,standard,hk,bne,hi,hn]
    rcases two_sides_bits _ _ _ _ hcvec with ⟨e1,e2,e3⟩|⟨e1,(⟨e2,e3⟩|⟨e3,e2⟩)⟩
    · refine ⟨1,t,!C.side a,ht,armok 1 (by decide) t h0,hsp,?_⟩
      intro _ i
      fin_cases i <;> simp [standard,h0,h1,h2,h3, e1,e2,e3]
    · refine ⟨2,t,!C.side a,ht,armok 2 (by decide) t h0,hsp,?_⟩
      intro _ i
      have e1' : C.side (C.pair a)= !C.side a := by cases h:C.side a <;> cases h':C.side (C.pair a) <;> simp_all
      fin_cases i <;> simp [standard,h0,h1,h2,h3, e1',e2,e3]
    · have hc2:C.pair c≠a := by
        intro h;have e:=C.pair_inv c;rw [h] at e;exact hc' e.symm
      have hc2':C.pair c≠C.pair a := by
        intro h;have e:=congrArg C.pair h;rw [C.pair_inv,C.pair_inv] at e;exact hc e
      obtain ⟨T,H0,H1,H2,H3,HT⟩:=pair_coord C a (C.pair c) hc2 hc2'
      rw [C.pair_inv] at H3
      refine ⟨2,T,!C.side a,HT,armok 2 (by decide) T H0,hsp,?_⟩
      intro _ i
      have e1' : C.side (C.pair a)= !C.side a := by cases h:C.side a <;> cases h':C.side (C.pair a) <;> simp_all
      fin_cases i <;> simp [standard,H0,H1,H2,H3, e1',e2,e3]

#print axioms pair_coord
#print axioms one_arm_missing
#print axioms two_sides_bits
#print axioms canonical_config
end
end LovaszMin.ExactFiveGrowth
