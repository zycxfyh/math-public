import LovaszElevenPackedUpper
namespace LovaszMin.ElevenFastStats
open ElevenCount ElevenParity ElevenMasks ElevenFiniteSemantics ElevenPackedGroup BasisCatalog

def bdegree (s:Bool)(v:W) : Nat := if v=root s true∨v=root s false∨(s=true∧9≤v.val) then 1 else 2
def incident (v:W)(e:Edge) : Bool := e.1==v || e.2==v
def other (v:W)(e:Edge) : W := if e.1=v then e.2 else e.1
def fastDegree (s:Bool)(es:List Edge)(v:W) : Nat := bdegree s v+es.countP (incident v)
def fastLow (s p c:Bool)(m:Nat) : Nat :=
  let es:=edgesFrom s p c m
  (groupVertices s p c).countP (fun v=>decide (v≠root s true∧v≠root s false∧fastDegree s es v=2))
def fastOK (s p c:Bool)(m:Nat) : Bool :=
  let es:=edgesFrom s p c m
  (groupVertices s p c).all (fun v=>decide (2≤fastDegree s es v)) && decide (fastLow s p c m≤2)

theorem base_degree : ∀ s (v:W), degree (graph s []) v=bdegree s v:=by decide +kernel

noncomputable section
open Classical

theorem fastdegree_eq (s p c:Bool)(m:Nat)(v:W) :
    degree (groupGraph s p c m) v=fastDegree s (edgesFrom s p c m) v := by
  let es:=edgesFrom s p c m
  let N:=Finset.univ.filter fun w=> (groupGraph s p c m).adj v w=true
  let B:=Finset.univ.filter fun w=> (graph s []).adj v w=true
  let I:=(es.filter (incident v)).toFinset
  let X:=I.image (other v)
  have hn:es.Nodup:=(groups_order s p c).1.sublist (readMask_sublist _ _)
  have hi (e:Edge)(he:e∈I): e∈es∧(e.1=v∨e.2=v):=by
    simpa [I,incident] using (List.mem_toFinset.mp he)
  have hprop (e:Edge)(he:e∈es):e.1<e.2∧baseB s e.1 e.2=false:=by
    obtain ⟨a,b⟩:=e
    exact ⟨(edgesFrom_order he).1,(edgesFrom_order he).2.2.2⟩
  have hOther (e:Edge)(he:e∈I):other v e≠v∧((v,other v e)=e∨(other v e,v)=e) := by
    have h1:=hi e he
    have h2:=hprop e h1.1
    obtain ⟨a,b⟩:=e
    change a<b∧_ at h2
    have h1':a=v∨b=v:=h1.2
    rcases h1' with h|h
    · subst a
      exact ⟨by simpa [other] using (ne_of_gt h2.1),Or.inl (by simp [other])⟩
    · subst b
      have hne:a≠v:=ne_of_lt h2.1
      exact ⟨by simpa [other,hne] using hne,Or.inr (by simp [other,hne])⟩
  have hNX:N=B∪X:=by
    ext w
    simp only [N,B,X,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_image]
    unfold groupGraph
    rw [graph_adj_exact,graph_adj_exact]
    simp only [List.not_mem_nil,or_false]
    constructor
    · rintro ⟨hne,he|he|he⟩
      · exact Or.inl ⟨hne,he⟩
      · refine Or.inr ⟨(v,w),?_,by simp [other]⟩
        simp [I,incident,es,he]
      · refine Or.inr ⟨(w,v),?_,by simp [other,hne.symm]⟩
        simp [I,incident,es,he]
    · rintro (⟨hn,hb⟩|⟨e,he,rfl⟩)
      · exact ⟨hn,Or.inl hb⟩
      · obtain ⟨hne,heq⟩:=hOther e he
        refine ⟨hne.symm,Or.inr ?_⟩
        rcases heq with heq|heq
        · exact Or.inl (by rw [heq];exact (hi e he).1)
        · exact Or.inr (by rw [heq];exact (hi e he).1)
  have hdis:Disjoint B X:=by
    rw [Finset.disjoint_left]
    intro w hw hx
    have hB: (graph s []).adj v w=true:=(Finset.mem_filter.mp hw).2
    have hb:baseB s v w=true:=by simpa [graph_adj_exact] using (graph_adj_exact.mp hB).2
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
    have hf:baseB s e.1 e.2=false:=(hprop e (hi e he).1).2
    obtain ⟨_,hEq⟩:=hOther e he
    rcases hEq with hEq|hEq
    · have hc:=congrArg (fun x:Edge=>baseB s x.1 x.2) hEq
      change baseB s v (other v e)=baseB s e.1 e.2 at hc
      simp_all
    · have hc:=congrArg (fun x:Edge=>baseB s x.1 x.2) hEq
      change baseB s (other v e) v=baseB s e.1 e.2 at hc
      rw [base_symm] at hc
      simp_all
  have hinj:Set.InjOn (other v) (↑I:Set Edge):=by
    intro e he f hf heq
    obtain ⟨_,hE⟩:=hOther e he
    obtain ⟨_,hF⟩:=hOther f hf
    have h1: e.1<e.2:=(hprop e (hi e he).1).1
    have h2: f.1<f.2:=(hprop f (hi f hf).1).1
    rcases hE with hE|hE <;> rcases hF with hF|hF
    · exact hE.symm.trans (by rw [heq,hF])
    · have ha:v<other v e:=by rw [←hE] at h1; exact h1
      have hb:other v f<v:=by rw [←hF] at h2; exact h2
      exact False.elim (lt_asymm (heq ▸ ha) hb)
    · have ha:other v e<v:=by rw [←hE] at h1; exact h1
      have hb:v<other v f:=by rw [←hF] at h2; exact h2
      exact False.elim (lt_asymm (heq ▸ ha) hb)
    · exact hE.symm.trans (by rw [heq,hF])
  have hX:X.card=es.countP (incident v):=by
    unfold X I
    rw [Finset.card_image_of_injOn hinj,List.toFinset_card_of_nodup (hn.filter _),List.countP_eq_length_filter]
  have hB:B.card=bdegree s v:=by
    change (Finset.univ.filter (fun w=>(graph s []).adj v w=true)).card=_
    rw [←FourSmall.degree_eq_filter_card,base_degree]
  have hN:N.card=degree (groupGraph s p c m) v:=(FourSmall.degree_eq_filter_card _ _).symm
  rw [←hN,hNX,Finset.card_union_of_disjoint hdis,hB,hX]
  rfl

theorem fastlow_eq (s p c:Bool)(m:Nat) : fastLow s p c m=groupLow s p c m := by
  dsimp only [fastLow,groupLow]
  congr 1
  funext v
  rw [fastdegree_eq]

theorem fastok_eq (s p c:Bool)(m:Nat) : fastOK s p c m=groupOK s p c m := by
  dsimp only [fastOK,groupOK]
  rw [fastlow_eq]
  have h : ((groupVertices s p c).all (fun v=>decide (2≤fastDegree s (edgesFrom s p c m) v)))=
      ((groupVertices s p c).all (fun v=>decide (2≤degree (groupGraph s p c m) v))):=by
    congr 1;funext v;rw [fastdegree_eq]
  rw [h]
end

def fastGood (t:Table)(start count:Nat) : Bool := (List.range' start count).all (fun k=>let x:=t.entry k;
  (fastLow t.s t.p t.c x.mask==x.low)&&(groupCount t.s t.p t.c x.mask==x.count))
def fastBad (t:Table)(start count:Nat) : Bool := (List.range' start count).all (fun k=> !(fastOK t.s t.p t.c (t.bad.get k)))

theorem fastgood_sound {t:Table}{start count:Nat}(h:fastGood t start count=true)(k:Nat)(hk:start≤k∧k<start+count) :
    groupLow t.s t.p t.c (t.entry k).mask=(t.entry k).low∧groupCount t.s t.p t.c (t.entry k).mask=(t.entry k).count := by
  apply good_sound (t:=t) (start:=start) (count:=count) ?_ k hk
  have hh:fastGood t start count=checkGood t start count:=by simp [fastGood,checkGood,fastlow_eq]
  rwa [hh] at h

theorem fastbad_sound {t:Table}{start count:Nat}(h:fastBad t start count=true)(k:Nat)(hk:start≤k∧k<start+count) :
    groupOK t.s t.p t.c (t.bad.get k)=false := by
  apply bad_sound (t:=t) (start:=start) (count:=count) ?_ k hk
  have hh:fastBad t start count=checkBad t start count:=by simp [fastBad,checkBad,fastok_eq]
  rwa [hh] at h

#print axioms fastdegree_eq
#print axioms fastlow_eq
#print axioms fastok_eq
#print axioms fastgood_sound
#print axioms fastbad_sound
end LovaszMin.ElevenFastStats
