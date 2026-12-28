import LovaszElevenFiniteSemantics
namespace LovaszMin.ElevenCandidateSemantics
open ElevenCount ElevenParity ElevenNormalized ElevenMasks ElevenFiniteSemantics BasisCatalog

def baseList (s:Bool) : List Edge := (List.finRange 11).flatMap (fun a=>((List.finRange 11).filter (fun b=>decide (a<b)&&baseB s a b)).map (fun b=>(a,b)))
theorem baseList_ok : ∀ s,(baseList s).Nodup∧(baseList s).length=baseCount s∧
    ∀ a b:W,(a,b)∈baseList s↔a<b∧baseB s a b=true := by decide +kernel

def candidateOK (s:Bool)(al ac bl bc:Nat) : Bool := decide (al+bl≤2∧15≤baseCount s+ac+bc∧baseCount s+ac+bc≤20)
noncomputable section
open Classical

def canonEdges (G:Graph 11) : Finset Edge := Finset.univ.filter (fun x=>x.1<x.2∧G.adj x.1 x.2=true)

theorem canon_count (G:Graph 11) : (canonEdges G).card=(decode G).edgeFinset.card := by
  let f:=fun e:Edge=>s(e.1,e.2)
  have he:(canonEdges G).image f=(decode G).edgeFinset:=by
    ext ed
    obtain ⟨a,b⟩:=ed
    constructor
    · intro he
      obtain ⟨⟨x,y⟩,hm,hh⟩:=Finset.mem_image.mp he
      have hg: G.adj x y=true:=(Finset.mem_filter.mp hm).2.2
      rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact SimpleGraph.mem_edgeFinset.mpr hg
      · exact SimpleGraph.mem_edgeFinset.mpr (adj_symm hg)
    · intro he
      have hg:G.adj a b=true:=SimpleGraph.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne (adj_ne hg) with hab|hab
      · exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,hg⟩,rfl⟩
      · exact Finset.mem_image.mpr ⟨(b,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,adj_symm hg⟩,Sym2.eq_swap⟩
  have hi:Set.InjOn f (↑(canonEdges G) : Set Edge):=by
    intro a ha b hb he
    have hA: a.1<a.2:=(Finset.mem_filter.mp ha).2.1
    have hB: b.1<b.2:=(Finset.mem_filter.mp hb).2.1
    rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Prod.ext h1 h2
    · rw [h1,h2] at hA
      exact False.elim (lt_asymm hA hB)
  rw [←he,Finset.card_image_of_injOn hi]

theorem edge_total {G:Graph 11}{s p:Bool}{r:Test→W}{M:Test→W→W}(h:Normalized s p G r M) :
    (decode G).edgeFinset.card=baseCount s+groupCount s p false (groupMask G s p false)+groupCount s p true (groupMask G s p true) := by
  let A:=(baseList s).toFinset
  let B:=(edgesFrom s p false (groupMask G s p false)).toFinset
  let C:=(edgesFrom s p true (groupMask G s p true)).toFinset
  have he:canonEdges G=A∪B∪C:=by
    ext e
    obtain ⟨a,b⟩:=e
    simp only [canonEdges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,A,B,C,List.mem_toFinset]
    constructor
    · rintro ⟨ho,hg⟩
      cases hb:baseB s a b
      · have hc:=h.parity a b hg hb
        cases ha:color s p a
        · exact Or.inl (Or.inr (edgesFrom_actual.mpr ⟨ho,ha,hc▸ha,hb,hg⟩))
        · exact Or.inr (edgesFrom_actual.mpr ⟨ho,ha,hc▸ha,hb,hg⟩)
      · exact Or.inl (Or.inl ((baseList_ok s).2.2 a b |>.mpr ⟨ho,hb⟩))
    · rintro ((he|he)|he)
      · obtain ⟨ho,hb⟩:= (baseList_ok s).2.2 a b |>.mp he
        exact ⟨ho,h.base a b hb⟩
      · have hh:=edgesFrom_actual.mp he; exact ⟨hh.1,hh.2.2.2.2⟩
      · have hh:=edgesFrom_actual.mp he; exact ⟨hh.1,hh.2.2.2.2⟩
  have hdAB:Disjoint A B:=by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ ha hb
    have ha':(a,b)∈baseList s:=List.mem_toFinset.mp ha
    have hb':(a,b)∈edgesFrom s p false (groupMask G s p false):=List.mem_toFinset.mp hb
    have he:baseB s a b=true:=((baseList_ok s).2.2 a b |>.mp ha').2
    have hf:baseB s a b=false:=(edgesFrom_order hb').2.2.2
    simp_all
  have hdABC:Disjoint (A∪B) C:=by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ hab hc
    have hc':(a,b)∈edgesFrom s p true (groupMask G s p true):=List.mem_toFinset.mp hc
    rcases Finset.mem_union.mp hab with ha|hb
    · have ha':(a,b)∈baseList s:=List.mem_toFinset.mp ha
      have he:baseB s a b=true:=((baseList_ok s).2.2 a b |>.mp ha').2
      have hf:baseB s a b=false:=(edgesFrom_order hc').2.2.2
      simp_all
    · have hb':(a,b)∈edgesFrom s p false (groupMask G s p false):=List.mem_toFinset.mp hb
      have he:color s p a=false:=(edgesFrom_order hb').2.1
      have hf:color s p a=true:=(edgesFrom_order hc').2.1
      simp_all
  have hn (c:Bool):(edgesFrom s p c (groupMask G s p c)).Nodup:=
    (groups_order s p c).1.sublist (readMask_sublist _ _)
  have hA:A.card=baseCount s:=by change (baseList s).toFinset.card=baseCount s; rw [List.toFinset_card_of_nodup (baseList_ok s).1,(baseList_ok s).2.1]
  have hB:B.card=groupCount s p false (groupMask G s p false):=List.toFinset_card_of_nodup (hn false)
  have hC:C.card=groupCount s p true (groupMask G s p true):=List.toFinset_card_of_nodup (hn true)
  rw [←canon_count,he,Finset.card_union_of_disjoint hdABC,Finset.card_union_of_disjoint hdAB,hA,hB,hC]

theorem compatibility_actual {G:Graph 11}{s p:Bool}{r:Test→W}{M:Test→W→W}(h:Normalized s p G r M) :
    candidateOK s (groupLow s p false (groupMask G s p false)) (groupCount s p false (groupMask G s p false))
      (groupLow s p true (groupMask G s p true)) (groupCount s p true (groupMask G s p true))=true := by
  have he:=edge_total h
  have hmin:=h.edgeMin
  have hmax:=h.edgeMax
  simp only [candidateOK,decide_eq_true_eq]
  exact ⟨total_low h,by omega,by omega⟩

#print axioms canon_count
#print axioms edge_total
#print axioms compatibility_actual
end
end LovaszMin.ElevenCandidateSemantics
