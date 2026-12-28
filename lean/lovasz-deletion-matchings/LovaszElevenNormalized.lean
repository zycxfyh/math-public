import LovaszElevenParityBridge
import LovaszFourNineUnionFast
namespace LovaszMin.ElevenNormalized
open ElevenCount ElevenPair ElevenCoordinates ElevenParity BasisCatalog FourGenericPrune FourSmallGeneral

open Classical
noncomputable section

structure Normalized (s p:Bool)(G:Graph 11)(r:Test→W)(M:Test→W→W) : Prop where
  longColor : s=false→p=false
  roots : Function.Injective r
  start : r 0=root s true
  finalRoot : r 1=root s false
  otherOrder : r 2<r 3
  matching : ∀ i,Matching G (some (r i)) (M i)
  minimal : MinimalT G (some∘r)
  degreeMin : ∀ v,2≤degree G v
  degreeHigh : ∀ v,(∀ i,v≠r i)→3≤degree G v
  degreeRoot : ∀ i,degree G (r i)≤3
  edgeMin : 15≤(decode G).edgeFinset.card
  edgeMax : (decode G).edgeFinset.card≤20
  base : ∀ a b,baseB s a b=true→G.adj a b=true
  uniqueBase : ∀ c m,Matching G (some (root s c)) m→m=baseMate s c
  parity : ∀ a b,G.adj a b=true→baseB s a b=false→color s p a=color s p b
  rest : ∀ a b,G.adj a b=true→baseB s a b=false→M 2 a=b∨M 3 a=b

theorem relabel_degree (e:Equiv.Perm W)(g:Graph 11)(v:W) :
    degree (encode e.symm (decode g)) v=degree g (e v) := by
  have h:=degree_transport e.symm (decode g) (e v)
  have h':=degree_transport (Equiv.refl W) (decode g) (e v)
  simp only [Equiv.symm_apply_apply] at h
  exact h.trans (by simpa [encode_decode] using h'.symm)

theorem relabel_minimal (e:Equiv.Perm W){g:Graph 11}{q:Test→W}
    (h:MinimalT g (some∘q)) : MinimalT (encode e.symm (decode g)) (some∘(e.symm∘q)) := by
  intro a b he
  obtain ⟨i,hi⟩:=h (e a) (e b) ((encode_relabel_adj e g _ _).mp he)
  refine ⟨i,?_⟩
  intro hp
  let G:=nativeRemove (decode g) (e a) (e b)
  let Z:Finset W:={q i}
  have hn:NativePerfect G Z:=by
    apply (pairing_transport e.symm G Z (some (e.symm (q i))) (by intro v;simp [Z,eq_comm])).mpr
    simpa [G,encode_remove] using hp
  have hg:=(pairing_transport (Equiv.refl W) G Z (some (q i)) (by intro v;simp [Z,eq_comm])).mp hn
  exact hi (by simpa [G,encode_remove,encode_decode] using hg)

theorem other_indices : ∀ i j:Test,i≠j→∃ k l:Test,k≠l∧k≠i∧k≠j∧l≠i∧l≠j∧
    ∀ t:Test,t=i∨t=j∨t=k∨t=l := by decide +kernel

theorem base_mate_edge : ∀ (s c:Bool)(a:W),a≠root s c→baseB s a (baseMate s c a)=true := by decide +kernel

theorem normalized_of_bad (g:Graph 11)(ds:Test→Option W)
    (ha:AdmissibleT g ds)(hm:MinimalT g ds)(hh:5≤(High g).card) :
    ∃ s p G r M,Normalized s p G r M := by
  obtain ⟨q,hq0,hq,hhigh,hpos⟩:=SevenResidual.eleven_bad_has_high_structure g ds ha hm hh
  have hqeq : ds=some∘q:=hq0
  subst ds
  choose ms hM using ha
  obtain ⟨i,j,hij,hi,hj,hsmall⟩:=unique_pair_small_overlap hM hm hhigh hpos
  obtain ⟨e,L,hshape⟩:=pair_coordinates hM hq hij hi hsmall
  have hL:=hshape.1
  let s:Bool:=L==9
  have hlen:len s=L:=by rcases hL with rfl|rfl <;> decide
  have hshape':CoordShape q ms i j e (len s):=by rwa [hlen]
  let G:=encode e.symm (decode g)
  have hb:=base_actual hM hshape'
  have hu:=unique_base hM hi hj hshape'
  have hdp:∀ v,2≤degree G v:=fun v=>by rw [relabel_degree];exact hpos (e v)
  obtain ⟨p,hpc,hpar⟩:=parity_profile hb hu hdp
  obtain ⟨k,l,hkl,hki,hkj,hli,hlj,hall⟩:=other_indices i j hij
  have horder:e.symm (q k)≠e.symm (q l):=fun h=>hkl (hq (e.symm.injective h))
  let X:=if e.symm (q k)<e.symm (q l) then k else l
  let Y:=if e.symm (q k)<e.symm (q l) then l else k
  have hord:e.symm (q X)<e.symm (q Y):=by
    dsimp [X,Y]
    split
    · assumption
    · exact lt_of_le_of_ne (le_of_not_gt (by assumption)) horder.symm
  let f:Test→Test:=![j,i,X,Y]
  have hsurj:Function.Surjective f:=by
    intro t
    rcases hall t with ht|ht|ht|ht
    · subst t; exact ⟨1,rfl⟩
    · subst t; exact ⟨0,rfl⟩
    · subst t
      by_cases h:e.symm (q k)<e.symm (q l)
      · exact ⟨2,by simp [f,X,h]⟩
      · exact ⟨3,by simp [f,Y,h]⟩
    · subst t
      by_cases h:e.symm (q k)<e.symm (q l)
      · exact ⟨3,by simp [f,Y,h]⟩
      · exact ⟨2,by simp [f,X,h]⟩
  have hfinj := Finite.injective_iff_surjective.mpr hsurj
  let r:=e.symm∘q∘f
  let M:=fun t=>labelMate e (ms (f t))
  have hr:Function.Injective r:= e.symm.injective.comp (hq.comp hfinj)
  have hmG:MinimalT G (some∘r):=by
    intro a b he
    obtain ⟨t,ht⟩:=relabel_minimal e hm a b he
    obtain ⟨v,hv⟩:=hsurj t
    exact ⟨v,by simpa [r,Function.comp_def,hv] using ht⟩
  have hMG:∀ t,Matching G (some (r t)) (M t):=fun t=>relabel_matching e (hM (f t))
  have hstart:r 0=root s true:=by
    apply e.injective
    simpa [r,f] using (root_actual hshape' true).symm
  have hfinal:r 1=root s false:=by
    apply e.injective
    simpa [r,f] using (root_actual hshape' false).symm
  have hhighG:∀ v,(∀ t,v≠r t)→3≤degree G v:=by
    intro v hv
    rw [relabel_degree]
    apply hhigh
    intro t he
    obtain ⟨w,hw⟩:=hsurj t
    exact hv w (by simp [r,hw,←he])
  have hrootG:∀ t,degree G (r t)≤3:=by
    intro t
    have hh:=neighbors_le_tests (fun k=>⟨M k,hMG k⟩) hmG (r t)
    by_contra! h
    have h4:degree G (r t)=4:=by omega
    exact degree_four_not_deleted hmG hMG h4 t rfl
  have hmax:(decode G).edgeFinset.card≤20:=by
    rw [selected_exact hmG hMG]
    apply (FourNineUnique.fourUnion_card_le _).trans
    have he (t:Test):(selectedEdges (M t)).card=5:=selected_card (hMG t)
    simp [he]
  have heq0:M 0=baseMate s true:=hu true (M 0) (by simpa [hstart] using hMG 0)
  have heq1:M 1=baseMate s false:=hu false (M 1) (by simpa [hfinal] using hMG 1)
  refine ⟨s,p,G,r,M,hpc,hr,hstart,hfinal,?_,hMG,hmG,hdp,hhighG,hrootG,
    edges_lower hhighG hdp,hmax,hb,hu,hpar,?_⟩
  · exact hord
  · intro a b he hbase
    obtain ⟨t,ht⟩:=matched_partner_coverT hmG M hMG a b he
    have hnot:a≠b:=adj_ne he
    fin_cases t
    · have hne:a≠root s true:=by
        intro h
        have hf: M 0 a=a:=(hMG 0).1 _ (by simp [hstart,h])
        exact hnot (hf.symm.trans ht)
      have hp:=base_mate_edge s true a hne
      change M 0 a=b at ht
      rw [heq0] at ht
      rw [ht] at hp
      simp_all
    · have hne:a≠root s false:=by
        intro h
        have hf: M 1 a=a:=(hMG 1).1 _ (by simp [hfinal,h])
        exact hnot (hf.symm.trans ht)
      have hp:=base_mate_edge s false a hne
      change M 1 a=b at ht
      rw [heq1] at ht
      rw [ht] at hp
      simp_all
    · exact Or.inl ht
    · exact Or.inr ht

#print axioms normalized_of_bad
end
end LovaszMin.ElevenNormalized
