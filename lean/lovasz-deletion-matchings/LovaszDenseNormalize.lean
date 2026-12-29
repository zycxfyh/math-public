import LovaszDenseDomain

namespace LovaszMin.DenseColour
open Classical BasisCatalog MateEdgeCount LovaszDenseWitness
noncomputable section

theorem remaining_length_total (p:PatternIndex) (c:Option I) (r:I→V)
    (hr:∀i,r i∈rootsAt p c i):
    (remainingStubs p c r 0).length+(remainingStubs p c r 1).length+
    (remainingStubs p c r 2).length+(remainingStubs p c r 3).length=12 := by
  have h (i:I):(remainingStubs p c r i).length+(if c=some i then 0 else 1)=(stubs p c i).length:=by
    by_cases he:c=some i
    · have hz:r i=centralLabel:=by simpa [rootsAt,he] using hr i
      have hn:r i∉stubs p c i:=by rw [hz,mem_stubs,stub_centre]; simp [he]
      rw [remainingStubs,List.erase_of_not_mem hn,if_pos he,Nat.add_zero]
    · have hex:r i∈stubs p c i:=by
        have h':=hr i
        rw [rootsAt,if_neg he] at h'
        exact (List.mem_filter.mp h').1
      have hpos:=List.length_pos_of_mem hex
      simp only [remainingStubs,if_neg he,List.length_erase_of_mem hex]
      omega
  have ht:=stub_length_total p c
  have h0:=h 0; have h1:=h 1; have h2:=h 2; have h3:=h 3
  have hh : ∀ c:Option I,
      (if c=some 0 then 0 else 1)+(if c=some 1 then 0 else 1)+
      (if c=some 2 then 0 else 1)+(if c=some 3 then 0 else (1:Nat))=
        if c.isSome then 3 else 4:=by decide
  have hc:=hh c
  by_cases he:c.isSome=true
  · simp only [he,if_true] at ht hc
    omega
  · have he':c.isSome=false:=Bool.eq_false_iff.mpr he
    simp only [he',Bool.false_eq_true,if_false] at ht hc
    omega

theorem choose_pattern {g:Graph 13} {q:I→V} {M:I→V→V} (R:RingData g q M):
    ∃ p:PatternIndex,pattern p=R.colour := by
  have he (j:Fin 3):∃ k:Fin 3,
      (if k=0 then LovaszDenseCycleTypes.patternA (ringColour j)
        else if k=1 then LovaszDenseCycleTypes.patternB (ringColour j)
        else LovaszDenseCycleTypes.patternC (ringColour j))=R.colour j := by
    rcases R.pattern j with h|h|h
    · exact ⟨0,by simpa using h.symm⟩
    · exact ⟨1,by simpa using h.symm⟩
    · exact ⟨2,by simpa using h.symm⟩
  choose p hp using he
  exact ⟨p,funext hp⟩

def actualEdge {g:Graph 13} {q:I→V} {M:I→V→V} (R:RingData g q M) (e:Edge):E :=
  s(R.vertex e.left,R.vertex e.right)

def actualKey {g:Graph 13} {q:I→V} {M:I→V→V} (R:RingData g q M) (e:V×V):E :=
  s(R.vertex e.1,R.vertex e.2)

theorem actualKey_eq {g:Graph 13} {q:I→V} {M:I→V→V} (R:RingData g q M) (e:Edge):
    actualKey R (edgeKey e)=actualEdge R e := by
  unfold actualKey edgeKey actualEdge
  split
  · rfl
  · exact Sym2.eq_swap

theorem cycleEdge_mem (p:PatternIndex) (j:Fin 3) (k:Fin 4):
    (⟨ringLabel j k,ringLabel j (k+1),pattern p j k⟩:Edge)∈cycleEdges p :=
  List.mem_flatMap.mpr ⟨j,by simp,List.mem_map.mpr ⟨k,by simp,rfl⟩⟩

/-- The original labelled graph lies in the exact normalized row
domain. The native endpoint completeness of pairings is used once,
with no external enumeration assumption. -/
theorem normalized_row {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M)
    (R:RingData g q M) :
    ∃ (p:PatternIndex) (c:Option I) (row:Row),row∈rows p c ∧
      row.edges.length=18 ∧ (row.edges.map edgeKey).Nodup ∧
      (∀ i,R.vertex (row.roots i)=q i) ∧
      ∀ e∈row.edges,actualEdge R e∈F g q M e.colour := by
  obtain ⟨p,hp⟩:=choose_pattern R
  let c:=centreRoot R
  let r:I→V:=fun i=>R.vertex.symm (q i)
  have hr(i:I):R.vertex (r i)=q i:=R.vertex.apply_symm_apply _
  have hcent (i:I):c=some i↔r i=centralLabel := by
    rw [centreRoot_iff H R]
    exact ⟨fun h=>R.vertex.injective ((hr i).trans h.symm),fun h=>(congrArg R.vertex h).symm.trans (hr i)⟩
  have hroot (i:I):r i∈rootsAt p c i := by
    by_cases he:c=some i
    · simpa [rootsAt,he] using (hcent i).mp he
    · have hn:r i≠centralLabel:=fun h=>he ((hcent i).mpr h)
      rw [rootsAt,if_neg he]
      apply List.mem_filter.mpr
      refine ⟨(mem_stubs _ _ _ _).mpr ?_,by simpa using hn⟩
      rcases label_cover (r i) with ⟨j,k,hjk⟩|hjk
      · rw [hp,←hjk]
        exact root_on_ring_stub H R j k i ((congrArg R.vertex hjk).trans (hr i))
      · exact False.elim (hn hjk)
  have hremain (i:I)(x:V)(hx:x∈remainingStubs p c r i):
      stub R.colour c i x ∧ R.vertex x≠q i:=by
    obtain ⟨hs,hn⟩:= (mem_remaining_stubs _ _ _ _ _).mp hx
    exact ⟨hp ▸ hs,fun h=>hn (R.vertex.injective (h.trans (hr i).symm))⟩
  have hclosed (i:I)(x:V)(hx:x∈remainingStubs p c r i):
      transported R i x∈remainingStubs p c r i ∧ transported R i x≠x ∧
       transported R i (transported R i x)=x := by
    obtain ⟨hs,hn⟩:=hremain i x hx
    obtain ⟨hn',hroot',hs',_⟩:=stub_mate H R hs hn
    exact ⟨(mem_remaining_stubs _ _ _ _ _).mpr ⟨hp.symm ▸ hs',fun h=>hroot' ((congrArg R.vertex h).trans (hr i))⟩,
      hn',transported_involutive H R i x⟩
  choose B hB hres hcov using fun i:I=>pairings_complete (transported R i)
    (remainingStubs p c r i) ((stubs_nodup _ _ _).erase _) (hclosed i)
  let L (i:I):List Edge := (B i).map fun e=>⟨e.1,e.2,i⟩
  let A := cycleEdges p ++ L 0 ++ L 1 ++ L 2 ++ L 3
  have hLm (i:I):L i∈pairsAt p c r i:=List.mem_map.mpr ⟨B i,hB i,rfl⟩
  have hlen (i:I):2*(L i).length=(remainingStubs p c r i).length:=by
    simpa [L] using pairings_length _ _ (hB i)
  have hA:A.length=18:=by
    simp only [A,List.length_append,pattern_length]
    have h:=remaining_length_total p c r hroot
    have h0:=hlen 0;have h1:=hlen 1;have h2:=hlen 2;have h3:=hlen 3
    omega
  have haCycle (e:Edge)(he:e∈cycleEdges p):actualEdge R e∈F g q M e.colour:=by
    obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp he
    obtain ⟨k,_,rfl⟩:=List.mem_map.mp hj
    simpa [actualEdge,hp] using R.actual j k
  have haPair (i:I)(e:Edge)(he:e∈L i):actualEdge R e∈F g q M e.colour:=by
    obtain ⟨⟨a,b⟩,hab,rfl⟩:=List.mem_map.mp he
    obtain ⟨ha,hb⟩:=pairings_member_endpoints (hB i) hab
    obtain ⟨hs,hn⟩:=hremain i a ha
    have hh:transported R i a=b:=(hres i a b hab).1
    have hx: s(R.vertex a,R.vertex (transported R i a))∈F g q M i:=(stub_mate H R hs hn).2.2.2
    rw [hh] at hx
    exact hx
  have hActual (e:Edge)(he:e∈A):actualEdge R e∈F g q M e.colour:=by
    simp only [A,List.mem_append] at he
    rcases he with ((((h|h)|h)|h)|h)
    · exact haCycle e h
    · exact haPair 0 e h
    · exact haPair 1 e h
    · exact haPair 2 e h
    · exact haPair 3 e h
  have hmemC (e:Edge)(he:e∈cycleEdges p):e∈A:=by simp [A,he]
  have hmemL (i:I)(e:Edge)(he:e∈L i):e∈A:=by
    fin_cases i
    · change e∈L 0 at he; simp [A,he]
    · change e∈L 1 at he; simp [A,he]
    · change e∈L 2 at he; simp [A,he]
    · change e∈L 3 at he; simp [A,he]
  -- Every true original edge belongs to one of the 12 cycle edges
  -- or to the stub matching of its unique forced colour.
  have hcover:(decode g).edgeFinset⊆(A.map (actualEdge R)).toFinset:=by
    intro ed he
    obtain ⟨a,b⟩:=ed
    have had:g.adj a b=true:=SimpleGraph.mem_edgeFinset.mp he
    have hab:a≠b:=by intro h; rw [←h,g.loopless] at had; contradiction
    obtain ⟨i,hi,_⟩:=force_label H had
    let x:=R.vertex.symm a
    have hx:R.vertex x=a:=R.vertex.apply_symm_apply _
    have hn:a≠q i:=force_not_root H hab hi
    have hmate:=force_mate H hab hi
    have hstub_or_cycle : stub R.colour c i x ∨
        ∃ e∈cycleEdges p,actualEdge R e=s(a,b) := by
      rcases label_cover x with ⟨j,k,hjk⟩|hz
      · have ha:R.vertex (ringLabel j k)=a:=(congrArg R.vertex hjk).trans hx
        by_cases hf:i=R.colour j k
        · right
          let e:Edge:=⟨ringLabel j k,ringLabel j (k+1),pattern p j k⟩
          have he':s(a,R.vertex (ringLabel j (k+1)))∈F g q M i:=by rw [←ha,hf]; exact R.actual j k
          have hn':a≠R.vertex (ringLabel j (k+1)):=by
            intro hh
            have hg:=force_adj H he'
            rw [←hh,g.loopless] at hg
            contradiction
          have hb: R.vertex (ringLabel j (k+1))=b :=
            (force_mate H hn' he').symm.trans hmate
          exact ⟨e,cycleEdge_mem p j k,by simp [e,actualEdge,ha,hb]⟩
        · by_cases hf':i=R.colour j (k-1)
          · right
            let e:Edge:=⟨ringLabel j (k-1),ringLabel j ((k-1)+1),pattern p j (k-1)⟩
            have hprev:∀ k:Fin 4,k-1+1=k:=by decide
            have he':s(a,R.vertex (ringLabel j (k-1)))∈F g q M i:=by rw [←ha,hf']; exact ring_prev R j k
            have hn':a≠R.vertex (ringLabel j (k-1)):=by
              intro hh
              have hg:=force_adj H he'
              rw [←hh,g.loopless] at hg
              contradiction
            have hb: R.vertex (ringLabel j (k-1))=b :=
              (force_mate H hn' he').symm.trans hmate
            exact ⟨e,cycleEdge_mem p j (k-1),by simp [e,actualEdge,hprev,ha,hb,Sym2.eq_swap]⟩
          · left
            rw [←hjk]
            refine (stub_ring _ _ _ _ _).mpr ⟨?_,hf,hf'⟩
            intro h
            have hpr:i∈present g q M (R.vertex (ringLabel j k)):=by rw [ha]; exact present_iff.mpr ⟨b,hi⟩
            exact (residual_iff.mp (ring_mem R j k)).2 (h ▸ hpr)
      · left
        rw [hz]
        exact (stub_centre _ _ _).mpr (fun h=>hn (hx.symm.trans ((congrArg R.vertex hz).trans ((centreRoot_iff H R i).mp h))))
    obtain ⟨e,hem,hee⟩ : ∃ e∈A,actualEdge R e=s(a,b) := by
      rcases hstub_or_cycle with hs|⟨e,he',he''⟩
      · have hnr:x≠r i:=fun h=>hn (hx.symm.trans ((congrArg R.vertex h).trans (hr i)))
        have hem:x∈remainingStubs p c r i:=(mem_remaining_stubs _ _ _ _ _).mpr ⟨hp.symm ▸ hs,hnr⟩
        obtain ⟨u,v,hu,hxuv⟩:=hcov i x hem
        let e:Edge:=⟨u,v,i⟩
        have hel:e∈L i:=List.mem_map.mpr ⟨(u,v),hu,rfl⟩
        refine ⟨e,hmemL i e hel,?_⟩
        rcases hxuv with h|h
        · have hu':R.vertex u=a:=(congrArg R.vertex h).symm.trans hx
          have hv':R.vertex v=b:=by rw [←(hres i u v hu).1]; simp [transported,hu',hmate]
          simp [e,actualEdge,hu',hv']
        · have hv':R.vertex v=a:=(congrArg R.vertex h).symm.trans hx
          have hu':R.vertex u=b:=by rw [←(hres i u v hu).2]; simp [transported,hv',hmate]
          simp [e,actualEdge,hu',hv',Sym2.eq_swap]
      · exact ⟨e,hmemC e he',he''⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,hem,hee⟩)
  have hkcover:(decode g).edgeFinset⊆(A.map edgeKey).toFinset.image (actualKey R):=by
    intro ed he
    obtain ⟨e,hem,hee⟩:=List.mem_map.mp (List.mem_toFinset.mp (hcover he))
    exact Finset.mem_image.mpr ⟨edgeKey e,List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,hem,rfl⟩),(actualKey_eq R e).trans hee⟩
  have hlow:18≤(A.map edgeKey).toFinset.card:=by
    rw [←H.edges]
    exact (Finset.card_le_card hkcover).trans Finset.card_image_le
  have hcard:(A.map edgeKey).toFinset.card=(A.map edgeKey).length:=by
    have hle:=List.toFinset_card_le (A.map edgeKey)
    simp only [List.length_map,hA] at hle ⊢
    omega
  have hnodup:(A.map edgeKey).Nodup:=
    Multiset.toFinset_card_eq_card_iff_nodup.mp hcard
  have hgood:rowGood A=true:=by simp [rowGood,hA,hnodup]
  have hrow: (⟨r,A⟩:Row)∈rows p c:=by
    apply List.mem_flatMap.mpr
    refine ⟨r,root_choices_complete p c r hroot,?_⟩
    unfold rowsForRoots
    apply List.mem_filterMap.mpr
    refine ⟨A,List.mem_flatMap.mpr ⟨L 0,hLm 0,List.mem_flatMap.mpr ⟨L 1,hLm 1,
      List.mem_flatMap.mpr ⟨L 2,hLm 2,List.mem_map.mpr ⟨L 3,hLm 3,rfl⟩⟩⟩⟩,?_⟩
    simp [hgood]
  exact ⟨p,c,⟨r,A⟩,hrow,hA,hnodup,hr,hActual⟩

#print axioms remaining_length_total
#print axioms normalized_row
end
end LovaszMin.DenseColour
