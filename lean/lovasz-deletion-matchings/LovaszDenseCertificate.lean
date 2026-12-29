import LovaszDenseNormalize

namespace LovaszMin.DenseColour
open Classical BasisCatalog MateEdgeCount LovaszDenseWitness
noncomputable section

theorem forced_essential {g:Graph 13} {q:I→V} {M:I→V→V} {a b:V} {i:I}
    (hf:s(a,b)∈F g q M i):¬Perfect (removeEdge g a b) (some (q i)) := by
  obtain ⟨v,hv,he⟩:=Finset.mem_image.mp hf
  have h:¬Perfect (removeEdge g v (M i v)) (some (q i)):=(Finset.mem_filter.mp hv).2.2
  rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩
  · rwa [hb,ha] at h
  · have hswap:removeEdge g b a=removeEdge g a b:=by
      apply graph_ext
      intro x y
      simp only [removeEdge]
      simp [or_comm]
    rwa [hb,ha,hswap] at h

def mappedEdge (e:V≃V) (E:EdgeId→Edge) (i:EdgeId) : Edge :=
    ⟨e (E i).left,e (E i).right,(E i).colour⟩

theorem check_lift (e:V≃V) (E:EdgeId→Edge) (r:I→V) (w:Nat)
    (h:LovaszDenseWitness.check E r w=true):LovaszDenseWitness.check (mappedEdge e E) (e∘r) w=true := by
  have ⟨⟨hc,hl,hcover⟩,hreason⟩:=check_sound E r w h
  apply decide_eq_true
  refine ⟨⟨hc,?_,?_⟩,?_⟩
  · intro i hi
    exact fun he=>hl i hi (e.injective he)
  · intro x
    let y:=e.symm x
    have he:e y=x:=e.apply_symm_apply _
    have hset:(chosen w).filter (incident (mappedEdge e E) x)=
        (chosen w).filter (incident E y):=by
      ext i
      simp only [Finset.mem_filter,incident,mappedEdge]
      rw [←he]
      simp [e.injective.eq_iff]
    rw [hset,hcover]
    by_cases hh:y=r (rootIndex w)
    · have hx:x=e (r (rootIndex w)):=he.symm.trans (congrArg e hh)
      simp [hh,Function.comp_apply,hx]
    · have hx:x≠e (r (rootIndex w)):=fun h=>hh (e.injective (he.trans h))
      simp [hh,Function.comp_apply,hx]
  · simpa [reason,mappedEdge] using hreason

theorem edgeAt_mem (row:Row) (hlen:row.edges.length=18) (i:EdgeId):
    edgeAt row i∈row.edges := by
  have hi:i.val<row.edges.length:=by rw [hlen];exact i.isLt
  simp only [edgeAt,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi

theorem edgeAt_inj (row:Row) (hlen:row.edges.length=18) (hnd:(row.edges.map edgeKey).Nodup)
    (e:V≃V): Function.Injective (fun i:EdgeId=>s((mappedEdge e (edgeAt row) i).left,(mappedEdge e (edgeAt row) i).right)) := by
  intro i j hh
  have h:edgeKey (edgeAt row i)=edgeKey (edgeAt row j):=by
    apply edgeKey_of_sym
    rcases Sym2.eq_iff.mp hh with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl ⟨e.injective h1,e.injective h2⟩
    · exact Or.inr ⟨e.injective h1,e.injective h2⟩
  have hi:i.val<row.edges.length:=by rw [hlen];exact i.isLt
  have hj:j.val<row.edges.length:=by rw [hlen];exact j.isLt
  have hi':i.val<(row.edges.map edgeKey).length:=by simpa using hi
  have hj':j.val<(row.edges.map edgeKey).length:=by simpa using hj
  apply Fin.ext
  apply (List.nodup_iff_eq_of_getElem_eq.mp hnd) i.val j.val hi' hj'
  simp only [List.getElem_map]
  simpa [edgeAt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using h

/-- One valid normalized word for every actual row of the exact domain
suffices for a contradiction in the original arbitrary graph. -/
theorem no_coloured_of_certificates
    (hcheck:∀ p c row,row∈rows p c→∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true)
    {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M):False := by
  obtain ⟨R⟩:=ring_data H
  obtain ⟨p,c,row,hrow,hlen,hnd,hr,hF⟩:=normalized_row H R
  obtain ⟨w,hw⟩:=hcheck p c row hrow
  let E':EdgeId→Edge:=mappedEdge R.vertex (edgeAt row)
  have hroot:R.vertex∘row.roots=q:=funext hr
  have hw':LovaszDenseWitness.check E' q w=true:=by
    rw [←hroot]
    exact check_lift R.vertex (edgeAt row) row.roots w hw
  have hf (i:EdgeId):s((E' i).left,(E' i).right)∈F g q M (E' i).colour:=
    hF _ (edgeAt_mem row hlen i)
  have hE (i:EdgeId):g.adj (E' i).left (E' i).right=true:=force_adj H (hf i)
  have hz(i:EdgeId)(he:M 0 (E' i).left=(E' i).right):(E' i).colour=0:=by
    have hn:(E' i).left≠(E' i).right:=by
      intro he'
      have he:=hE i
      rw [he',g.loopless] at he
      contradiction
    exact (force_label H (hE i)).unique (hf i) (by
      rw [force_all_zero H]
      exact (mateEdges_mem_iff (mate_involution (H.valid 0)) _ _ hn).mpr he)
  rcases word_refutes E' q w hw' hE (edgeAt_inj row hlen hnd R.vertex) (M 0) hz with
      ⟨m,hm,hne⟩|⟨i,hm⟩
  · exact hne (H.unique_zero m hm)
  · exact forced_essential (hf i) hm

#print axioms forced_essential
#print axioms check_lift
#print axioms edgeAt_inj
#print axioms no_coloured_of_certificates
end
end LovaszMin.DenseColour
