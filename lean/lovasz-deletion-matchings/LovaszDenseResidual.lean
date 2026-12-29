import LovaszDenseColour

namespace LovaszMin.DenseColour
open Classical BasisCatalog MateEdgeCount FourSmallGeneral FourGenericContractionDegree
noncomputable section

def present (g:Graph 13) (q:I→V) (M:I→V→V) (v:V) : Finset I :=
  Finset.univ.filter (fun i=>∃ u,s(v,u)∈F g q M i)

def used (g:Graph 13) (q:I→V) (M:I→V→V) (i:I) : Finset V :=
  Finset.univ.filter (fun v=>i∈present g q M v)

def residual (g:Graph 13) (q:I→V) (M:I→V→V) (i:I) : Finset V :=
  (used g q M i)ᶜ.erase (q i)

theorem force_adj {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M)
    {i:I} {a b:V} (h:s(a,b)∈F g q M i):g.adj a b=true :=
  SimpleGraph.mem_edgeFinset.mp (matching_edges_subset (H.valid i) (forced_subset h))

theorem present_iff {g:Graph 13} {q:I→V} {M:I→V→V} {v:V} {i:I} :
    i∈present g q M v↔∃u,s(v,u)∈F g q M i := by simp [present]

theorem used_iff {g:Graph 13} {q:I→V} {M:I→V→V} {v:V} {i:I} :
    v∈used g q M i↔i∈present g q M v := by simp [used]

theorem present_no_root {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M) (i:I) :
    i∉present g q M (q i) := by
  intro h
  obtain ⟨u,hu⟩:=present_iff.mp h
  have he:=force_adj H hu
  have hn:q i≠u:=by intro h; rw [←h,g.loopless] at he; contradiction
  exact force_not_root H hn hu rfl

theorem used_closed {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M)
    (i:I) {v:V} (hv:v∈used g q M i) :
    M i v∈used g q M i ∧ v≠q i ∧ M i v≠v := by
  obtain ⟨u,hu⟩:=present_iff.mp (used_iff.mp hv)
  have had:=force_adj H hu
  have hn:v≠u:=by intro he; rw [←he,g.loopless] at had; contradiction
  have he:=force_mate H hn hu
  refine ⟨used_iff.mpr (present_iff.mpr ⟨v,?_⟩),force_not_root H hn hu,?_⟩
  · rwa [he,Sym2.eq_swap]
  · exact fun h=>hn (h.symm.trans he)

theorem used_card {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M) (i:I) :
    (used g q M i).card=2*(F g q M i).card := by
  let U:=used g q M i
  have hclosed:∀v∈U,M i v∈U:=fun v hv=>(used_closed H i hv).1
  have hcount:=mateEdgesOn_card U (M i) (mate_involution (H.valid i)) hclosed
  have hfix:(U.filter fun v=>M i v≠v)=U := by
    ext v
    exact ⟨fun h=>(Finset.mem_filter.mp h).1,fun h=>Finset.mem_filter.mpr ⟨h,(used_closed H i h).2.2⟩⟩
  have he:mateEdgesOn U (M i)=F g q M i := by
    ext ed
    obtain ⟨a,b⟩:=ed
    by_cases hab:a=b
    · subst b
      constructor
      · intro h
        obtain ⟨v,hv,hv'⟩:=Finset.mem_image.mp h
        have hl:v<M i v:=(Finset.mem_filter.mp hv).2
        rcases Sym2.eq_iff.mp hv' with ⟨h1,h2⟩|⟨h1,h2⟩ <;> exact False.elim (lt_irrefl _ (h1 ▸ (h2 ▸ hl)))
      · intro h
        have he:=force_adj H h
        rw [g.loopless] at he
        contradiction
    · rw [mateEdgesOn_mem_iff (mate_involution (H.valid i)) hclosed _ _ hab]
      constructor
      · rintro ⟨hU,hm⟩
        obtain ⟨u,hu⟩:=present_iff.mp (used_iff.mp hU)
        have had:=force_adj H hu
        have hne:a≠u:=by intro h; rw [←h,g.loopless] at had; contradiction
        have hue:=force_mate H hne hu
        rwa [←hm,hue]
      · intro h
        exact ⟨used_iff.mpr (present_iff.mpr ⟨b,h⟩),force_mate H hab h⟩
  rw [hfix,he] at hcount
  exact hcount.symm

theorem present_degree {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M) (v:V) :
    (present g q M v).card=degree g v := by
  let N:Finset V:=(decode g).neighborFinset v
  let col (u:V):I:=if h:g.adj v u=true then Classical.choose (force_label H h).exists else 0
  have hcol (u:V) (hu:u∈N):s(v,u)∈F g q M (col u) := by
    have he:g.adj v u=true:=((decode g).mem_neighborFinset v u).mp hu
    simp only [col,dif_pos he]
    exact Classical.choose_spec (force_label H he).exists
  have hinj:Set.InjOn col (N:Set V) := by
    intro a ha b hb he
    have h1:=hcol a ha
    have h2:=hcol b hb
    have ha':v≠a:=by intro h; have hE:=force_adj H h1; rw [←h,g.loopless] at hE; contradiction
    have hb':v≠b:=by intro h; have hE:=force_adj H h2; rw [←h,g.loopless] at hE; contradiction
    rw [he] at h1
    exact (force_mate H ha' h1).symm.trans (force_mate H hb' h2)
  have himage:N.image col=present g q M v:=by
    ext i
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp h
      exact present_iff.mpr ⟨u,hcol u hu⟩
    · intro hi
      obtain ⟨u,hu⟩:=present_iff.mp hi
      have hn:u∈N:=((decode g).mem_neighborFinset v u).mpr (force_adj H hu)
      exact Finset.mem_image.mpr ⟨u,hn,(force_label H (force_adj H hu)).unique (hcol u hn) hu⟩
  rw [←himage,Finset.card_image_of_injOn hinj]
  exact (degree_decode_generic g v).symm

theorem residual_iff {g:Graph 13} {q:I→V} {M:I→V→V} {v:V} {i:I} :
    v∈residual g q M i↔v≠q i∧i∉present g q M v := by
  simp [residual,used_iff]

theorem residual_card {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M) (i:I) (hi:i≠0) :
    (residual g q M i).card=4 := by
  have hu: (used g q M i).card=8 := by
    rw [used_card H,(force_exact H).1 i]
    simp [cap,hi]
  have hr:q i∈(used g q M i)ᶜ:=Finset.mem_compl.mpr (fun h=>present_no_root H i (used_iff.mp h))
  rw [residual,Finset.card_erase_of_mem hr,Finset.card_compl]
  simp [hu]

/-- Three nonzero residual sets cannot overlap: a nonroot misses
at most one colour; a root misses its own colour and at most one more. -/
theorem residual_disjoint {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M) {i j:I}
    (hij:i≠j) : Disjoint (residual g q M i) (residual g q M j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  obtain ⟨hni,hi⟩:=residual_iff.mp hvi
  obtain ⟨hnj,hj⟩:=residual_iff.mp hvj
  let T:Finset I:=(present g q M v)ᶜ
  have hTi:i∈T:=Finset.mem_compl.mpr hi
  have hTj:j∈T:=Finset.mem_compl.mpr hj
  have hm:=Finset.card_add_card_compl (present g q M v)
  rw [present_degree H] at hm
  simp only [Fintype.card_fin] at hm
  change degree g v+T.card=4 at hm
  have htwo:2≤T.card:=by
    have hsub:({i,j}:Finset I)⊆T:=by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl; exact hTi; exact hTj
    simpa [hij] using Finset.card_le_card hsub
  by_cases hroot:∃k,v=q k
  · obtain ⟨k,rfl⟩:=hroot
    have hik:i≠k:=fun h=>hni (congrArg q h.symm)
    have hjk:j≠k:=fun h=>hnj (congrArg q h.symm)
    have hk:k∈T:=Finset.mem_compl.mpr (present_no_root H k)
    have hsub:({i,j,k}:Finset I)⊆T:=by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl; exact hTi; exact hTj; exact hk
    have h3:3≤T.card:=by simpa [hij,hik,hjk] using Finset.card_le_card hsub
    have hd:2≤degree g (q k):=(H.degrees _).1
    omega
  · have hd:=H.nonroot_high v (by simpa using hroot)
    omega

#print axioms used_card
#print axioms present_degree
#print axioms residual_card
#print axioms residual_disjoint
end
end LovaszMin.DenseColour
