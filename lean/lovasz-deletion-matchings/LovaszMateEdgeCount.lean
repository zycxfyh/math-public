import LovaszEfficientOriginal

namespace LovaszMin.MateEdgeCount
open Classical BasisCatalog BoundaryComponents
noncomputable section

def lowOn {n:Nat} (S:Finset (Fin n)) (p:Fin n→Fin n) : Finset (Fin n) :=
  S.filter (fun v=>v<p v)

def mateEdgesOn {n:Nat} (S:Finset (Fin n)) (p:Fin n→Fin n) : Finset (Sym2 (Fin n)) :=
  (lowOn S p).image (fun v=>s(v,p v))

def mateEdges {n:Nat} (p:Fin n→Fin n) := mateEdgesOn Finset.univ p

/-- Unique low endpoint counts every genuine unordered edge exactly
once. This is a native finite-set count, not a graph census. -/
theorem mateEdgesOn_card {n:Nat} (S:Finset (Fin n)) (p:Fin n→Fin n)
    (hp:Function.Involutive p) (hS:∀ v∈S,p v∈S) :
    2*(mateEdgesOn S p).card=(S.filter fun v=>p v≠v).card := by
  let L:=lowOn S p
  let U:=S.filter (fun v=>p v<v)
  have he : L.image p=U := by
    ext v
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨hxS,hxL⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hS x hxS,by rw [hp x]; exact hxL⟩
    · intro h
      obtain ⟨hvS,hvU⟩:=Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨p v,Finset.mem_filter.mpr ⟨hS v hvS,by rw [hp v]; exact hvU⟩,hp v⟩
  have hc:U.card=L.card := by rw [←he,Finset.card_image_of_injective _ hp.injective]
  have hd:Disjoint L U := by
    rw [Finset.disjoint_left]
    intro v hvL hvU
    exact lt_asymm (Finset.mem_filter.mp hvL).2 (Finset.mem_filter.mp hvU).2
  have hu:L∪U=S.filter (fun v=>p v≠v) := by
    ext v
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨ha,hb⟩:=Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨ha,fun he=>by rw [he] at hb; exact (lt_irrefl _) hb⟩
      · obtain ⟨ha,hb⟩:=Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨ha,fun he=>by rw [he] at hb; exact (lt_irrefl _) hb⟩
    · intro h
      obtain ⟨ha,hb⟩:=Finset.mem_filter.mp h
      rcases lt_or_gt_of_ne hb with hh|hh
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ha,hh⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ha,hh⟩))
  have hcount:=congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd,hc] at hcount
  have hinj : Set.InjOn (fun v:Fin n=>s(v,p v)) (L:Set (Fin n)) := by
    intro a ha b hb he
    rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨h1,h2⟩
    · exact h
    · have ha':a<p a:=(Finset.mem_filter.mp ha).2
      have hb':b<p b:=(Finset.mem_filter.mp hb).2
      rw [h2] at ha'
      rw [←h1] at hb'
      exact False.elim (lt_asymm ha' hb')
  change 2*((L.image fun v=>s(v,p v)).card)=_
  rw [Finset.card_image_of_injOn hinj]
  omega

theorem mateEdgesOn_mem_iff {n:Nat} {S:Finset (Fin n)} {p:Fin n→Fin n}
    (hp:Function.Involutive p) (hS:∀ v∈S,p v∈S)
    (a b:Fin n) (hab:a≠b) :
    s(a,b)∈mateEdgesOn S p↔a∈S∧p a=b := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩:=Finset.mem_image.mp h
    obtain ⟨hvS,hvL⟩:=Finset.mem_filter.mp hv
    rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨h1 ▸ hvS,by simpa [←h1] using h2⟩
    · have hpa : p a=b := (congrArg p h2).symm.trans ((hp v).trans h1)
      exact ⟨h2 ▸ hS v hvS,hpa⟩
  · rintro ⟨ha,he⟩
    rcases lt_or_gt_of_ne hab with hl|hl
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,he.symm ▸ hl⟩,by rw [he]⟩
    · have hh:p b=a:=(congrArg p he).symm.trans (hp a)
      exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨he ▸ hS a ha,hh.symm ▸ hl⟩,by rw [hh,Sym2.eq_swap]⟩

theorem mateEdges_mem_iff {n:Nat} {p:Fin n→Fin n} (hp:Function.Involutive p)
    (a b:Fin n) (hab:a≠b) : s(a,b)∈mateEdges p↔p a=b := by
  rw [mateEdges,mateEdgesOn_mem_iff hp (fun _ _=>Finset.mem_univ _) a b hab]
  simp

theorem matching_edges_card {n:Nat} {g:Graph n} {r:Fin n} {p:Fin n→Fin n}
    (h:Matching g (some r) p) : 2*(mateEdges p).card=n-1 := by
  rw [mateEdges,mateEdgesOn_card _ _ (mate_involution h) (fun _ _=>Finset.mem_univ _)]
  have he : (Finset.univ.filter fun v=>p v≠v)=(Finset.univ : Finset (Fin n)).erase r := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    exact not_congr (mate_fixed_iff h v)
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem matching_edges_subset {n:Nat} {g:Graph n} {r:Fin n} {p:Fin n→Fin n}
    (h:Matching g (some r) p) : mateEdges p⊆(decode g).edgeFinset := by
  intro e he
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp he
  have hvL := (Finset.mem_filter.mp hv).2
  have hr : some r≠some v := by
    intro he
    rw [h.1 v he] at hvL
    exact (lt_irrefl _) hvL
  exact SimpleGraph.mem_edgeFinset.mpr (h.2 v hr).2.2

#print axioms mateEdgesOn_card
#print axioms mateEdges_mem_iff
#print axioms matching_edges_card
#print axioms matching_edges_subset
end
end LovaszMin.MateEdgeCount
