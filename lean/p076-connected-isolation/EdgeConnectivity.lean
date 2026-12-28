import VertexConnectivity
namespace BlockIsolation
open Finset SimpleGraph
open scoped ENat
variable {α : Type*} [DecidableEq α]

/-- A clique of size l+1 remains internally reachable after fewer than l
    arbitrary ambient-edge deletions. Proof: a disconnected pair induces
    l distinct erased cross-edges. -/
theorem clique_reach_after_delete {G : SimpleGraph α} {K : Finset α}
    (hK : G.IsClique (K : Set α)) (l : ℕ) (hcard : l+1≤K.card)
    (E : Set (Sym2 α)) (hE : E.encard<(l : ℕ∞))
    {u v : α} (hu : u∈K) (hv : v∈K) : (G.deleteEdges E).Reachable u v := by
  classical
  by_contra hbad
  let R (x : α) : Prop := (G.deleteEdges E).Reachable u x
  have hnu : R u := .rfl
  have hnv : ¬R v := hbad
  have cutEdge {a b : α} (ha : a∈K) (hb : b∈K) (hra : R a) (hrb : ¬R b) :
      s(a,b)∈E := by
    have hn : a≠b := fun he => hrb (he ▸ hra)
    by_contra! hnot
    exact hrb (hra.trans ((deleteEdges_adj.mpr ⟨hK ha hb hn,hnot⟩).reachable))
  let f (x : α) : Sym2 α := if R x then s(x,v) else s(u,x)
  have hinj : Set.InjOn f (K.erase u : Set α) := by
    intro a ha b hb he
    have hau : a≠u := (Finset.mem_erase.mp ha).1
    have hbu : b≠u := (Finset.mem_erase.mp hb).1
    by_cases hra : R a <;> by_cases hrb : R b
    · simp only [f,if_pos hra,if_pos hrb,Sym2.eq_iff] at he
      rcases he with h|h <;> exact (by aesop)
    · simp only [f,if_pos hra,if_neg hrb,Sym2.eq_iff] at he
      rcases he with h|h
      · exact (hau h.1).elim
      · exact (hrb (h.1 ▸ hra)).elim
    · simp only [f,if_neg hra,if_pos hrb,Sym2.eq_iff] at he
      rcases he with h|h
      · exact (hbu h.1.symm).elim
      · exact (hra (h.2.symm ▸ hrb)).elim
    · simp only [f,if_neg hra,if_neg hrb,Sym2.eq_iff] at he
      rcases he with h|h <;> exact (by aesop)
  have hsub : ((K.erase u).image f : Set (Sym2 α)) ⊆ E := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    have hxK := Finset.mem_of_mem_erase hx
    by_cases hh : R x
    · simpa [f,hh] using cutEdge hxK hv hh hnv
    · simpa [f,hh] using cutEdge hu hxK hnu hh
  have hn : l ≤ ((K.erase u).image f).card := by
    rw [Finset.card_image_of_injOn hinj,Finset.card_erase_of_mem hu]; omega
  have hc := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at hc
  have hn' : (l : ℕ∞) ≤ ((K.erase u).image f).card := by exact_mod_cast hn
  exact (not_lt_of_ge (hn'.trans hc)) hE

variable {q t s k : ℕ}

def coreSet : Finset (V q t s k) :=
  Finset.univ.image (fun p : Fin q × Fin t => C p.1 p.2)

def localU (x : Fin q) : Finset (V q t s k) :=
  Finset.univ.image (fun b : Fin s ⊕ Fin k => (x,.inr b))

theorem coreSet_card : (coreSet (q:=q) (t:=t) (s:=s) (k:=k)).card=q*t := by
  rw [coreSet,Finset.card_image_of_injective]
  · simp
  · intro a b he
    apply Prod.ext
    · exact congrArg (fun x : V q t s k => x.1) he
    · simpa [C] using congrArg Prod.snd he

theorem localU_card (x : Fin q) : (localU (t:=t) (s:=s) (k:=k) x).card=s+k := by
  rw [localU,Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using congrArg Prod.snd h

theorem core_mem {u : V q t s k} : u∈coreSet ↔ isC u := by
  classical
  rcases u with ⟨x,a⟩
  rcases a with i|b
  · constructor
    · intro; trivial
    · intro; exact Finset.mem_image.mpr ⟨(x,i),Finset.mem_univ _,rfl⟩
  · constructor
    · intro h
      obtain ⟨p,_,he⟩ := Finset.mem_image.mp h
      simp [C] at he
    · intro h; exact False.elim h

theorem local_mem {u : V q t s k} (x : Fin q) :
    u∈localU x ↔ u.1=x ∧ ¬isC u := by
  classical
  rcases u with ⟨y,a⟩
  rcases a with i|b
  · constructor
    · intro h
      obtain ⟨p,_,he⟩ := Finset.mem_image.mp h
      simp at he
    · rintro ⟨_,hh⟩; exact (hh trivial).elim
  · constructor
    · intro h
      obtain ⟨p,_,he⟩ := Finset.mem_image.mp h
      exact ⟨(congrArg Prod.fst he).symm,by simp [isC]⟩
    · rintro ⟨rfl,_⟩
      exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩

theorem core_clique : (graph q t s k).IsClique ((coreSet : Finset (V q t s k)) : Set (V q t s k)) := by
  intro a ha b hb hn
  exact adj_C_C (core_mem.mp ha) (core_mem.mp hb) hn

theorem local_clique (x : Fin q) : (graph q t s k).IsClique ((localU x : Finset (V q t s k)) : Set (V q t s k)) := by
  intro a ha b hb hn
  obtain ⟨ha1,ha2⟩ := (local_mem x).mp ha
  obtain ⟨hb1,hb2⟩ := (local_mem x).mp hb
  exact adj_U_U ha2 hb2 (ha1.trans hb1.symm) hn

theorem bridge_survives (x : Fin q) (E : Set (Sym2 (V q t s k))) (l : ℕ)
    (hE : E.encard<(l : ℕ∞)) (hb : l≤t*s) :
    ∃ (i : Fin t) (j : Fin s), s(C x i,S x j)∉E := by
  classical
  by_contra! h
  let f (a : Fin t × Fin s) : Sym2 (V q t s k) := s(C x a.1,S x a.2)
  have hf : Function.Injective f := by
    intro a b he
    rcases Sym2.eq_iff.mp he with he|he
    · apply Prod.ext
      · simpa [C] using congrArg Prod.snd he.1
      · simpa [S] using congrArg Prod.snd he.2
    · simp [C,S] at he
  have he : ((Finset.univ.image f : Finset (Sym2 (V q t s k))) : Set (Sym2 (V q t s k)))⊆E := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact h b.1 b.2
  have hh := Set.encard_le_encard he
  rw [Set.encard_coe_eq_coe_finsetCard,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  exact (not_lt_of_ge ((show (l:ℕ∞)≤(t*s:ℕ) by exact_mod_cast hb).trans hh)) hE

theorem edge_connected (l : ℕ) (hcore : l+1≤q*t) (hU : l+1≤s+k)
    (hb : l≤t*s) (hl : 0<l) :
    (graph q t s k).IsEdgeConnected (l : ℕ∞) := by
  classical
  apply SimpleGraph.isEdgeConnected_iff.mpr
  intro E hE
  let H := (graph q t s k).deleteEdges E
  have cc {a b : V q t s k} (ha : isC a) (hb : isC b) : H.Reachable a b :=
    clique_reach_after_delete core_clique l (by rw [coreSet_card]; exact hcore) E hE (core_mem.mpr ha) (core_mem.mpr hb)
  have toC (u : V q t s k) : ∃ v, isC v ∧ H.Reachable u v := by
    by_cases hC : isC u
    · exact ⟨u,hC,.rfl⟩
    · obtain ⟨i,j,he⟩ := bridge_survives u.1 E l hE hb
      refine ⟨C u.1 i,isC_C _ _,?_⟩
      have h1 : H.Reachable u (S u.1 j) :=
        clique_reach_after_delete (local_clique u.1) l (by rw [localU_card]; exact hU) E hE
          ((local_mem u.1).mpr ⟨rfl,hC⟩) ((local_mem u.1).mpr ⟨rfl,not_isC_S _ _⟩)
      have h2 : H.Adj (C u.1 i) (S u.1 j) := deleteEdges_adj.mpr ⟨adj_C_S _ _ _,he⟩
      exact h1.trans h2.reachable.symm
  intro a b
  obtain ⟨ac,ha,hra⟩ := toC a
  obtain ⟨bc,hb',hrb⟩ := toC b
  exact hra.trans ((cc ha hb').trans hrb.symm)

#print axioms clique_reach_after_delete
#print axioms bridge_survives
#print axioms edge_connected
end BlockIsolation


