import PendantNativeGraph
import Mathlib.Data.Sym.Sym2

namespace PendantExtension

variable {V A : Type*}

def nearTag (attach : A ↪ V) (t : Nat) (w : A × Fin t) : ExtVertex V A t :=
  if w.2.val=0 then Sum.inl (attach w.1)
  else Sum.inr (w.1,⟨w.2.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) w.2.isLt⟩)

def farTag (t : Nat) (w : A × Fin t) : ExtVertex V A t := Sum.inr w

def height (t : Nat) : ExtVertex V A t → Nat
  | .inl _ => 0
  | .inr w => w.2.val+1

theorem near_height (attach : A ↪ V) (t : Nat) (w : A × Fin t) :
    height t (nearTag attach t w)=w.2.val := by
  unfold nearTag
  split
  · rename_i h
    exact h.symm
  · rename_i h
    change w.2.val-1+1=w.2.val
    omega

theorem far_height (t : Nat) (w : A × Fin t) :
    height t (farTag (V:=V) t w)=w.2.val+1 := rfl

theorem near_far_adj (G : SimpleGraph V) (attach : A ↪ V) (t : Nat)
    (w : A × Fin t) : (nativeGraph G attach t).Adj (nearTag attach t w) (farTag t w) := by
  unfold nearTag farTag
  split
  · rename_i h
    exact ⟨rfl,h⟩
  · rename_i h
    change attach w.1=attach w.1 ∧
      (w.2.val=w.2.val-1+1 ∨ w.2.val-1=w.2.val+1)
    exact ⟨rfl,Or.inl (by omega)⟩

/-- Every old unordered edge has exactly its old-tag image. -/
def oldEdge (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) (e : ↥G.edgeSet) :
    ↥(nativeGraph G attach t).edgeSet :=
  ⟨Sym2.map (Sum.inl : V → ExtVertex V A t) e.val,by
    obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective e.val
    change s(u,v)=e.val at he
    have hm : s(u,v)∈G.edgeSet := by rw [he]; exact e.property
    rw [← he,Sym2.map_mk]
    change G.Adj u v
    exact hm⟩

/-- One new unordered edge per new tagged vertex, toward its anchor. -/
def newEdge (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) (w : A × Fin t) :
    ↥(nativeGraph G attach t).edgeSet :=
  ⟨s(nearTag attach t w,farTag t w),near_far_adj G attach t w⟩

theorem old_edge_injective (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) :
    Function.Injective (oldEdge G attach t) := by
  intro e f h
  have hv : Sym2.map (Sum.inl : V → ExtVertex V A t) e.val =
      Sym2.map (Sum.inl : V → ExtVertex V A t) f.val := congrArg Subtype.val h
  exact Subtype.ext (Sym2.map.injective (fun _ _ h => Sum.inl.inj h) hv)

theorem new_edge_injective (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) :
    Function.Injective (newEdge G attach t) := by
  intro u v h
  have he : s(nearTag attach t u,farTag t u)=s(nearTag attach t v,farTag t v) :=
    congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with h|h
  · exact Sum.inr.inj h.2
  · have h1 := congrArg (height t) h.1
    have h2 := congrArg (height t) h.2
    rw [near_height,far_height] at h1
    rw [far_height,near_height] at h2
    omega

theorem old_new_edge_ne (G : SimpleGraph V) (attach : A ↪ V) (t : Nat)
    (e : ↥G.edgeSet) (w : A × Fin t) :
    oldEdge G attach t e≠newEdge G attach t w := by
  intro h
  obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective e.val
  change s(u,v)=e.val at he
  have hv : Sym2.map (Sum.inl : V → ExtVertex V A t) e.val =
      s(nearTag attach t w,farTag t w) := congrArg Subtype.val h
  rw [← he,Sym2.map_mk] at hv
  rcases Sym2.eq_iff.mp hv with h|h
  · have h' : (Sum.inl v : ExtVertex V A t)=Sum.inr w := h.2
    cases h'
  · have h' : (Sum.inl u : ExtVertex V A t)=Sum.inr w := h.1
    cases h'

def edgeAddress (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) :
    (↥G.edgeSet ⊕ (A × Fin t)) → ↥(nativeGraph G attach t).edgeSet :=
  Sum.elim (oldEdge G attach t) (newEdge G attach t)

theorem edgeAddress_injective (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) :
    Function.Injective (edgeAddress G attach t) := by
  intro x y h
  cases x with
  | inl e =>
    cases y with
    | inl f => exact congrArg Sum.inl (old_edge_injective G attach t h)
    | inr w => exact False.elim (old_new_edge_ne G attach t e w h)
  | inr u =>
    cases y with
    | inl e => exact False.elim (old_new_edge_ne G attach t e u h.symm)
    | inr v => exact congrArg Sum.inr (new_edge_injective G attach t h)

/-- Depth zero predecessor is the old anchor; a positive coordinate
    has the same-owner preceding tag. -/
theorem near_zero (attach : A ↪ V) (t : Nat) (w : A × Fin t) (v : V)
    (ho : tagOwner attach t w=v) (hz : tagDepth t w=0) :
    nearTag attach t w=Sum.inl v := by
  have h : w.2.val=0 := hz
  unfold nearTag
  rw [if_pos h]
  exact congrArg Sum.inl ho

theorem near_previous (attach : A ↪ V) (t : Nat) (u v : A × Fin t)
    (ho : tagOwner attach t u=tagOwner attach t v)
    (hs : tagDepth t v=tagDepth t u+1) :
    nearTag attach t v=farTag t u := by
  have hv : v.2.val=u.2.val+1 := hs
  have hpos : v.2.val≠0 := by omega
  unfold nearTag farTag
  rw [if_neg hpos]
  apply congrArg Sum.inr
  refine Prod.ext (attach.injective ho.symm) (Fin.ext ?_)
  change v.2.val - 1 = u.2.val
  omega

theorem edgeAddress_surjective (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) :
    Function.Surjective (edgeAddress G attach t) := by
  intro e
  obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective e.val
  change s(u,v)=e.val at he
  have hm : s(u,v)∈(nativeGraph G attach t).edgeSet := by rw [he]; exact e.property
  have hadj : (nativeGraph G attach t).Adj u v := hm
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      let f : ↥G.edgeSet := ⟨s(a,b),hadj⟩
      refine ⟨Sum.inl f,Subtype.ext ?_⟩
      change Sym2.map (Sum.inl : V → ExtVertex V A t) s(a,b)=e.val
      rw [Sym2.map_mk]
      exact he
    | inr w =>
      have h : tagOwner attach t w=a ∧ tagDepth t w=0 := hadj
      refine ⟨Sum.inr w,Subtype.ext ?_⟩
      change s(nearTag attach t w,farTag t w)=e.val
      rw [near_zero attach t w a h.1 h.2]
      exact he
  | inr u =>
    cases v with
    | inl a =>
      have h : tagOwner attach t u=a ∧ tagDepth t u=0 := hadj
      refine ⟨Sum.inr u,Subtype.ext ?_⟩
      change s(nearTag attach t u,farTag t u)=e.val
      rw [near_zero attach t u a h.1 h.2,← he]
      exact Sym2.eq_swap
    | inr v =>
      have h : tagOwner attach t u=tagOwner attach t v ∧
        (tagDepth t v=tagDepth t u+1 ∨ tagDepth t u=tagDepth t v+1) := hadj
      rcases h.2 with hs|hs
      · refine ⟨Sum.inr v,Subtype.ext ?_⟩
        change s(nearTag attach t v,farTag t v)=e.val
        rw [near_previous attach t u v h.1 hs]
        exact he
      · refine ⟨Sum.inr u,Subtype.ext ?_⟩
        change s(nearTag attach t u,farTag t u)=e.val
        rw [near_previous attach t v u h.1.symm hs,← he]
        exact Sym2.eq_swap

theorem edgeAddress_bijective (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) :
    Function.Bijective (edgeAddress G attach t) :=
  ⟨edgeAddress_injective G attach t,edgeAddress_surjective G attach t⟩

noncomputable def edgeEquiv (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) :
    (↥G.edgeSet ⊕ (A × Fin t)) ≃ ↥(nativeGraph G attach t).edgeSet :=
  Equiv.ofBijective (edgeAddress G attach t) (edgeAddress_bijective G attach t)

noncomputable def nativeEdgeFintype (G : SimpleGraph V) (attach : A ↪ V) (t : Nat)
    [Fintype ↥G.edgeSet] [Fintype A] : Fintype ↥(nativeGraph G attach t).edgeSet :=
  Fintype.ofEquiv (↥G.edgeSet ⊕ (A × Fin t)) (edgeEquiv G attach t)

/-- The exact edge count, not a degree approximation. One new edge
    per new vertex, with no duplicates or missing old edges. -/
theorem edge_card (G : SimpleGraph V) (attach : A ↪ V) (t : Nat)
    [Fintype ↥G.edgeSet] [Fintype A] :
    @Fintype.card ↥(nativeGraph G attach t).edgeSet (nativeEdgeFintype G attach t)
      = Fintype.card ↥G.edgeSet + Fintype.card A*t := by
  letI := nativeEdgeFintype G attach t
  rw [← Fintype.card_congr (edgeEquiv G attach t)]
  simp

end PendantExtension
