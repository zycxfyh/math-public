import PendantNativeGraph
import Init.Data.List.FinRange
import Mathlib.Data.List.FinRange
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace PendantExtension

variable {V A : Type*}

def armList (t : Nat) (a : A) : List (ExtVertex V A t) :=
  (List.finRange t).map (fun i => Sum.inr (a,i))

theorem arm_mem_iff (t : Nat) (a : A) (z : ExtVertex V A t) :
    z∈armList t a ↔ ∃ i : Fin t, z=Sum.inr (a,i) := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    exact ⟨i,hi.symm⟩
  · rintro ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

theorem arm_noOld (t : Nat) (a : A) : NoOld (armList (V:=V) t a) := by
  intro v hv
  obtain ⟨i,hi⟩ := (arm_mem_iff t a (Sum.inl v)).mp hv
  cases hi

theorem arm_reverse_noOld (t : Nat) (a : A) :
    NoOld (armList (V:=V) t a).reverse := by
  intro v hv
  exact arm_noOld t a v (by simpa using hv)

theorem arm_nodup (t : Nat) (a : A) : (armList (V:=V) t a).Nodup := by
  apply List.Nodup.map _ (List.nodup_finRange t)
  intro i j h
  exact congrArg Prod.snd (Sum.inr.inj h)

theorem arm_chain (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) (a : A) :
    (armList (V:=V) t a).IsChain (nativeGraph G attach t).Adj := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  simp only [armList,List.getElem_map,List.getElem_finRange]
  change attach a=attach a ∧ (i+1=i+1 ∨ i=(i+1)+1)
  exact ⟨rfl,Or.inl rfl⟩

/-- A full arm starting at the old anchor. The t=0 arm has no new tag. -/
theorem anchor_arm_chain (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) (a : A) :
    (Sum.inl (attach a)::armList t a).IsChain (nativeGraph G attach t).Adj := by
  cases t with
  | zero => simp [armList]
  | succ n =>
    have h := arm_chain G attach (n+1) a
    simp only [armList,List.finRange_succ,List.map_cons] at h ⊢
    exact List.isChain_cons_cons.mpr ⟨⟨rfl,rfl⟩,h⟩

def fullLift (t : Nat) (a b : A) (p : List V) : List (ExtVertex V A t) :=
  (armList t a).reverse++p.map Sum.inl++armList t b

theorem fullLift_project (t : Nat) (a b : A) (p : List V) :
    project (fullLift t a b p)=p :=
  project_interval _ _ _ (arm_reverse_noOld t a) (arm_noOld t b)

theorem fullLift_length (t : Nat) (a b : A) (p : List V) (hp : p≠[]) :
    (fullLift t a b p).length-1=p.length-1+2*t := by
  have hp' : 0<p.length := List.length_pos_iff.mpr hp
  simp [fullLift,armList] <;> omega

theorem fullLift_nodup (t : Nat) (a b : A) (hab : a≠b) (p : List V) (hn : p.Nodup) :
    (fullLift t a b p).Nodup := by
  have ha : (armList (V:=V) t a).reverse.Nodup := List.nodup_reverse.mpr (arm_nodup t a)
  have hb : (armList (V:=V) t b).Nodup := arm_nodup t b
  have hOld : (p.map (Sum.inl : V → ExtVertex V A t)).Nodup :=
    List.Nodup.map (fun _ _ h => Sum.inl.inj h) hn
  have hLeft : ((armList (V:=V) t a).reverse++p.map Sum.inl).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨ha,hOld,?_⟩
    intro x hx y hy he
    have hx' : x∈armList t a := by simpa using hx
    obtain ⟨i,rfl⟩ := (arm_mem_iff t a x).mp hx'
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    cases he
  apply List.nodup_append.mpr
  refine ⟨hLeft,hb,?_⟩
  intro x hx y hy he
  obtain ⟨j,rfl⟩ := (arm_mem_iff t b y).mp hy
  rcases List.mem_append.mp hx with hx|hx
  · have hx' : x∈armList t a := by simpa using hx
    obtain ⟨i,rfl⟩ := (arm_mem_iff t a x).mp hx'
    exact hab (congrArg Prod.fst (Sum.inr.inj he))
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    cases he

/-- Glue the two complete arms to a supplied actual old simple-path
    support with the specified distinct attached endpoints. -/
theorem fullLift_chain (G : SimpleGraph V) (attach : A ↪ V) (t : Nat)
    (a b : A) (mid : List V)
    (hc : ((attach a::mid)++[attach b]).IsChain G.Adj) :
    (fullLift t a b ((attach a::mid)++[attach b])).IsChain
      (nativeGraph G attach t).Adj := by
  have hl : ((armList (V:=V) t a).reverse++[Sum.inl (attach a)]).IsChain
      (nativeGraph G attach t).Adj := by
    have h := anchor_arm_chain G attach t a
    have hr : (Sum.inl (attach a)::armList t a).reverse.IsChain
        (nativeGraph G attach t).Adj :=
      List.isChain_reverse.mpr (h.imp (fun _ _ h => h.symm))
    simpa [List.reverse_cons] using hr
  have hOld := List.isChain_map_of_isChain (Sum.inl : V → ExtVertex V A t)
    (S := (nativeGraph G attach t).Adj) (fun _ _ h => h) hc
  have hm : ([Sum.inl (attach a)]++(mid.map Sum.inl++[Sum.inl (attach b)])).IsChain
      (nativeGraph G attach t).Adj := by simpa [List.map_append] using hOld
  have hleft := List.IsChain.append_overlap hl hm (by simp)
  have hbefore : (((armList (V:=V) t a).reverse++(attach a::mid).map Sum.inl)++
      [Sum.inl (attach b)]).IsChain (nativeGraph G attach t).Adj := by
    simpa [List.append_assoc] using hleft
  have hr : ([Sum.inl (attach b)]++armList t b).IsChain
      (nativeGraph G attach t).Adj := anchor_arm_chain G attach t b
  have h := List.IsChain.append_overlap hbefore hr (by simp)
  simpa [fullLift,List.map_append,List.append_assoc] using h

/-- The two-arm bound is actually attained whenever an old longest
    path has two distinct selected attachments as endpoints. The
    resulting path is a native Mathlib Walk.IsPath. -/
theorem fullLift_native (G : SimpleGraph V) (attach : A ↪ V) (t : Nat)
    (a b : A) (hab : a≠b) (mid : List V)
    (hn : ((attach a::mid)++[attach b]).Nodup)
    (hc : ((attach a::mid)++[attach b]).IsChain G.Adj) :
    ∃ x y : ExtVertex V A t, ∃ w : (nativeGraph G attach t).Walk x y,
      w.IsPath ∧ w.support=fullLift t a b ((attach a::mid)++[attach b]) ∧
      w.length=((attach a::mid)++[attach b]).length-1+2*t := by
  let p := (attach a::mid)++[attach b]
  let q := fullLift t a b p
  have hqN : q.Nodup := fullLift_nodup t a b hab p hn
  have hqC : q.IsChain (nativeGraph G attach t).Adj := fullLift_chain G attach t a b mid hc
  have hp : p≠[] := by simp [p]
  have hlen : q.length-1=p.length-1+2*t := fullLift_length t a b p hp
  have hpLen : 2≤p.length := by simp [p]
  have hq : q≠[] := by
    intro he
    rw [he] at hlen
    simp only [List.length_nil] at hlen
    omega
  let w := SimpleGraph.Walk.ofSupport (G := nativeGraph G attach t) q hq hqC
  have hs : w.support=q := SimpleGraph.Walk.support_ofSupport _ _
  have hw : w.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    rw [hs]
    exact hqN
  have hl := w.length_support
  rw [hs] at hl
  have hwl : w.length=q.length-1 := by omega
  exact ⟨_,_,w,hw,hs,hwl.trans hlen⟩

end PendantExtension
