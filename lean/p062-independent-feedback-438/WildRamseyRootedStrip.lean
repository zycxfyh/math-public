import WildRamseyPacking
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace WildRamseyRootedStrip
open Classical WildRamseyPacking
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Native undirected graph after removing the symmetric cover of outgoing
    deletions. In particular no new edge is ever created. -/
def survive (G : SimpleGraph X) (out : X → Finset X) : SimpleGraph X where
  Adj x y := G.Adj x y ∧ y ∉ out x ∧ x ∉ out y
  symm := ⟨fun x y h => ⟨G.adj_symm h.1,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

def Extends (a b : X → Finset X) : Prop := ∀ x,a x ⊆ b x

/-- A rooted clique consists of exactly t neighbors, all mutually adjacent.
    This is the literal K_(t+1) witness, not merely an abstract degree. -/
def Rooted (G : SimpleGraph X) (t : ℕ) (v : X) (A : Finset X) : Prop :=
  A.card = t ∧ v ∉ A ∧ (∀ x ∈ A,G.Adj v x) ∧
    ∀ x ∈ A,∀ y ∈ A,x ≠ y → G.Adj x y

def family (G : SimpleGraph X) (out : X → Finset X) (t : ℕ) (v : X) :
    Finset (Finset X) :=
  Finset.univ.powerset.filter (Rooted (survive G out) t v)

theorem mem_family {G : SimpleGraph X} {out : X → Finset X} {t : ℕ}
    {v : X} {A : Finset X} :
    A ∈ family G out t v ↔ Rooted (survive G out) t v A := by
  simp [family]

theorem family_mono (G : SimpleGraph X) {a b : X → Finset X} (h : Extends a b)
    (t : ℕ) (v : X) : family G b t v ⊆ family G a t v := by
  intro A hA
  obtain ⟨hc,hv,hs,hi⟩ := mem_family.mp hA
  have hm (x y : X) (hh : (survive G b).Adj x y) : (survive G a).Adj x y :=
    ⟨hh.1,fun hx => hh.2.1 (h x hx),fun hy => hh.2.2 (h y hy)⟩
  exact mem_family.mpr ⟨hc,hv,fun x hx=>hm v x (hs x hx),
    fun x hx y hy hxy=>hm x y (hi x hx y hy hxy)⟩

def support (G : SimpleGraph X) (out : X → Finset X) (t : ℕ) : Finset X :=
  Finset.univ.filter (fun v => (family G out t v).Nonempty)

theorem mem_support {G : SimpleGraph X} {out : X → Finset X} {t : ℕ} {v : X} :
    v ∈ support G out t ↔ (family G out t v).Nonempty := by simp [support]

theorem support_mono (G : SimpleGraph X) {a b : X → Finset X} (h : Extends a b) (t : ℕ) :
    support G b t ⊆ support G a t := by
  intro v hv
  obtain ⟨A,hA⟩ := mem_support.mp hv
  exact mem_support.mpr ⟨A,family_mono G h t v hA⟩

def Rich (G : SimpleGraph X) (out : X → Finset X) (t s : ℕ) (v : X) : Prop :=
  ∃ F : Finset (Finset X),F ⊆ family G out t v ∧
    PairwiseDisjointFamily F ∧ s ≤ F.card

def Bounded (out : X → Finset X) (t s : ℕ) : Prop :=
  ∀ x,(out x).card ≤ (s-1)*t

def Spent (G : SimpleGraph X) (out : X → Finset X) (t : ℕ) : Prop :=
  ∀ x,(out x).Nonempty → x ∉ support G out t

/-- A non-rich vertex with a rooted clique can be processed only once.
    A maximal clique packing covers every former rooted clique. Deleting
    its root edges kills every rooted clique and strictly decreases support. -/
theorem poor_step (G : SimpleGraph X) (t s : ℕ) (ht : 0<t)
    (out : X → Finset X) (hb : Bounded out t s) (hs : Spent G out t)
    (v : X) (hv : v ∈ support G out t) (hp : ¬Rich G out t s v) :
    ∃ out' : X → Finset X,Extends out out' ∧ Bounded out' t s ∧
      Spent G out' t ∧ (support G out' t).card < (support G out t).card := by
  have hn (A : Finset X) (hA : A ∈ family G out t v) : A.Nonempty :=
    Finset.card_pos.mp ((mem_family.mp hA).1 ▸ ht)
  obtain ⟨F,hF,hd,hcover⟩ := maximal_pack (family G out t v) hn
  have hlt : F.card < s := by
    by_contra h
    exact hp ⟨F,hF,hd,by omega⟩
  have hEmpty : out v = ∅ := by
    by_contra h
    exact hs v (Finset.nonempty_iff_ne_empty.mpr h) hv
  let U := F.biUnion id
  let out' (x : X) := if x=v then U else out x
  have hext : Extends out out' := by
    intro x y hy
    by_cases hx : x=v
    · subst x
      simp [hEmpty] at hy
    · simpa [out',hx] using hy
  have hU : U.card ≤ (s-1)*t := by
    calc
      U.card ≤ F.card*t := pack_union_card_bound F t
        (fun A hA => le_of_eq (mem_family.mp (hF hA)).1)
      _ ≤ (s-1)*t := Nat.mul_le_mul_right t (by omega)
  have hnew : Bounded out' t s := by
    intro x
    by_cases hx : x=v
    · simpa [out',hx] using hU
    · simpa [out',hx] using hb x
  have hkill : v ∉ support G out' t := by
    intro h
    obtain ⟨A,hA⟩ := mem_support.mp h
    have hOld := family_mono G hext t v hA
    obtain ⟨B,hB,hAB⟩ := hcover A hOld
    obtain ⟨x,hxA,hxB⟩ := Finset.not_disjoint_iff.mp hAB
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨B,hB,hxB⟩
    have ha : (survive G out').Adj v x := (mem_family.mp hA).2.2.1 x hxA
    have hx' : x ∈ out' v := by simpa [out'] using hxU
    exact ha.2.1 hx'
  have hspent : Spent G out' t := by
    intro x hx
    by_cases hxv : x=v
    · simpa [hxv] using hkill
    · have hxold : (out x).Nonempty := by simpa [out',hxv] using hx
      exact fun hh => hs x hxold (support_mono G hext t hh)
  have herase : support G out' t ⊆ (support G out t).erase v := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_,support_mono G hext t hx⟩
    intro he
    exact hkill (he ▸ hx)
  exact ⟨out',hext,hnew,hspent,
    (Finset.card_le_card herase).trans_lt (Finset.card_erase_lt_of_mem hv)⟩

theorem strip_from (G : SimpleGraph X) (t s : ℕ) (ht : 0<t) :
    ∀ out : X → Finset X,Bounded out t s → Spent G out t →
      ∃ out' : X → Finset X,Extends out out' ∧ Bounded out' t s ∧
        ∀ v ∈ support G out' t,Rich G out' t s v := by
  suffices h : ∀ m,∀ out : X → Finset X,(support G out t).card=m →
      Bounded out t s → Spent G out t →
      ∃ out' : X → Finset X,Extends out out' ∧ Bounded out' t s ∧
        ∀ v ∈ support G out' t,Rich G out' t s v by
    intro out hb hs
    exact h _ out rfl hb hs
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro out hm hb hs
    by_cases good : ∀ v ∈ support G out t,Rich G out t s v
    · exact ⟨out,fun x=>Finset.Subset.rfl,hb,good⟩
    · push_neg at good
      obtain ⟨v,hv,hp⟩ := good
      obtain ⟨out',he,hb',hs',hlt⟩ := poor_step G t s ht out hb hs v hv hp
      obtain ⟨out'',he',hb'',hg⟩ := ih _ (by omega) out' rfl hb' hs'
      exact ⟨out'',fun x=> (he x).trans (he' x),hb'',hg⟩

/-- Exact oriented sparse deletion: each root is processed at most once,
    and every surviving rooted K_(t+1) vertex has at least s disjoint
    neighbor t-cliques. -/
theorem strip (G : SimpleGraph X) (t s : ℕ) (ht : 0<t) :
    ∃ out : X → Finset X,Bounded out t s ∧
      ∀ v ∈ support G out t,Rich G out t s v := by
  obtain ⟨out,_,hb,hgood⟩ := strip_from G t s ht (fun _=>∅)
    (by intro x; simp [Bounded]) (by intro x hx; simp at hx)
  exact ⟨out,hb,hgood⟩

/-- Actual negative: omitting the pairwise-disjoint requirement on a
    rooted clique packing is unsound: two singleton sets must differ
    in order to be two genuinely disjoint root-neighbor choices. -/
theorem nonempty_card_guard_fails :
    ¬PairwiseDisjointFamily ({({0,1} : Finset (Fin 3)),{1,2}} : Finset (Finset (Fin 3))) := by
  intro hh
  have h := hh {0,1} (by simp) {1,2} (by simp) (by decide)
  exact Finset.not_disjoint_iff.mpr ⟨1,by simp,by simp⟩ h

#print axioms mem_family
#print axioms family_mono
#print axioms support_mono
#print axioms poor_step
#print axioms strip_from
#print axioms strip
#print axioms nonempty_card_guard_fails
end
end WildRamseyRootedStrip
