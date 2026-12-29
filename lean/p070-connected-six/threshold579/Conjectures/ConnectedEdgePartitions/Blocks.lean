import Conjectures.ConnectedEdgePartitions.Skeleton
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# The counting argument

The edges of the graph `G` are described by the type `BEdge`: every vertex `c` of `C` is
replaced by a block with three ports and two hubs. This file contains the combinatorial part of
the proof. Given a division of the edges into `2 * n - 1` connected parts with `s` edges, it
constructs a connected set `F` of edges of the skeleton with at most four vertices whose degree
is not two (`exists_near_cycle`).

The connectedness of a part is used only in the form of the hypothesis `tool`: if a part has an
edge in a set `Z` and an edge outside `Z`, then two such edges meet at a vertex.
-/

namespace ConnectedEdgePartitions

open Finset

/-- The edges of `G`. The hub `i` of the block `c` is a ladder with `M c i + 1` rungs in which
one more vertex is joined to both ends of the first rung. -/
inductive BEdge (C : Type) (M : C → Fin 2 → ℕ)
  /-- The edge from the port `k` of `c` to the class `A`. -/
  | port (c : C) (k : Fin 3)
  /-- The edge from the port `k` of `c` to the hub `i`. -/
  | hub (c : C) (k : Fin 3) (i : Fin 2)
  /-- A rung of the hub `i`. -/
  | rung (c : C) (i : Fin 2) (j : Fin (M c i + 1))
  /-- An edge of the hub `i` that ends at the rung `j` from below. -/
  | rail (c : C) (i : Fin 2) (j : Fin (M c i + 1)) (b : Bool)
  deriving DecidableEq

namespace BEdge

variable {C : Type} {M : C → Fin 2 → ℕ}

/-- The edges as a sum type. -/
def equiv : BEdge C M ≃ (Σ c : C, (Fin 3 ⊕ (Fin 3 × Fin 2)) ⊕
    (Σ i : Fin 2, Fin (M c i + 1) × Option Bool)) where
  toFun
    | port c k => ⟨c, .inl (.inl k)⟩
    | hub c k i => ⟨c, .inl (.inr (k, i))⟩
    | rung c i j => ⟨c, .inr ⟨i, j, none⟩⟩
    | rail c i j b => ⟨c, .inr ⟨i, j, some b⟩⟩
  invFun
    | ⟨c, .inl (.inl k)⟩ => port c k
    | ⟨c, .inl (.inr (k, i))⟩ => hub c k i
    | ⟨c, .inr ⟨i, j, none⟩⟩ => rung c i j
    | ⟨c, .inr ⟨i, j, some b⟩⟩ => rail c i j b
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro ⟨c, (k | ⟨k, i⟩) | ⟨i, j, _ | b⟩⟩ <;> rfl

instance [Fintype C] : Fintype (BEdge C M) := Fintype.ofEquiv _ equiv.symm

/-- Sums over all edges, block by block. -/
theorem sum_eq [Fintype C] (f : BEdge C M → ℕ) :
    ∑ e, f e = ∑ c, ((∑ k, f (port c k) + ∑ k, ∑ i, f (hub c k i)) +
      ∑ i, ∑ j, (f (rung c i j) + ∑ b, f (rail c i j b))) := by
  rw [← equiv.symm.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, Fintype.sum_option]
  rfl

/-- The block of an edge. -/
def block : BEdge C M → C
  | port c _ => c
  | hub c _ _ => c
  | rung c _ _ => c
  | rail c _ _ _ => c

/-- The edges between ports and the class `A`. -/
def IsPort : BEdge C M → Prop
  | port _ _ => True
  | _ => False

/-- The edges inside the hub `i` of the block `c`. -/
def Inner (c : C) (i : Fin 2) : BEdge C M → Prop
  | rung c' i' _ => c' = c ∧ i' = i
  | rail c' i' _ _ => c' = c ∧ i' = i
  | _ => False

/-- The edges at the port `k` of `c`. -/
def AtPort (c : C) (k : Fin 3) (e : BEdge C M) : Prop := e = port c k ∨ ∃ i, e = hub c k i

/-- The edges with an end in the hub `i` of `c`. -/
def InHub (c : C) (i : Fin 2) (e : BEdge C M) : Prop :=
  (∃ k, e = hub c k i) ∨ (∃ j, e = rung c i j) ∨ ∃ j b, e = rail c i j b

/-- A necessary condition for two edges to have a common end: they are at the same vertex of
`A`, at the same port or at the same hub. -/
def Meet {A : Type} (nb : C → Fin 3 → A) (e f : BEdge C M) : Prop :=
  (∃ c k c' k', nb c k = nb c' k' ∧ e = port c k ∧ f = port c' k') ∨
  (∃ c k, AtPort c k e ∧ AtPort c k f) ∨ ∃ c i, InHub c i e ∧ InHub c i f

/-- The number of edges of the block `c`, without the edges to the class `A`. -/
def size (M : C → Fin 2 → ℕ) (c : C) : ℕ := 6 + 3 * (M c 0 + 1) + 3 * (M c 1 + 1)

theorem card_blocks [Fintype C] (S : Finset C)
    [DecidablePred fun e : BEdge C M => ¬ e.IsPort ∧ e.block ∈ S] :
    #{e : BEdge C M | ¬ e.IsPort ∧ e.block ∈ S} = ∑ c ∈ S, size M c := by
  classical
  rw [card_filter, sum_eq, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
  rw [filter_mem_eq_inter, univ_inter, sum_eq_zero (s := univ.filter (· ∉ S)), add_zero]
  · refine sum_congr rfl fun c hc => ?_
    simp [IsPort, block, hc, size]
    omega
  · intro c hc
    have hc : c ∉ S := by simpa using hc
    simp [IsPort, block, hc]

theorem card_ports [Fintype C] [DecidablePred (IsPort : BEdge C M → Prop)] :
    #{e : BEdge C M | e.IsPort} = 3 * Fintype.card C := by
  rw [card_filter, sum_eq]
  simp [IsPort, mul_comm]

theorem card_univ_eq [Fintype C] :
    Fintype.card (BEdge C M) = ∑ c, size M c + 3 * Fintype.card C := by
  classical
  have h := card_blocks (M := M) (univ : Finset C)
  have h' := card_ports (M := M) (C := C)
  have := card_filter_add_card_filter_not (s := (univ : Finset (BEdge C M))) fun e => e.IsPort
  simp only [mem_univ, and_true] at h
  rw [card_univ] at this
  omega

theorem card_side [Fintype C] (c : C) (i : Fin 2)
    [DecidablePred fun e : BEdge C M => e.block = c ∧ ¬ Inner c i e] :
    #{e : BEdge C M | e.block = c ∧ ¬ Inner c i e} = 9 + 3 * (M c (1 - i) + 1) := by
  classical
  rw [card_filter, sum_eq, sum_eq_single c]
  · fin_cases i <;> simp [Inner, block] <;> omega
  · intro c' _ h
    simp [block, h]
  · simp

end BEdge

open BEdge

section Argument

variable {A C Q : Type} [Fintype A] [Fintype C] [Fintype Q] [DecidableEq A] [DecidableEq C]
  [DecidableEq Q] {nb : C → Fin 3 → A} {M : C → Fin 2 → ℕ} {own : BEdge C M → Q}
  {s n : ℕ} {d : C → ℕ}

/-- The part `p` has two edges at the vertex `a` of `A`. -/
def Cross (nb : C → Fin 3 → A) (own : BEdge C M → Q) (p : Q) (a : A) : Prop :=
  ∃ c k c' k', (c, k) ≠ (c', k') ∧ nb c k = a ∧ nb c' k' = a ∧
    own (port c k) = p ∧ own (port c' k') = p

/-- The set `F` of edges of the skeleton. -/
def Link (nb : C → Fin 3 → A) (own : BEdge C M → Q) (c : C) (k : Fin 3) : Prop :=
  Cross nb own (own (port c k)) (nb c k) ∧ ∃ i, own (hub c k i) = own (port c k)

/-- The hypotheses of the counting argument. The numbers `d c` are the deficits. -/
structure Setup (nb : C → Fin 3 → A) (own : BEdge C M → Q) (s n : ℕ) (d : C → ℕ) : Prop where
  cardA : Fintype.card A = n
  cardC : Fintype.card C = n
  cardQ : Fintype.card Q + 1 = 2 * n
  two_le : 2 ≤ n
  cubic : ∀ a, #{p : C × Fin 3 | nb p.1 p.2 = a} = 3
  size_eq : ∀ c, d c + size M c = 2 * s
  low : ∀ c, 7 ≤ d c
  sum_eq : ∑ c, d c = s + 3 * n
  small : ∀ c i, 3 * (M c i + 1) + 4 ≤ s
  large : 3 * n < s
  part : ∀ p, #{e | own e = p} = s
  tool : ∀ (Z : BEdge C M → Prop) e e', own e = own e' → Z e → ¬ Z e' →
    ∃ f f', own f = own e ∧ own f' = own e ∧ Z f ∧ ¬ Z f' ∧ Meet nb f f'

/-- The sets of edges to which `tool` is applied. An edge from `A` to a port belongs to its end
in `A` if the part `p` has two edges there, and to its block otherwise. -/
def zone (nb : C → Fin 3 → A) (own : BEdge C M → Q) (p : Q) (TA : A → Prop) (TC : C → Prop) :
    BEdge C M → Prop
  | port c k => (Cross nb own p (nb c k) ∧ TA (nb c k)) ∨ (¬ Cross nb own p (nb c k) ∧ TC c)
  | hub c _ _ => TC c
  | rung c _ _ => TC c
  | rail c _ _ _ => TC c

omit [Fintype A] [Fintype C] [Fintype Q] [DecidableEq A] [DecidableEq C] [DecidableEq Q] in
theorem zone_of_not_port {p : Q} {TA : A → Prop} {TC : C → Prop} {e : BEdge C M}
    (h : ¬ e.IsPort) : zone nb own p TA TC e ↔ TC e.block := by
  cases e <;> first | exact absurd trivial h | exact Iff.rfl

namespace Setup

variable (H : Setup nb own s n d)
include H

theorem cross_unique {p q : Q} {a : A} (hp : Cross nb own p a) (hq : Cross nb own q a) :
    p = q := by
  by_contra hne
  obtain ⟨c1, k1, c2, k2, h12, a1, a2, o1, o2⟩ := hp
  obtain ⟨c3, k3, c4, k4, h34, a3, a4, o3, o4⟩ := hq
  have hsub : ({(c1, k1), (c2, k2)} ∪ {(c3, k3), (c4, k4)} : Finset (C × Fin 3)) ⊆
      univ.filter fun p : C × Fin 3 => nb p.1 p.2 = a := by
    intro x hx
    simp only [mem_union, mem_insert, mem_singleton] at hx
    simp only [mem_filter, mem_univ, true_and]
    rcases hx with (rfl | rfl) | rfl | rfl <;> assumption
  have hdisj : Disjoint ({(c1, k1), (c2, k2)} : Finset (C × Fin 3)) {(c3, k3), (c4, k4)} := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_insert, mem_singleton] at hx hx'
    have e1 : own (port x.1 x.2) = p := by rcases hx with rfl | rfl <;> assumption
    have e2 : own (port x.1 x.2) = q := by rcases hx' with rfl | rfl <;> assumption
    exact hne (e1.symm.trans e2)
  have := card_le_card hsub
  rw [H.cubic a, card_union_of_disjoint hdisj, card_pair h12, card_pair h34] at this
  omega

/-- If no link of the part `p` leaves the set given by `TA` and `TC`, then `p` lies completely
in the corresponding zone or completely outside. -/
theorem uniform {p : Q} {TA : A → Prop} {TC : C → Prop}
    (h : ∀ c k, own (port c k) = p → Link nb own c k → (TA (nb c k) ↔ TC c))
    {e e' : BEdge C M} (he : own e = p) (he' : own e' = p) (hz : zone nb own p TA TC e) :
    zone nb own p TA TC e' := by
  by_contra hz'
  obtain ⟨f, f', o, o', z, z', hm⟩ := H.tool _ e e' (he.trans he'.symm) hz hz'
  rw [he] at o o'
  rcases hm with ⟨c, k, c', k', hnb, rfl, rfl⟩ | ⟨c, k, h1, h2⟩ | ⟨c, i, h1, h2⟩
  · by_cases hcc : (c, k) = (c', k')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcc
      exact z' z
    · have hx : Cross nb own p (nb c k) := ⟨c, k, c', k', hcc, rfl, hnb.symm, o, o'⟩
      simp only [zone, ← hnb, hx, true_and, not_true, false_and, or_false] at z z'
      exact z' z
  · have key : ∀ i, own (port c k) = p → own (hub c k i) = p →
        (zone nb own p TA TC (port c k) ↔ TC c) := by
      intro i o1 o2
      by_cases hx : Cross nb own p (nb c k)
      · have := h c k o1 ⟨by rwa [o1], i, o2.trans o1.symm⟩
        simp [zone, hx, this]
      · simp [zone, hx]
    rcases h1 with rfl | ⟨i, rfl⟩ <;> rcases h2 with rfl | ⟨i', rfl⟩
    · exact z' z
    · exact z' ((key i' o o').1 z)
    · exact z' ((key i o' o).2 z)
    · exact z' z
  · have e1 : ∀ g : BEdge C M, InHub c i g → (zone nb own p TA TC g ↔ TC c) := by
      rintro g (⟨k, rfl⟩ | ⟨j, rfl⟩ | ⟨j, b, rfl⟩) <;> exact Iff.rfl
    exact z' ((e1 _ h2).2 ((e1 _ h1).1 z))

omit [DecidableEq C] in
theorem exists_not_port (p : Q) : ∃ e, own e = p ∧ ¬ e.IsPort := by
  classical
  by_contra hno
  push Not at hno
  have : #{e | own e = p} ≤ #{e : BEdge C M | e.IsPort} :=
    card_le_card fun e he => by simpa using hno e (by simpa using he)
  rw [H.part, card_ports, H.cardC] at this
  have := H.large
  omega

/-- Every vertex of `A` at which a part has two edges has a link. -/
theorem exists_link_A {p : Q} {a : A} (ha : Cross nb own p a) :
    ∃ c k, nb c k = a ∧ Link nb own c k := by
  by_contra hno
  push Not at hno
  obtain ⟨c, k, _, _, _, h1, _, h2, _⟩ := id ha
  obtain ⟨e, he, he'⟩ := H.exists_not_port p
  have := H.uniform (TA := (· = a)) (TC := fun _ => False) (p := p) (e := port c k) (e' := e)
    (fun c k _ hl => by simpa using fun h => hno c k h hl) h2 he
    (.inl ⟨h1 ▸ ha, h1⟩)
  exact (zone_of_not_port he').1 this


open scoped Classical in
/-- If all non-port edges in a collection of parts belong to S, its total
port usage is at most nine times the number of blocks in S.
Every outside dangling port has a crossing A vertex; each such vertex has
an in-S link and hence at most two outside port edges. -/
theorem port_bound_cross (P : Finset Q) (S : Finset C)
    (hPS : ∀ e : BEdge C M, own e ∈ P → ¬ e.IsPort → e.block ∈ S) :
    #{e : BEdge C M | own e ∈ P ∧ e.IsPort} ≤ 3 * #S + 2 * #{a : A | ∃ p ∈ P, Cross nb own p a} := by
  classical
  let A0 : Finset A := univ.filter fun a => ∃ p ∈ P, Cross nb own p a
  let ports : Finset (C × Fin 3) := univ.filter fun x => own (port x.1 x.2) ∈ P
  let inside : Finset (C × Fin 3) := ports.filter fun x => x.1 ∈ S
  let outside : Finset (C × Fin 3) := ports.filter fun x => x.1 ∉ S
  have hlink : ∀ a ∈ A0, ∃ x : C × Fin 3, nb x.1 x.2 = a ∧ x.1 ∈ S := by
    intro a ha
    obtain ⟨p,hp,hcross⟩ := (mem_filter.mp ha).2
    obtain ⟨c,k,hn,hl⟩ := H.exists_link_A hcross
    have hown := H.cross_unique hcross (hn ▸ hl.1)
    obtain ⟨i,hi⟩ := hl.2
    have hh : own (hub c k i) ∈ P := by rwa [hi,←hown]
    exact ⟨(c,k),hn,hPS (hub c k i) hh (by simp [IsPort])⟩
  have hA : #A0 ≤ 3 * #S := by
    have hsub : A0 ⊆ (S.product (univ : Finset (Fin 3))).image (fun x => nb x.1 x.2) := by
      intro a ha
      obtain ⟨x,hx,hS⟩ := hlink a ha
      exact mem_image.mpr ⟨x,mem_product.mpr ⟨hS,mem_univ _⟩,hx⟩
    have h := (card_le_card hsub).trans (card_image_le)
    simpa [card_product,mul_comm] using h
  have hins : #inside ≤ 3 * #S := by
    have hsub : inside ⊆ S.product (univ : Finset (Fin 3)) := by
      intro x hx
      exact mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
    have h := card_le_card hsub
    simpa [card_product,mul_comm] using h
  have houtA : ∀ x ∈ outside, nb x.1 x.2 ∈ A0 := by
    rintro ⟨c,k⟩ hx
    have ho := (mem_filter.mp (mem_filter.mp hx).1).2
    have hS := (mem_filter.mp hx).2
    let p := own (port c k)
    obtain ⟨f,hf,hf'⟩ := H.exists_not_port p
    have huni := H.uniform (p:=p) (TA:=fun _=>True) (TC:=fun c=>c∈S)
      (e:=f) (e':=port c k) (fun c' k' he hl => ?_) hf rfl
      ((zone_of_not_port hf').2 (hPS f (hf ▸ ho) hf'))
    · have hcross : Cross nb own p (nb c k) := by
        simpa [zone,hS] using huni
      exact mem_filter.mpr ⟨mem_univ _,p,ho,hcross⟩
    · obtain ⟨i,hi⟩ := hl.2
      have hm : own (hub c' k' i) ∈ P := by rwa [hi,he]
      exact ⟨fun _=>hPS (hub c' k' i) hm (by simp [IsPort]),fun _=>trivial⟩
  have hout : #outside ≤ 2 * #A0 := by
    rw [card_eq_sum_card_fiberwise (f:=fun x : C × Fin 3 => nb x.1 x.2) (t:=A0) houtA]
    calc
      _ ≤ ∑ a ∈ A0, 2 := by
        apply sum_le_sum
        intro a ha
        obtain ⟨x,hx,hS⟩ := hlink a ha
        let F := outside.filter fun y => nb y.1 y.2=a
        have hnot : x ∉ F := by
          intro hm
          exact (mem_filter.mp (mem_filter.mp hm).1).2 hS
        have hsub : insert x F ⊆ univ.filter fun y : C × Fin 3 => nb y.1 y.2=a := by
          intro y hy
          simp only [mem_insert,mem_filter,mem_univ,true_and] at hy ⊢
          rcases hy with rfl|hy
          · exact hx
          · exact (mem_filter.mp hy).2
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hnot,H.cubic a] at hc
        change #F ≤ 2
        omega
      _ = 2 * #A0 := by rw [sum_const,smul_eq_mul,mul_comm]
  have hsum : #inside + #outside = #ports := card_filter_add_card_filter_not (s := ports) _
  have hports : #ports = #{e : BEdge C M | own e ∈ P ∧ e.IsPort} := by
    have hi : Function.Injective (fun x : C × Fin 3 => port (M:=M) x.1 x.2) := by
      intro x y h; cases x; cases y; cases h; rfl
    rw [←card_image_of_injective ports hi]
    congr 1
    ext e
    simp only [ports,mem_image,mem_filter,mem_univ,true_and]
    cases e <;> simp [IsPort]
  change #{e : BEdge C M | own e ∈ P ∧ e.IsPort} ≤ 3 * #S + 2 * #A0
  omega

open scoped Classical in
/-- The original general estimate, retained as a consequence. -/
theorem port_bound (P : Finset Q) (S : Finset C)
    (hPS : ∀ e : BEdge C M, own e ∈ P → ¬ e.IsPort → e.block ∈ S) :
    #{e : BEdge C M | own e ∈ P ∧ e.IsPort} ≤ 9 * #S := by
  classical
  have ha : #{a : A | ∃ p ∈ P, Cross nb own p a} ≤ 3 * #S := by
    have hsub : (univ.filter fun a : A => ∃ p ∈ P, Cross nb own p a) ⊆
        (S.product (univ : Finset (Fin 3))).image (fun x => nb x.1 x.2) := by
      intro a ha
      obtain ⟨p,hp,hcross⟩ := (mem_filter.mp ha).2
      obtain ⟨c,k,hn,hl⟩ := H.exists_link_A hcross
      have hown := H.cross_unique hcross (hn ▸ hl.1)
      obtain ⟨i,hi⟩ := hl.2
      have hh : own (hub c k i) ∈ P := by rwa [hi,←hown]
      exact mem_image.mpr ⟨(c,k),mem_product.mpr ⟨hPS (hub c k i) hh (by simp [IsPort]),mem_univ _⟩,hn⟩
    have h := (card_le_card hsub).trans card_image_le
    simpa [card_product,mul_comm] using h
  have := H.port_bound_cross P S hPS
  omega

open scoped Classical in
/-- If the entire link graph has at most one degree-one vertex on A,
the cap is strictly below eight ports per nonempty collection of blocks. -/
theorem port_bound_gamma (P : Finset Q) (S : Finset C)
    (hPS : ∀ e : BEdge C M, own e ∈ P → ¬ e.IsPort → e.block ∈ S)
    (hγ : #{a : A | degA nb (Link nb own) a = 1} ≤ 1) :
    #{e : BEdge C M | own e ∈ P ∧ e.IsPort} ≤ 6 * #S + 1 := by
  classical
  let A0 : Finset A := univ.filter fun a => ∃ p ∈ P, Cross nb own p a
  let F : Finset (C × Fin 3) := univ.filter fun x => Link nb own x.1 x.2 ∧ nb x.1 x.2 ∈ A0
  have hpos : ∀ a ∈ A0, 1 ≤ degA nb (Link nb own) a := by
    intro a ha
    obtain ⟨p, _, hp⟩ := (mem_filter.mp ha).2
    obtain ⟨c,k,hn,hl⟩ := H.exists_link_A hp
    exact card_pos.2 ⟨(c,k), by simp [hn,hl]⟩
  have hsub : F ⊆ S.product (univ : Finset (Fin 3)) := by
    rintro ⟨c,k⟩ hx
    obtain ⟨hl,ha⟩ := (mem_filter.mp hx).2
    obtain ⟨p,hp,hcross⟩ := (mem_filter.mp ha).2
    have hown := H.cross_unique hcross hl.1
    obtain ⟨i,hi⟩ := hl.2
    have hh : own (hub c k i) ∈ P := by rwa [hi,←hown]
    exact mem_product.mpr ⟨hPS (hub c k i) hh (by simp [IsPort]),mem_univ _⟩
  have hF : #F ≤ 3 * #S := by simpa [card_product,mul_comm] using card_le_card hsub
  have hsum : #F = ∑ a ∈ A0, degA nb (Link nb own) a := by
    rw [card_eq_sum_card_fiberwise (f := fun x : C × Fin 3 => nb x.1 x.2) (t := A0)
      (fun x hx => (mem_filter.mp hx).2.2)]
    refine sum_congr rfl fun a ha => ?_
    rw [degA]
    congr 1
    ext x
    simp only [F,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨hl,_⟩,he⟩
      exact ⟨he,hl⟩
    · rintro ⟨he,hl⟩
      exact ⟨⟨hl,by rwa [he]⟩,he⟩
  have hones : #(A0.filter fun a => degA nb (Link nb own) a = 1) ≤ 1 :=
    (card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩)).trans hγ
  have hpoint : ∀ a ∈ A0, 2 ≤ degA nb (Link nb own) a +
      (if degA nb (Link nb own) a = 1 then 1 else 0) := by
    intro a ha
    have := hpos a ha
    split_ifs <;> omega
  have htot := sum_le_sum hpoint
  rw [sum_const,smul_eq_mul,sum_add_distrib,←card_filter] at htot
  have ht := H.port_bound_cross P S hPS
  change #{e : BEdge C M | own e ∈ P ∧ e.IsPort} ≤ 3 * #S + 2 * #A0 at ht
  omega

open scoped Classical in
/-- If the entire link graph has at most one degree-one vertex on A,
the cap is strictly below eight ports per nonempty collection of blocks. -/
theorem port_bound_gamma_local (P : Finset Q) (S : Finset C)
    (hPS : ∀ e : BEdge C M, own e ∈ P → ¬ e.IsPort → e.block ∈ S)
    (T : Finset A)
    (hγ : ∀ a : A, (∃ p ∈ P, Cross nb own p a) → degA nb (Link nb own) a = 1 → a ∈ T) :
    #{e : BEdge C M | own e ∈ P ∧ e.IsPort} ≤ 6 * #S + #T := by
  classical
  let A0 : Finset A := univ.filter fun a => ∃ p ∈ P, Cross nb own p a
  let F : Finset (C × Fin 3) := univ.filter fun x => Link nb own x.1 x.2 ∧ nb x.1 x.2 ∈ A0
  have hpos : ∀ a ∈ A0, 1 ≤ degA nb (Link nb own) a := by
    intro a ha
    obtain ⟨p, _, hp⟩ := (mem_filter.mp ha).2
    obtain ⟨c,k,hn,hl⟩ := H.exists_link_A hp
    exact card_pos.2 ⟨(c,k), by simp [hn,hl]⟩
  have hsub : F ⊆ S.product (univ : Finset (Fin 3)) := by
    rintro ⟨c,k⟩ hx
    obtain ⟨hl,ha⟩ := (mem_filter.mp hx).2
    obtain ⟨p,hp,hcross⟩ := (mem_filter.mp ha).2
    have hown := H.cross_unique hcross hl.1
    obtain ⟨i,hi⟩ := hl.2
    have hh : own (hub c k i) ∈ P := by rwa [hi,←hown]
    exact mem_product.mpr ⟨hPS (hub c k i) hh (by simp [IsPort]),mem_univ _⟩
  have hF : #F ≤ 3 * #S := by simpa [card_product,mul_comm] using card_le_card hsub
  have hsum : #F = ∑ a ∈ A0, degA nb (Link nb own) a := by
    rw [card_eq_sum_card_fiberwise (f := fun x : C × Fin 3 => nb x.1 x.2) (t := A0)
      (fun x hx => (mem_filter.mp hx).2.2)]
    refine sum_congr rfl fun a ha => ?_
    rw [degA]
    congr 1
    ext x
    simp only [F,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨hl,_⟩,he⟩
      exact ⟨he,hl⟩
    · rintro ⟨he,hl⟩
      exact ⟨⟨hl,by rwa [he]⟩,he⟩
  have hones : #(A0.filter fun a => degA nb (Link nb own) a = 1) ≤ #T :=
    card_le_card fun a ha => hγ a (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp ha).2
  have hpoint : ∀ a ∈ A0, 2 ≤ degA nb (Link nb own) a +
      (if degA nb (Link nb own) a = 1 then 1 else 0) := by
    intro a ha
    have := hpos a ha
    split_ifs <;> omega
  have htot := sum_le_sum hpoint
  rw [sum_const,smul_eq_mul,sum_add_distrib,←card_filter] at htot
  have ht := H.port_bound_cross P S hPS
  change #{e : BEdge C M | own e ∈ P ∧ e.IsPort} ≤ 3 * #S + 2 * #A0 at ht
  omega

open scoped Classical in
/-- At most one part has all its edges in the block `c` or at vertices of `A`. -/
theorem block_unique {p q : Q} {c : C} (hp : ∀ e, own e = p → ¬ e.IsPort → e.block = c)
    (hq : ∀ e, own e = q → ¬ e.IsPort → e.block = c)
    (hcross : #{a | Cross nb own p a} + #{a | Cross nb own q a} ≤ 1) : p = q := by
  classical
  by_contra hne
  have hdisj : Disjoint (univ.filter fun e => own e = p) (univ.filter fun e => own e = q) := by
    rw [disjoint_left]
    intro e h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hsub : (univ.filter fun e => own e = p) ∪ (univ.filter fun e => own e = q) ⊆
      (univ.filter fun e : BEdge C M => own e ∈ ({p,q} : Finset Q) ∧ e.IsPort) ∪
        univ.filter fun e : BEdge C M => ¬ e.IsPort ∧ e.block ∈ ({c} : Finset C) := by
    intro e he
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton] at he ⊢
    by_cases h : e.IsPort
    · exact .inl ⟨by simpa using he,h⟩
    · exact .inr ⟨h, he.elim (fun he => hp e he h) fun he => hq e he h⟩
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_union_of_disjoint hdisj, H.part, H.part, card_blocks, sum_singleton] at h1
  have hport := H.port_bound_cross ({p,q} : Finset Q) ({c} : Finset C) (fun e he hn => by
    simp only [mem_insert,mem_singleton] at he ⊢
    exact he.elim (fun he => hp e he hn) (fun he => hq e he hn))
  have hA0 : #{a : A | ∃ u ∈ ({p,q} : Finset Q), Cross nb own u a} ≤ 1 := by
    have hs : (univ.filter fun a : A => ∃ u ∈ ({p,q} : Finset Q), Cross nb own u a) ⊆
        (univ.filter fun a => Cross nb own p a) ∪ (univ.filter fun a => Cross nb own q a) := by
      intro a ha
      obtain ⟨u,hu,hx⟩ := (mem_filter.mp ha).2
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,hx⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hx⟩))
    exact (card_le_card hs).trans ((card_union_le _ _).trans hcross)
  simp only [card_singleton,mul_one] at hport
  have := H.size_eq c
  have := H.low c
  omega

open scoped Classical in
/-- At deficit seven, two confined parts with at most two crossings fill the block. -/
theorem block_pair_saturation {p q : Q} {c : C} (hp : ∀ e, own e = p → ¬ e.IsPort → e.block = c)
    (hq : ∀ e, own e = q → ¬ e.IsPort → e.block = c)
    (hcross : #{a | Cross nb own p a} + #{a | Cross nb own q a} ≤ 2) (hne : p ≠ q) :
    d c = 7 ∧ #{e : BEdge C M | own e ∈ ({p,q} : Finset Q) ∧ e.IsPort} = 7 ∧
    (∀ e : BEdge C M, ¬ e.IsPort → e.block = c → own e ∈ ({p,q} : Finset Q)) := by
  classical
  have hdisj : Disjoint (univ.filter fun e => own e = p) (univ.filter fun e => own e = q) := by
    rw [disjoint_left]
    intro e h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hsub : (univ.filter fun e => own e = p) ∪ (univ.filter fun e => own e = q) ⊆
      (univ.filter fun e : BEdge C M => own e ∈ ({p,q} : Finset Q) ∧ e.IsPort) ∪
        univ.filter fun e : BEdge C M => ¬ e.IsPort ∧ e.block ∈ ({c} : Finset C) := by
    intro e he
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton] at he ⊢
    by_cases h : e.IsPort
    · exact .inl ⟨by simpa using he,h⟩
    · exact .inr ⟨h, he.elim (fun he => hp e he h) fun he => hq e he h⟩
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_union_of_disjoint hdisj, H.part, H.part, card_blocks, sum_singleton] at h1
  have hport := H.port_bound_cross ({p,q} : Finset Q) ({c} : Finset C) (fun e he hn => by
    simp only [mem_insert,mem_singleton] at he ⊢
    exact he.elim (fun he => hp e he hn) (fun he => hq e he hn))
  have hA0 : #{a : A | ∃ u ∈ ({p,q} : Finset Q), Cross nb own u a} ≤ 2 := by
    have hs : (univ.filter fun a : A => ∃ u ∈ ({p,q} : Finset Q), Cross nb own u a) ⊆
        (univ.filter fun a => Cross nb own p a) ∪ (univ.filter fun a => Cross nb own q a) := by
      intro a ha
      obtain ⟨u,hu,hx⟩ := (mem_filter.mp ha).2
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,hx⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hx⟩))
    exact (card_le_card hs).trans ((card_union_le _ _).trans hcross)
  simp only [card_singleton,mul_one] at hport
  have := H.size_eq c
  have := H.low c
  have hd : d c = 7 := by omega
  have ht : #{e : BEdge C M | own e ∈ ({p,q} : Finset Q) ∧ e.IsPort} = 7 := by omega
  refine ⟨hd,ht,?_⟩
  have hcover := eq_of_subset_of_card_le hsub (by
    rw [card_union_of_disjoint hdisj,H.part,H.part]
    have hb := card_union_le
      (univ.filter fun e : BEdge C M => own e ∈ ({p,q} : Finset Q) ∧ e.IsPort)
      (univ.filter fun e : BEdge C M => ¬ e.IsPort ∧ e.block ∈ ({c} : Finset C))
    rw [ht,card_blocks,sum_singleton] at hb
    omega)
  intro e hn hc
  have hm : e ∈ (univ.filter fun e : BEdge C M => own e ∈ ({p,q} : Finset Q) ∧ e.IsPort) ∪
        univ.filter fun e : BEdge C M => ¬ e.IsPort ∧ e.block ∈ ({c} : Finset C) :=
    mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hn,by simpa using hc⟩))
  rw [← hcover] at hm
  simpa using hm

/-- A part without two edges at a vertex of `A` lies in one block. -/
theorem inside_block {p : Q} (hp : ∀ a, ¬ Cross nb own p a) {e e' : BEdge C M}
    (he : own e = p) (he' : own e' = p) : e'.block = e.block := by
  have key : ∀ f : BEdge C M, zone nb own p (fun _ => True) (· = e.block) f ↔
      f.block = e.block := by
    intro f
    cases f <;> simp [zone, block, hp]
  refine (key e').1 (H.uniform ?_ he he' ((key e).2 rfl))
  intro c k ho hl
  exact absurd (ho ▸ hl.1) (hp _)

/-- Claim 1. A part inside the block `c` blocks one of the ports of `c`. -/
theorem inside_degree {p : Q} (hp : ∀ a, ¬ Cross nb own p a) {e : BEdge C M}
    (he : own e = p) : ∃ k, ¬ Link nb own e.block k := by
  classical
  by_contra hlinks
  push Not at hlinks
  have hmiss : ∀ k : Fin 3, ∃ j : Fin 2, own (hub e.block k j) ≠ p := by
    intro k
    obtain ⟨hx, j, hj⟩ := hlinks k
    refine ⟨j, ?_⟩
    intro ho
    exact hp _ ((hj.symm.trans ho) ▸ hx)
  choose miss hmiss using hmiss
  let P : Finset (BEdge C M) := univ.filter fun f => own f = p
  have hmissPort : ∀ k : Fin 3, own (port e.block k) ≠ p := by
    intro k ho
    exact hp _ (ho ▸ (hlinks k).1)
  let g : Fin 3 × Bool → BEdge C M := fun x =>
    if x.2 then hub e.block x.1 (miss x.1) else port e.block x.1
  let E : Finset (BEdge C M) := univ.image g
  have hcardP : #P = s := H.part p
  have hinj : Function.Injective g := by
    let key : BEdge C M → Fin 3 × Bool
      | hub _ k _ => (k,true)
      | port _ k => (k,false)
      | _ => (0,false)
    have hi : Function.LeftInverse key g := by
      rintro ⟨k,b⟩
      cases b <;> rfl
    exact hi.injective
  have hcardE : #E = 6 := by
    change #(univ.image g) = 6
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin]
    decide
  have hdisj : Disjoint P E := by
    rw [disjoint_left]
    intro f hf hg
    obtain ⟨⟨k,b⟩, _, rfl⟩ := mem_image.mp hg
    cases b
    · exact hmissPort k (mem_filter.mp hf).2
    · exact hmiss k (mem_filter.mp hf).2
  have hinner : ∀ i, ∃ f, own f = p ∧ Inner e.block i f := by
    intro i
    by_contra hno
    push Not at hno
    have hsub : P ∪ E ⊆ (univ.filter fun f : BEdge C M => f.block = e.block ∧ ¬ Inner e.block i f) := by
      intro f hf
      rcases mem_union.mp hf with hf | hf
      · have ho : own f = p := (mem_filter.mp hf).2
        exact mem_filter.mpr ⟨mem_univ _, H.inside_block hp he ho, hno f ho⟩
      · obtain ⟨⟨k,b⟩, _, rfl⟩ := mem_image.mp hf
        cases b <;> exact mem_filter.mpr ⟨mem_univ _, rfl, by exact not_false⟩
    have hh := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hcardP, hcardE, card_side] at hh
    have := H.small e.block (1 - i)
    omega
  obtain ⟨f0, o0, h0⟩ := hinner 0
  obtain ⟨f1, o1, h1⟩ := hinner 1
  let Z : BEdge C M → Prop
    | port c k => own (hub c k 0) = p
    | hub _ _ i => i = 0
    | rung _ i _ => i = 0
    | rail _ i _ _ => i = 0
  have z0 : Z f0 := by cases f0 <;> simp_all [Inner, Z]
  have z1 : ¬ Z f1 := by cases f1 <;> simp_all [Inner, Z]
  obtain ⟨f, f', o, o', z, z', hm⟩ := H.tool Z f0 f1 (o0.trans o1.symm) z0 z1
  rw [o0] at o o'
  have hboth : ∃ c k, own (hub c k 0) = p ∧ own (hub c k 1) = p := by
    rcases hm with ⟨c, k, c', k', hnb, rfl, rfl⟩ | ⟨c, k, h1, h2⟩ | ⟨c, i, h1, h2⟩
    · by_cases hcc : (c, k) = (c', k')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcc
        exact absurd z z'
      · exact absurd ⟨c, k, c', k', hcc, rfl, hnb.symm, o, o'⟩ (hp (nb c k))
    · refine ⟨c, k, ?_⟩
      have hi : ∀ i : Fin 2, i ≠ 0 → i = 1 := by decide
      rcases h1 with rfl | ⟨i, rfl⟩ <;> rcases h2 with rfl | ⟨i', rfl⟩
      · exact absurd z z'
      · exact ⟨z, hi i' z' ▸ o'⟩
      · have z : i = 0 := z
        subst z
        exact absurd o z'
      · have z : i = 0 := z
        subst z
        exact ⟨o, hi i' z' ▸ o'⟩
    · have e1 : ∀ g : BEdge C M, InHub c i g → (Z g ↔ i = 0) := by
        rintro g (⟨k, rfl⟩ | ⟨j, rfl⟩ | ⟨j, b, rfl⟩) <;> exact Iff.rfl
      exact absurd ((e1 _ h2).2 ((e1 _ h1).1 z)) z'
  obtain ⟨c, k, h2, h3⟩ := hboth
  have hc : c = e.block := H.inside_block hp he h2
  subst hc
  obtain ⟨hx, i, hi⟩ := hlinks k
  have : own (port e.block k) = p := by
    rw [← hi]
    fin_cases i <;> assumption
  exact hp _ (this ▸ hx)

/-- Claim 4, first form. If `p` has two edges only at `a`, and `c` is the only block linked to
`a`, then `p` is in the block `c`. -/
theorem single {p : Q} {a : A} {c : C} (ha : Cross nb own p a)
    (hall : ∀ a', Cross nb own p a' → a' = a)
    (hc : ∀ c' k, nb c' k = a → Link nb own c' k → c' = c)
    (e : BEdge C M) (he : own e = p) (he' : ¬ e.IsPort) : e.block = c := by
  obtain ⟨c1, k1, _, _, _, h1, _, h2, _⟩ := id ha
  have := H.uniform (TA := (· = a)) (TC := (· = c)) (p := p) (e := port c1 k1) (e' := e)
    (fun c' k ho hl => ?_) h2 he (.inl ⟨h1 ▸ ha, h1⟩)
  · exact (zone_of_not_port he').1 this
  · have := hall _ (ho ▸ hl.1)
    simp only [this, true_iff]
    exact hc c' k this hl

/-- Claim 4, second form, for a part with two edges at each of two vertices of `A`. -/
theorem double {p : Q} {a a' : A} {c c' : C} (hne : a ≠ a') (ha : Cross nb own p a)
    (ha' : Cross nb own p a') (hall : ∀ b, Cross nb own p b → b = a ∨ b = a')
    (hc : ∀ c1 k, nb c1 k = a → Link nb own c1 k → c1 = c)
    (hc' : ∀ c1 k, nb c1 k = a' → Link nb own c1 k → c1 = c')
    (e : BEdge C M) (he : own e = p) (he' : ¬ e.IsPort) : e.block = c := by
  obtain ⟨c1, k1, _, _, _, h1, _, h2, _⟩ := id ha
  obtain ⟨c2, k2, _, _, _, h3, _, h4, _⟩ := id ha'
  by_cases hcc : c = c'
  · subst hcc
    have := H.uniform (TA := fun _ => True) (TC := (· = c)) (p := p) (e := port c1 k1) (e' := e)
      (fun c' k ho hl => ?_) h2 he (.inl ⟨h1 ▸ ha, trivial⟩)
    · exact (zone_of_not_port he').1 this
    · simp only [true_iff]
      exact (hall _ (ho ▸ hl.1)).elim (fun h => hc c' k h hl) fun h => hc' c' k h hl
  · exfalso
    have := H.uniform (TA := (· = a)) (TC := (· = c)) (p := p) (e := port c1 k1)
      (e' := port c2 k2) (fun c3 k ho hl => ?_) h2 h4 (.inl ⟨h1 ▸ ha, h1⟩)
    · rcases this with ⟨_, h⟩ | ⟨h, _⟩
      · exact hne (h.symm.trans h3)
      · exact h (h3 ▸ ha')
    · rcases hall _ (ho ▸ hl.1) with h | h
      · simp only [h, true_iff]
        exact hc _ _ h hl
      · have h5 := hc' _ _ h hl
        rw [h, h5]
        exact ⟨fun h => absurd h.symm hne, fun h => absurd h.symm hcc⟩


end Setup
end Argument
end ConnectedEdgePartitions
