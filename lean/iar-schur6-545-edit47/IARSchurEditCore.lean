import Init
import Init.Data.List.Erase
import Init.Data.List.FinRange
import Init.Omega

namespace SchurEdit

abbrev Color := Fin 6
abbrev Coloring := Nat → Color
abbrev Assignment := Nat × Color

def SchurFree (n : Nat) (g : Coloring) : Prop :=
  ∀ a b : Nat, 0 < a → 0 < b → a+b ≤ n →
    ¬ (g a = g b ∧ g b = g (a+b))

def changed (n : Nat) (old g : Coloring) : List Nat :=
  (List.range' 1 n).filter (fun x => decide (g x ≠ old x))

theorem mem_changed {n x : Nat} {old g : Coloring}
    (hx : x ∈ List.range' 1 n) (hd : g x ≠ old x) :
    x ∈ changed n old g :=
  List.mem_filter.mpr ⟨hx, decide_eq_true hd⟩

/-- Every disjoint block hits a list: there are at least as many entries. -/
theorem disjoint_hits (blocks : List (List Nat)) (C : List Nat)
    (hn : blocks.flatten.Nodup)
    (hh : ∀ b ∈ blocks, ∃ x ∈ b, x ∈ C) :
    blocks.length ≤ C.length := by
  induction blocks generalizing C with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨x, hx, hxC⟩ := hh b (by simp)
    have hn' : (b ++ bs.flatten).Nodup := by
      simpa only [List.flatten_cons] using hn
    have hnd := List.nodup_append.mp hn'
    have hh' : ∀ d ∈ bs, ∃ y ∈ d, y ∈ C.erase x := by
      intro d hd
      obtain ⟨y, hy, hyC⟩ := hh d (by simp [hd])
      have hne : y ≠ x :=
        (hnd.2.2 x hx y (List.mem_flatten_of_mem hd hy)).symm
      exact ⟨y, hy, (List.mem_erase_of_ne hne).mpr hyC⟩
    have hle := ih (C.erase x) hnd.2.1 hh'
    rw [List.length_erase_of_mem hxC] at hle
    have hp := List.length_pos_of_mem hxC
    simp only [List.length_cons]
    omega

structure Block where
  a : Nat
  b : Nat
  k : Color
  support : List Nat
  deriving DecidableEq

def BlockGood (n : Nat) (old : Coloring) (req : List Assignment) (B : Block) : Prop :=
  0 < B.a ∧ 0 < B.b ∧ B.a+B.b ≤ n+1 ∧
  (∀ x ∈ B.support, x ∈ List.range' 1 n ∧ old x = B.k) ∧
  (∀ x ∈ [B.a,B.b,B.a+B.b], x ∈ B.support ∨ (x,B.k) ∈ req)

instance (n : Nat) (old : Coloring) (req : List Assignment) (B : Block) :
    Decidable (BlockGood n old req B) := by
  unfold BlockGood
  infer_instance

theorem block_hits {n : Nat} {old g : Coloring} {req : List Assignment}
    (hfree : SchurFree (n+1) g)
    (hr : ∀ q ∈ req, g q.1 = q.2) {B : Block}
    (hb : BlockGood n old req B) :
    ∃ x ∈ B.support, x ∈ changed n old g := by
  rcases hb with ⟨ha,hb,hs,hOld,hReq⟩
  by_cases hex : ∃ x ∈ B.support, x ∈ changed n old g
  · exact hex
  · exfalso
    have eq : ∀ x ∈ [B.a,B.b,B.a+B.b], g x = B.k := by
      intro x hx
      rcases hReq x hx with hSupp | hAss
      · obtain ⟨hmem,hcol⟩ := hOld x hSupp
        by_cases h : g x = old x
        · exact h.trans hcol
        · exact False.elim (hex ⟨x,hSupp,mem_changed hmem h⟩)
      · exact hr (x,B.k) hAss
    exact hfree B.a B.b ha hb hs
      ⟨(eq B.a (by simp)).trans (eq B.b (by simp)).symm,
       (eq B.b (by simp)).trans (eq (B.a+B.b) (by simp)).symm⟩

def PackGood (n : Nat) (old : Coloring) (req : List Assignment)
    (blocks : List Block) (k : Nat) : Prop :=
  k ≤ blocks.length ∧ (blocks.map Block.support).flatten.Nodup ∧
  ∀ B ∈ blocks, BlockGood n old req B

instance (n : Nat) (old : Coloring) (req : List Assignment)
    (blocks : List Block) (k : Nat) : Decidable (PackGood n old req blocks k) := by
  unfold PackGood
  infer_instance

theorem pack_sound {n k : Nat} {old g : Coloring} {req : List Assignment}
    {blocks : List Block} (hfree : SchurFree (n+1) g)
    (hr : ∀ q ∈ req, g q.1 = q.2)
    (hpack : PackGood n old req blocks k) :
    k ≤ (changed n old g).length := by
  obtain ⟨hk,hn,hb⟩ := hpack
  have hs : ∀ b ∈ blocks.map Block.support, ∃ x ∈ b, x ∈ changed n old g := by
    intro b hm
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hm
    exact block_hits hfree hr (hb B hB)
  have h := disjoint_hits (blocks.map Block.support) (changed n old g) hn hs
  exact Nat.le_trans hk (by simpa using h)

def options (c : Color) (p : Nat × Nat) : List Assignment :=
  [p.1,p.2].flatMap (fun x =>
    ((List.finRange 6).filter (fun k => decide (k ≠ c))).map (fun k => (x,k)))

def casesFor (c : Color) : List (Nat × Nat) → List (List Assignment)
  | [] => [[]]
  | p::ps => (options c p).flatMap (fun q =>
      (casesFor c ps).map (fun qs => q::qs))

theorem case_exists {n : Nat} {g : Coloring} {c : Color}
    (ps : List (Nat × Nat))
    (hfree : SchurFree (n+1) g) (hc : g (n+1) = c)
    (hp : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 = n+1) :
    ∃ qs ∈ casesFor c ps, ∀ q ∈ qs, g q.1 = q.2 := by
  induction ps with
  | nil => exact ⟨[], by simp [casesFor], by simp⟩
  | cons p ps ih =>
    obtain ⟨ha,hb,hs⟩ := hp p (by simp)
    have h : ∃ x ∈ [p.1,p.2], g x ≠ c := by
      by_cases h1 : g p.1 = c
      · have h2 : g p.2 ≠ c := by
          intro h2
          exact hfree p.1 p.2 ha hb (Nat.le_of_eq hs)
            ⟨h1.trans h2.symm, h2.trans ((congrArg g hs).trans hc).symm⟩
        exact ⟨p.2, by simp, h2⟩
      · exact ⟨p.1, by simp, h1⟩
    obtain ⟨x,hx,hxc⟩ := h
    have hopt : (x,g x) ∈ options c p := by
      apply List.mem_flatMap.mpr
      refine ⟨x,hx,List.mem_map_of_mem ?_⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange (g x), decide_eq_true hxc⟩
    obtain ⟨qs,hqs,hval⟩ := ih (fun p hmem => hp p (by simp [hmem]))
    refine ⟨(x,g x)::qs, ?_, ?_⟩
    · apply List.mem_flatMap.mpr
      exact ⟨(x,g x),hopt,List.mem_map_of_mem hqs⟩
    · intro q hq
      rcases List.mem_cons.mp hq with heq | hm
      · subst q; rfl
      · exact hval q hm

structure Row where
  req : List Assignment
  extra : List Block
  deriving DecidableEq

def RowGood (n k : Nat) (old : Coloring) (c : Color)
    (primary : List Block) (r : Row) : Prop :=
  PackGood n old ((n+1,c)::r.req) (primary ++ r.extra) k

instance (n k : Nat) (old : Coloring) (c : Color)
    (primary : List Block) (r : Row) : Decidable (RowGood n k old c primary r) := by
  unfold RowGood
  infer_instance

theorem color_case_bound {n k : Nat} {old g : Coloring} {c : Color}
    (primary : List Block) (selected : List (Nat × Nat)) (rows : List Row)
    (hfree : SchurFree (n+1) g) (hc : g (n+1) = c)
    (hp : ∀ p ∈ selected, 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 = n+1)
    (hcov : casesFor c selected ⊆ rows.map Row.req)
    (hgood : ∀ r ∈ rows, RowGood n k old c primary r) :
    k ≤ (changed n old g).length := by
  obtain ⟨qs,hqs,hval⟩ := case_exists selected hfree hc hp
  obtain ⟨r,hr,heq⟩ := List.mem_map.mp (hcov hqs)
  apply pack_sound hfree (req := (n+1,c)::r.req)
  · intro q hq
    rcases List.mem_cons.mp hq with he | hm
    · subst q; exact hc
    · exact hval q (by simpa [heq] using hm)
  · exact hgood r hr

end SchurEdit
