import PendantProjection
import Init.Omega
import Mathlib.Data.Finset.Card

namespace PendantExtension

variable {V W : Type*}

/-- Every contiguous all-new block lies on one owner. -/
theorem new_block_owner (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) : ∀ (q : List (V ⊕ W)) (w : W),
    NoOld (Sum.inr w::q) →
    (Sum.inr w::q).IsChain (adj r owner depth) →
    ∀ x∈(Sum.inr w::q), ∃ u : W, x=Sum.inr u ∧ owner u=owner w := by
  intro q
  induction q with
  | nil =>
    intro w hn hc x hx
    have he : x=Sum.inr w := by simpa using hx
    exact ⟨w,he,rfl⟩
  | cons x xs ih =>
    intro w hn hc z hz
    cases x with
    | inl a => exact False.elim (hn a (by simp))
    | inr u =>
      have hpair := List.isChain_cons_cons.mp hc
      have hu : owner w=owner u ∧
          (depth u=depth w+1 ∨ depth w=depth u+1) := hpair.1
      rcases List.mem_cons.mp hz with h|h
      · exact ⟨w,h,rfl⟩
      · obtain ⟨v,hv,hve⟩ := ih u (noOld_tail hn) hpair.2 z h
        exact ⟨v,hv,hve.trans hu.1.symm⟩

def depthTag (depth : W → Nat) : V ⊕ W → Nat
  | .inl _ => 0
  | .inr w => depth w

/-- At most one new tag for each owner-coordinate pair. Uniform cap t
    permits at most t vertices on a contiguous simple all-new segment. -/
theorem new_block_length_le (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (t : Nat)
    (hinj : ∀ u v, owner u=owner v → depth u=depth v → u=v)
    (hdepth : ∀ w, depth w<t)
    (p : List (V ⊕ W)) (hn : p.Nodup) (hc : p.IsChain (adj r owner depth))
    (hno : NoOld p) : p.length≤t := by
  cases p with
  | nil => simp
  | cons x q =>
    cases x with
    | inl a => exact False.elim (hno a (by simp))
    | inr w =>
      let p : List (V ⊕ W) := Sum.inr w::q
      have hown := new_block_owner r owner depth q w hno hc
      let ds := p.map (depthTag depth)
      have hdN : ds.Nodup := by
        apply List.Nodup.map_on _ hn
        intro x hx y hy he
        obtain ⟨u,rfl,hu⟩ := hown x hx
        obtain ⟨v,rfl,hv⟩ := hown y hy
        have hval : depth u=depth v := he
        exact congrArg Sum.inr (hinj u v (hu.trans hv.symm) hval)
      have hsub : ds.toFinset ⊆ Finset.range t := by
        intro d hd
        obtain ⟨x,hx,hxe⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
        obtain ⟨u,rfl,_⟩ := hown x hx
        have he : depth u=d := hxe
        exact Finset.mem_range.mpr (he ▸ hdepth u)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hdN,Finset.card_range] at hcard
      simpa [ds,p] using hcard

theorem uniform_frame (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (t : Nat)
    (hinj : ∀ u v, owner u=owner v → depth u=depth v → u=v)
    (hdepth : ∀ w, depth w<t)
    (p : List (V ⊕ W)) (hn : p.Nodup) (hc : p.IsChain (adj r owner depth)) :
    ∃ pre post : List (V ⊕ W),
      p=pre++(project p).map Sum.inl++post ∧
      NoOld pre ∧ NoOld post ∧ pre.length≤t ∧ post.length≤t := by
  obtain ⟨pre,mid,post,he,hp,hq⟩ := split_old_interval r owner depth p hn hc
  have hproj : project p=mid := by rw [he]; exact project_interval pre post mid hp hq
  rw [he] at hn hc
  have hpl := new_block_length_le r owner depth t hinj hdepth pre
    hn.of_append_left.of_append_left hc.left_of_append.left_of_append hp
  have hql := new_block_length_le r owner depth t hinj hdepth post
    hn.of_append_right hc.right_of_append hq
  exact ⟨pre,post,by rw [hproj]; exact he,hp,hq,hpl,hql⟩

/-- A uniform old maximum L and arm cap t imply a global new bound.
    This includes empty, all-new, one-old and partial arms. -/
theorem uniform_upper (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (t L : Nat)
    (hinj : ∀ u v, owner u=owner v → depth u=depth v → u=v)
    (hdepth : ∀ w, depth w<t)
    (hL : ∀ q : List V, q.Nodup → q.IsChain r → q.length-1≤L)
    (p : List (V ⊕ W)) (hn : p.Nodup) (hc : p.IsChain (adj r owner depth)) :
    p.length-1≤L+2*t := by
  obtain ⟨pre,post,he,_,_,hp,hq⟩ := uniform_frame r owner depth t hinj hdepth p hn hc
  have hs := project_simple r owner depth p hn hc
  have hm := hL (project p) hs.1 hs.2
  have hlen : p.length=pre.length+(project p).length+post.length := by
    calc
      p.length = (pre++(project p).map Sum.inl++post).length := congrArg List.length he
      _ = _ := by simp [Nat.add_assoc]
  omega

/-- Every path reaching the global upper bound with L>0 projects to an
    old longest path with at least two vertices, and both outer segments
    have the full cap t. For t=0 the segments have length zero. -/
theorem uniform_tie_projects (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (t L : Nat)
    (hinj : ∀ u v, owner u=owner v → depth u=depth v → u=v)
    (hdepth : ∀ w, depth w<t)
    (hL : ∀ q : List V, q.Nodup → q.IsChain r → q.length-1≤L)
    (hLpos : 0<L)
    (p : List (V ⊕ W)) (hn : p.Nodup) (hc : p.IsChain (adj r owner depth))
    (heq : p.length-1=L+2*t) :
    (project p).Nodup ∧ (project p).IsChain r ∧ (project p).length-1=L ∧
      2≤(project p).length ∧
      ∃ pre post : List (V ⊕ W),
        p=pre++(project p).map Sum.inl++post ∧
        NoOld pre ∧ NoOld post ∧ pre.length=t ∧ post.length=t := by
  obtain ⟨pre,post,he,hpre,hpost,hp,hq⟩ := uniform_frame r owner depth t hinj hdepth p hn hc
  have hs := project_simple r owner depth p hn hc
  have hm := hL (project p) hs.1 hs.2
  have hlen : p.length=pre.length+(project p).length+post.length := by
    calc
      p.length = (pre++(project p).map Sum.inl++post).length := congrArg List.length he
      _ = _ := by simp [Nat.add_assoc]
  exact ⟨hs.1,hs.2,by omega,by omega,pre,post,he,hpre,hpost,by omega,by omega⟩

/-- With a singleton old interval, two nonempty new tails would use the
    very same owner-coordinate zero tag. That is forbidden by Nodup. -/
theorem single_old_one_tail (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat)
    (hinj : ∀ u v, owner u=owner v → depth u=depth v → u=v)
    (a : V) (pre post : List (V ⊕ W)) (hp : NoOld pre) (hq : NoOld post)
    (hn : (pre++[Sum.inl a]++post).Nodup)
    (hc : (pre++[Sum.inl a]++post).IsChain (adj r owner depth)) :
    pre=[] ∨ post=[] := by
  cases hrev : pre.reverse with
  | nil =>
    exact Or.inl (by simpa using congrArg List.reverse hrev)
  | cons x xs =>
    cases post with
    | nil => exact Or.inr rfl
    | cons y ys =>
      have hpre : pre=xs.reverse++[x] := by
        simpa [List.reverse_cons] using congrArg List.reverse hrev
      have hx : x∈pre := by rw [hpre]; simp
      have hy : y∈y::ys := by simp
      cases x with
      | inl b => exact False.elim (hp b hx)
      | inr u =>
        cases y with
        | inl b => exact False.elim (hq b hy)
        | inr v =>
          have hc' : (xs.reverse++Sum.inr u::Sum.inl a::Sum.inr v::ys).IsChain
              (adj r owner depth) := by simpa [hpre,List.append_assoc] using hc
          have hn' : (xs.reverse++Sum.inr u::Sum.inl a::Sum.inr v::ys).Nodup := by
            simpa [hpre,List.append_assoc] using hn
          have hleft : owner u=a ∧ depth u=0 :=
            (List.isChain_append_cons_cons.mp hc').2.1
          have hright : owner v=a ∧ depth v=0 :=
            (List.isChain_cons_cons.mp (List.isChain_append_cons_cons.mp hc').2.2).1
          have huv : u=v := hinj u v (hleft.1.trans hright.1.symm)
            (hleft.2.trans hright.2.symm)
          exact False.elim ((List.nodup_cons.mp hn'.of_append_right).1 (by simp [huv]))

theorem single_old_upper (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (t : Nat)
    (hinj : ∀ u v, owner u=owner v → depth u=depth v → u=v)
    (hdepth : ∀ w, depth w<t)
    (a : V) (pre post : List (V ⊕ W)) (hp : NoOld pre) (hq : NoOld post)
    (hn : (pre++[Sum.inl a]++post).Nodup)
    (hc : (pre++[Sum.inl a]++post).IsChain (adj r owner depth)) :
    (pre++[Sum.inl a]++post).length-1≤t := by
  have hp' := new_block_length_le r owner depth t hinj hdepth pre
    hn.of_append_left.of_append_left hc.left_of_append.left_of_append hp
  have hq' := new_block_length_le r owner depth t hinj hdepth post
    hn.of_append_right hc.right_of_append hq
  rcases single_old_one_tail r owner depth hinj a pre post hp hq hn hc with h|h
  · simp [h] <;> omega
  · simp [h] <;> omega

theorem all_new_short (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (t : Nat)
    (hinj : ∀ u v, owner u=owner v → depth u=depth v → u=v)
    (hdepth : ∀ w, depth w<t)
    (p : List (V ⊕ W)) (hn : p.Nodup) (hc : p.IsChain (adj r owner depth))
    (hno : NoOld p) (hpos : 0<t) : p.length-1<t := by
  have h := new_block_length_le r owner depth t hinj hdepth p hn hc hno
  omega

end PendantExtension
