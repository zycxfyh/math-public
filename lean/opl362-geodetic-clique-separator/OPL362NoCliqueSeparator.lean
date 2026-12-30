-- UNCOMPILED, original geodetic clique theorem consumer, exact b7808.
import OPL362CliqueSeparator

namespace GeodeticClique
open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

-- Actual set-induced graph, not an additional graph model.
private def region (S : Set V) (a : ↥(Sᶜ)) (x : V) : Prop :=
  ∃ hx : x ∈ Sᶜ, (G.induce Sᶜ).Reachable a ⟨x,hx⟩

private theorem region_out (S : Set V) (a : ↥(Sᶜ)) {x : V}
    (hx : region G S a x) : x ∉ S := by
  obtain ⟨h,_⟩ := hx
  exact h

private theorem region_step (S : Set V) (a : ↥(Sᶜ)) {x y : V}
    (hx : region G S a x) (hy : y ∉ S) (hxy : G.Adj x y) :
    region G S a y := by
  obtain ⟨hx,hr⟩ := hx
  have h : (G.induce Sᶜ).Adj ⟨x,hx⟩ ⟨y,hy⟩ := hxy
  exact ⟨hy,hr.trans h.reachable⟩

private theorem region_conn (S : Set V) (a : ↥(Sᶜ)) :
    ExteriorConnected G (region G S a) := by
  intro x y hx hy
  obtain ⟨hx,hax⟩ := hx
  obtain ⟨hy,hay⟩ := hy
  have hxy := ((G.induce Sᶜ).reachable_iff_reflTransGen ⟨x,hx⟩ ⟨y,hy⟩).mp
    (hax.symm.trans hay)
  have walk {u v : ↥(Sᶜ)} (h : Relation.ReflTransGen (G.induce Sᶜ).Adj u v)
      (hu : region G S a u.val) :
      region G S a v.val ∧ Relation.ReflTransGen
        (fun b c => region G S a b ∧ region G S a c ∧ G.Adj b c) u.val v.val := by
    induction h with
    | refl => exact ⟨hu,.refl⟩
    | @tail m n h edge ih =>
        obtain ⟨hm, hp⟩ := ih
        have hn := region_step G S a (x := m.val) (y := n.val) hm n.property edge
        exact ⟨hn,hp.tail ⟨hm,hn,edge⟩⟩
  exact (walk hxy ⟨hx,hax⟩).2

-- Closure along reachability in any induced graph, given an edge closure.
private theorem propagate (T : Set V) (C : V → Prop)
    (step : ∀ u v : T, C u.val → (G.induce T).Adj u v → C v.val)
    {u v : T} (h : (G.induce T).Reachable u v) (hu : C u.val) : C v.val := by
  have h' := ((G.induce T).reachable_iff_reflTransGen u v).mp h
  clear h
  induction h' with
  | refl => exact hu
  | tail _ he ih => exact step _ _ ih he

private theorem region_attach (S : Set V) (a b : ↥(Sᶜ))
    (hsep : ¬ (G.induce Sᶜ).Reachable a b) (hc : G.Connected)
    (hdelete : ∀ p : V, (G.induce ({p} : Set V)ᶜ).Preconnected) :
    AttachedTwice G (fun x => x ∈ S) (region G S a) := by
  classical
  let C := region G S a
  have ha : C a.val := ⟨a.property,Reachable.rfl⟩
  have hb : ¬ C b.val := by
    rintro ⟨_,h⟩
    exact hsep h
  have hone : ∃ x p, C x ∧ p ∈ S ∧ G.Adj x p := by
    by_contra h
    have he : ∀ u v : (Set.univ : Set V), C u.val →
        (G.induce Set.univ).Adj u v → C v.val := by
      intro u v hu huv
      by_cases hs : v.val ∈ S
      · exact False.elim (h ⟨u.val,v.val,hu,hs,huv⟩)
      · exact region_step G S a hu hs huv
    have hpath : (G.induce (Set.univ : Set V)).Reachable
        ⟨a.val,Set.mem_univ _⟩ ⟨b.val,Set.mem_univ _⟩ := by
      obtain ⟨w⟩ := hc a.val b.val
      exact ⟨w.induce Set.univ (fun x _ => Set.mem_univ x)⟩
    exact hb (propagate G Set.univ C he hpath ha)
  obtain ⟨x,p,hx,hp,hxp⟩ := hone
  by_contra ht
  have he : ∀ u v : ↥(({p} : Set V)ᶜ), C u.val →
      (G.induce ({p} : Set V)ᶜ).Adj u v → C v.val := by
    intro u v hu huv
    by_cases hs : v.val ∈ S
    · have hne : p ≠ v.val := fun h => v.property (by simp [h])
      exact False.elim (ht ⟨x,u.val,p,v.val,hx,hu,hp,hs,hne,hxp,huv⟩)
    · exact region_step G S a hu hs huv
  have hae : a.val ∈ ({p} : Set V)ᶜ := by
    intro h
    have e : a.val = p := by simpa using h
    exact a.property (e.symm ▸ hp)
  have hbe : b.val ∈ ({p} : Set V)ᶜ := by
    intro h
    have e : b.val = p := by simpa using h
    exact b.property (e.symm ▸ hp)
  exact hb (propagate G _ C he (hdelete p ⟨a.val,hae⟩ ⟨b.val,hbe⟩) ha)

-- Native Preconnected on the induced complement avoids the empty-set caveat:
-- no two surviving vertices can be disconnected by deletion of a clique.
theorem no_clique_separator_of_delete_vertex_preconnected
    (hg : Geodetic G) (hdelete : ∀ p : V, (G.induce ({p} : Set V)ᶜ).Preconnected)
    (S : Set V) (hS : ∀ p q, p ∈ S → q ∈ S → p ≠ q → G.Adj p q) :
    (G.induce Sᶜ).Preconnected := by
  classical
  intro a b
  by_contra h
  let C := region G S a
  let D := region G S b
  have hcross : ∀ x y, C x → D y → ∀ w : G.Walk x y,
      ∃ s, s ∈ S ∧ s ∈ w.support := by
    intro x y hx hy w
    obtain ⟨hx,hax⟩ := hx
    obtain ⟨hy,hby⟩ := hy
    by_contra hn
    have hw : ∀ z ∈ w.support, z ∈ Sᶜ := by
      intro z hz hs
      exact hn ⟨z,hs,hz⟩
    have hxy : (G.induce Sᶜ).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := ⟨w.induce Sᶜ hw⟩
    exact h (hax.trans (hxy.trans hby.symm))
  exact no_two_attached_regions G hg (fun x => x ∈ S) C D hS
    (fun _ => region_out G S a) (fun _ => region_out G S b)
    (region_conn G S a) (region_conn G S b)
    (region_attach G S a b h hg.1 hdelete)
    (region_attach G S b a (fun hb => h hb.symm) hg.1 hdelete) hcross

end GeodeticClique
