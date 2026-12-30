-- UNCOMPILED actual graph statement: no two multiply attached exterior components.
import OPL362GraphInterval
import OPL362CliqueComponents

namespace GeodeticClique
open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

def ExteriorConnected (C : V → Prop) : Prop :=
  ∀ x y, C x → C y →
    Relation.ReflTransGen (fun a b => C a ∧ C b ∧ G.Adj a b) x y

def AttachedTwice (S C : V → Prop) : Prop :=
  ∃ x y p q, C x ∧ C y ∧ S p ∧ S q ∧ p ≠ q ∧ G.Adj x p ∧ G.Adj y q

theorem graph_nearest (S : V → Prop) (hs : ∃ p, S p) (x : V) :
    ∃ p, Nearest G.dist S x p := by
  classical
  obtain ⟨r, hr⟩ := hs
  have hex : ∃ k : Nat, ∃ p, S p ∧ G.dist x p = k :=
    ⟨G.dist x r, r, hr, rfl⟩
  obtain ⟨p, hp, he⟩ := Nat.find_spec hex
  refine ⟨p, hp, ?_⟩
  intro q hq
  rw [he]
  exact Nat.find_min' hex ⟨q, hq, rfl⟩

theorem graph_component_equidistant (hg : Geodetic G)
    (S C : V → Prop) (hS : ∀ p q, S p → S q → p ≠ q → G.Adj p q)
    (hout : ∀ x, C x → ¬ S x) (hconn : ExteriorConnected G C)
    (hattach : AttachedTwice G S C) :
    ∃ z, C z ∧ Equidistant G.dist S z := by
  obtain ⟨x,y,p,q,hx,hy,hp,hq,hpq,hxp,hyq⟩ := hattach
  have hcl : CliqueMetric G.dist S := fun a b ha hb hab =>
    SimpleGraph.dist_eq_one_iff_adj.mpr (hS a b ha hb hab)
  have hpos : ∀ a b, C a → S b → 0 < G.dist a b := by
    intro a b ha hb
    apply hg.1.pos_dist_of_ne
    intro h
    exact hout a ha (by simpa [h] using hb)
  have hconn' : ∀ a b, C a → C b → Relation.ReflTransGen (ExteriorStep G.dist C) a b := by
    intro a b ha hb
    refine Relation.ReflTransGen.mono (r := fun u v => C u ∧ C v ∧ G.Adj u v) (p := ExteriorStep G.dist C) ?_ a b (hconn a b ha hb)
    intro u v h
    exact ⟨h.1,h.2.1,SimpleGraph.dist_eq_one_iff_adj.mpr h.2.2⟩
  exact component_equidistant G.dist S C
    (fun a b c => hg.1.dist_triangle) (fun a b => SimpleGraph.dist_comm)
    (graph_interval_chain G hg) hcl
    (fun a _ => graph_nearest G S ⟨p,hp⟩ a) hpos hconn'
    hx hy hp hq hpq (SimpleGraph.dist_eq_one_iff_adj.mpr hxp)
    (SimpleGraph.dist_eq_one_iff_adj.mpr hyq)

-- All cross walks meet S (literal separation). Two exterior connected regions
-- touching S at ≥2 distinct vertices each are impossible.
theorem no_two_attached_regions (hg : Geodetic G)
    (S C D : V → Prop) (hS : ∀ p q, S p → S q → p ≠ q → G.Adj p q)
    (houtC : ∀ x, C x → ¬ S x) (houtD : ∀ x, D x → ¬ S x)
    (hconnC : ExteriorConnected G C) (hconnD : ExteriorConnected G D)
    (hattachC : AttachedTwice G S C) (hattachD : AttachedTwice G S D)
    (hsep : ∀ x y, C x → D y → ∀ w : G.Walk x y, ∃ s, S s ∧ s ∈ w.support) :
    False := by
  obtain ⟨x,hx,hxe⟩ := graph_component_equidistant G hg S C hS houtC hconnC hattachC
  obtain ⟨y,hy,hye⟩ := graph_component_equidistant G hg S D hS houtD hconnD hattachD
  obtain ⟨_,_,p,q,_,_,hp,hq,hpq,_,_⟩ := hattachC
  obtain ⟨w,hw⟩ := hg.1.exists_walk_length_eq_dist x y
  obtain ⟨r,hr,hrw⟩ := hsep x y hx hy w
  obtain ⟨a,b,he⟩ := Walk.mem_support_iff_exists_append.mp hrw
  subst w
  have hda : a.length = G.dist x r := length_eq_dist_of_subwalk hw ⟨Walk.nil,b,by simp⟩
  have hdb : b.length = G.dist r y := length_eq_dist_of_subwalk hw ⟨a,Walk.nil,by simp⟩
  have hh : InInterval G.dist x y r := by
    simpa only [InInterval, Walk.length_append,hda,hdb] using hw
  exact no_two_equidistant_cross G.dist S (fun a b => SimpleGraph.dist_comm)
    (graph_interval_chain G hg)
    (fun a b ha hb hab => SimpleGraph.dist_eq_one_iff_adj.mpr (hS a b ha hb hab))
    hxe hye hp hq hr hpq hh

end GeodeticClique