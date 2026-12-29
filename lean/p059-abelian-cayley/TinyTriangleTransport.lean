import TinyTriangleWitness
open Finset
namespace AbelianCayleyBound
variable {G V:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype V]

theorem triangle_horizontal_complete (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hh:Fintype.card G=3) (hd:D.card=2) :
    ∀u v:G,(originalGraph D hz hs).Adj u v↔u≠v := by
  have H:D⊆univ.erase 0:=by
    intro x hx
    exact mem_erase.mpr ⟨fun e=>hz (e ▸ hx),mem_univ _⟩
  have Hc:(univ.erase (0:G)).card≤D.card:=by
    rw [card_erase_of_mem (mem_univ _),card_univ,hh,hd]
  have E:=eq_of_subset_of_card_le H Hc
  intro u v
  change v-u∈D↔u≠v
  rw [E,mem_erase]
  simp [sub_ne_zero,ne_comm]

open Classical in
theorem complete_from_degree (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat)
    (hmin:∀v:V,f≤Y.degree v) (hf:f+1=Fintype.card V) :
    ∀u v:V,Y.Adj u v↔u≠v := by
  intro u v
  constructor
  · exact Y.ne_of_adj
  · intro hn
    have H:=complete_degree_dist Y f hmin hf u v
    have H' : 0<Y.dist u v:=Nat.pos_of_ne_zero (fun h=>hn (hY.dist_eq_zero_iff.mp h))
    exact SimpleGraph.dist_eq_one_iff_adj.mp (Nat.le_antisymm H (Nat.succ_le_of_lt H'))

theorem label_missing_pair (hcard:Fintype.card V=3) (a b:V) (hab:a≠b) :
    ∃e:V≃Fin 3,e a=0 ∧ e b=2 := by
  classical
  let e0:=Fintype.equivFinOfCardEq hcard
  let e1:=e0.trans (Equiv.swap (e0 a) 0)
  have ha:e1 a=0:=by simp [e1]
  have hb:e1 b≠0:=fun h=>hab (e1.injective (ha.trans h.symm))
  let e:=e1.trans (Equiv.swap (e1 b) 2)
  refine ⟨e,?_,?_⟩
  · change Equiv.swap (e1 b) 2 (e1 a)=0
    rw [ha,Equiv.swap_apply_of_ne_of_ne hb.symm (by decide: (0:Fin 3)≠2)]
  · simp [e]

open Classical in
theorem three_path_labels (Y:SimpleGraph V) (hY:Y.Connected) (hcard:Fintype.card V=3)
    (a b:V) (hab:a≠b) (hn:¬Y.Adj a b) :
    ∃e:V≃Fin 3,∀u v,Y.Adj u v↔(SimpleGraph.pathGraph 3).Adj (e u) (e v) := by
  letI : Nontrivial V:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨e,ha,hb⟩:=label_missing_pair hcard a b hab
  have h0:e.symm 0=a:=e.symm_apply_eq.mpr ha.symm
  have h2:e.symm 2=b:=e.symm_apply_eq.mpr hb.symm
  have h02:¬Y.Adj (e.symm 0) (e.symm 2):=by simpa only [h0,h2] using hn
  have h20:¬Y.Adj (e.symm 2) (e.symm 0):=fun h=>h02 h.symm
  have h01:Y.Adj (e.symm 0) (e.symm 1):=by
    obtain ⟨z,hz⟩:=hY.preconnected.exists_adj_of_nontrivial (e.symm 0)
    have H0:e z≠0:=fun h=>(Y.ne_of_adj hz) (by rw [←h,e.symm_apply_apply])
    have H2:e z≠2:=fun h=>h02 (by rw [←h,e.symm_apply_apply];exact hz)
    have H1:e z=1:=by
      have H0':(e z).val≠0:=fun E=>H0 (Fin.ext E)
      have H2':(e z).val≠2:=fun E=>H2 (Fin.ext E)
      apply Fin.ext; omega
    rw [←H1,e.symm_apply_apply];exact hz
  have h21:Y.Adj (e.symm 2) (e.symm 1):=by
    obtain ⟨z,hz⟩:=hY.preconnected.exists_adj_of_nontrivial (e.symm 2)
    have H2:e z≠2:=fun h=>(Y.ne_of_adj hz) (by rw [←h,e.symm_apply_apply])
    have H0:e z≠0:=fun h=>h20 (by rw [←h,e.symm_apply_apply];exact hz)
    have H1:e z=1:=by
      have H0':(e z).val≠0:=fun E=>H0 (Fin.ext E)
      have H2':(e z).val≠2:=fun E=>H2 (Fin.ext E)
      apply Fin.ext; omega
    rw [←H1,e.symm_apply_apply];exact hz
  have h10:=h01.symm
  have h12:=h21.symm
  have H:∀i j:Fin 3,Y.Adj (e.symm i) (e.symm j)↔(SimpleGraph.pathGraph 3).Adj i j:=by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h01,h10,h12,h21,h02,h20,SimpleGraph.pathGraph_adj]
  exact ⟨e,fun u v=>by simpa only [Equiv.symm_apply_apply] using H (e u) (e v)⟩

-- Actual original native product labels, not a claim merely about a six/nine-vertex model.
theorem triangle_prism_transport (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hh:Fintype.card G=3) (hd:D.card=2) (Y:SimpleGraph V) (hcard:Fintype.card V=2)
    (hcomplete:∀u v:V,Y.Adj u v↔u≠v) :
    ∃R:(G×V)→(G×V)→Prop,IsOrientation ((originalGraph D hz hs) □ Y) R ∧
      ∀x y:G×V,∃p:RelPath R x y,relLength R p≤4 := by
  let eG:=Fintype.equivFinOfCardEq hh
  let eV:=Fintype.equivFinOfCardEq hcard
  let e:=Equiv.prodCongr eG eV
  have hX:=triangle_horizontal_complete D hz hs hh hd
  have hE:∀x y:G×V,((originalGraph D hz hs) □ Y).Adj x y↔
      ((⊤:SimpleGraph (Fin 3)) □ (⊤:SimpleGraph (Fin 2))).Adj (e x) (e y):=by
    rintro ⟨x,u⟩ ⟨y,v⟩
    simp [SimpleGraph.boxProd_adj,hX,hcomplete,SimpleGraph.top_adj,e,Equiv.prodCongr_apply,
      Equiv.apply_eq_iff_eq]
  exact ⟨_,transport_orientation e _ _ hE prismArrow prism_orientation,transport_paths e prismArrow 4 prism_paths⟩

theorem triangle_strip_transport (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hh:Fintype.card G=3) (hd:D.card=2) (Y:SimpleGraph V)
    (eV:V≃Fin 3) (hY:∀u v:V,Y.Adj u v↔(SimpleGraph.pathGraph 3).Adj (eV u) (eV v)) :
    ∃R:(G×V)→(G×V)→Prop,IsOrientation ((originalGraph D hz hs) □ Y) R ∧
      ∀x y:G×V,∃p:RelPath R x y,relLength R p≤6 := by
  let eG:=Fintype.equivFinOfCardEq hh
  let e:=Equiv.prodCongr eG eV
  have hX:=triangle_horizontal_complete D hz hs hh hd
  have hE:∀x y:G×V,((originalGraph D hz hs) □ Y).Adj x y↔
      ((⊤:SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3).Adj (e x) (e y):=by
    rintro ⟨x,u⟩ ⟨y,v⟩
    simp [SimpleGraph.boxProd_adj,hX,hY,SimpleGraph.top_adj,e,Equiv.prodCongr_apply,
      Equiv.apply_eq_iff_eq]
  exact ⟨_,transport_orientation e _ _ hE stripArrow strip_orientation,transport_paths e stripArrow 6 strip_paths⟩

#print axioms triangle_horizontal_complete
#print axioms complete_from_degree
#print axioms three_path_labels
#print axioms triangle_prism_transport
#print axioms triangle_strip_transport
end AbelianCayleyBound