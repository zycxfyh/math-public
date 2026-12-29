import WildRamseyUniversalLimit
import WildRamseyApexAudit

namespace WildRamseyUniversalAudit
open Classical Filter Topology WildRamseyOrderedBlocks WildRamseyOriginalDensity
open WildRamseyTwoLayer WildRamseyUniversalStrip WildRamseyUniversalRoles
open WildRamseyUniversalAmalgam WildRamseyUniversalLimit WildRamseyApexAudit
noncomputable section

/-- K4 minus 23; exactly roles 0 and 1 are universal. -/
def diamond : SimpleGraph (Fin 4) where
  Adj x y := x≠y ∧ (x.val<2∨y.val<2)
  symm := ⟨fun x y h=>⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

theorem diamond_u0 : Universal diamond 0 :=
  fun _ h=>⟨h.symm,Or.inl (by decide)⟩
theorem diamond_u1 : Universal diamond 1 :=
  fun _ h=>⟨h.symm,Or.inl (by decide)⟩
theorem diamond_not_u2 : ¬Universal diamond 2 := by
  intro h
  have hh := h 3 (by decide)
  simp [diamond] at hh

theorem diamond_nonbipartite : Nonbipartite diamond := by
  intro p
  by_cases h01:p 0=p 1
  · exact ⟨0,1,by simp [diamond],h01⟩
  · by_cases h02:p 0=p 2
    · exact ⟨0,2,by simp [diamond],h02⟩
    · have h12 : p 1=p 2 := by
        cases h0:p 0 <;> cases h1:p 1 <;> cases h2:p 2 <;> simp_all
      exact ⟨1,2,by simp [diamond],h12⟩

theorem diamond_no_cut : NoMatchingCut diamond := by
  intro p hp
  have p01 : p 0=p 1 := by
    by_contra h
    by_cases h02:p 0=p 2
    · have h12 : p 1≠p 2 := fun he=>h (h02.trans he.symm)
      exact (by decide : (0:Fin 4)≠2)
        (hp 1 0 2 (by simp [diamond]) (by simp [diamond]) (Ne.symm h) h12)
    · exact (by decide : (1:Fin 4)≠2)
        (hp 0 1 2 (by simp [diamond]) (by simp [diamond]) h h02)
  have p02 : p 0=p 2 := by
    by_contra h
    exact (by decide : (0:Fin 4)≠1)
      (hp 2 0 1 (by simp [diamond]) (by simp [diamond]) (Ne.symm h)
        (fun he=>h (p01.trans he.symm)))
  have p03 : p 0=p 3 := by
    by_contra h
    exact (by decide : (0:Fin 4)≠1)
      (hp 3 0 1 (by simp [diamond]) (by simp [diamond]) (Ne.symm h)
        (fun he=>h (p01.trans he.symm)))
  have hall (x : Fin 4) : p 0=p x := by
    fin_cases x
    · rfl
    · exact p01
    · exact p02
    · exact p03
  intro x y
  exact (hall x).symm.trans (hall y)

theorem diamond_immune : MatchingImmune diamond := no_cut_native diamond diamond_no_cut

def edge12 : SimpleGraph (Fin 4) := SimpleGraph.edge 1 2
def dTree : SimpleGraph (Fin 4) := edge12 ⊔ SimpleGraph.edge 3 1

theorem diamond_apex : (diamond.induce {x|x≠(0:Fin 4)}).IsAcyclic := by
  have h1 : edge12.IsAcyclic := by
    have h := (SimpleGraph.isAcyclic_bot (V:=Fin 4)).sup_edge_of_not_reachable
      (isolated_unreachable (⊥ : SimpleGraph (Fin 4)) (u:=1) (v:=2) (by decide) (by simp))
    simpa [edge12] using h
  have ht : dTree.IsAcyclic := h1.sup_edge_of_not_reachable
    (isolated_unreachable edge12 (u:=3) (v:=1) (by decide)
      (by intro w; simp [edge12,SimpleGraph.edge_adj]))
  have he : diamond.induce {x|x≠(0:Fin 4)}=dTree.induce {x|x≠(0:Fin 4)} := by
    ext x y
    obtain ⟨x,hx⟩ := x
    obtain ⟨y,hy⟩ := y
    change x≠0 at hx
    change y≠0 at hy
    fin_cases x <;> fin_cases y <;>
      simp_all [diamond,dTree,edge12,SimpleGraph.edge_adj]
    all_goals first | exact hx (by decide) | exact hy (by decide)
  rw [he]
  exact ht.induce _

/-- Exact triple-diamond chain: blocks 0123, 1456, 4789, with distinct
universal roles shared by the middle copy. -/
def blockAdj (S U : Finset (Fin 10)) (x y : Fin 10) : Prop :=
  x∈S∧y∈S∧(x∈U∨y∈U)
theorem blockAdj_symm {S U : Finset (Fin 10)} {x y : Fin 10} :
    blockAdj S U x y→blockAdj S U y x :=
  fun h=>⟨h.2.1,h.1,h.2.2.symm⟩

def chain : SimpleGraph (Fin 10) where
  Adj x y := x≠y ∧ (blockAdj {0,1,2,3} {0,1} x y ∨
                    blockAdj {1,4,5,6} {1,4} x y ∨
                    blockAdj {4,7,8,9} {4,7} x y)
  symm := ⟨fun x y h=>⟨h.1.symm,by
    rcases h.2 with ha|hb|hc
    · exact Or.inl (blockAdj_symm ha)
    · exact Or.inr (Or.inl (blockAdj_symm hb))
    · exact Or.inr (Or.inr (blockAdj_symm hc))⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

def e0 (a : Fin 4) : Fin 10 := ⟨a.val,by omega⟩
def e1 (a : Fin 4) : Fin 10 := if a=0 then 1 else ⟨a.val+3,by omega⟩
def e2 (a : Fin 4) : Fin 10 := if a=0 then 4 else ⟨a.val+6,by omega⟩

theorem block0 : Block diamond chain e0 := by
  constructor
  · intro a b h
    exact Fin.ext (congrArg (fun z : Fin 10=>z.val) h)
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [chain,blockAdj,diamond,e0]

theorem block1 : Block diamond chain e1 := by
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [e1]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [chain,blockAdj,diamond,e1]

theorem block2 : Block diamond chain e2 := by
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [e2]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [chain,blockAdj,diamond,e2]

theorem im0 : imageAll e0={0,1,2,3} := by decide
theorem extra1 : extras e1 0={4,5,6} := by decide
theorem extra2 : extras e2 0={7,8,9} := by decide

def U : Finset (Fin 10) := (roleSet diamond e0∪roleSet diamond e1)∪roleSet diamond e2

theorem cross01 (x y : Fin 10) (hx : x∈({0,1,2,3}:Finset (Fin 10)))
    (hy : y∈({4,5,6}:Finset (Fin 10))) (ha : chain.Adj x y) : x=e1 0 := by
  rcases ha.2 with h0|h1|h2
  · have hh := h0.2.1
    fin_cases y <;> simp_all
  · have hh := h1.1
    fin_cases x <;> simp_all [e1]
  · have hh := h2.1
    fin_cases x <;> simp_all

theorem cross12 (x y : Fin 10)
    (hx : x∈({0,1,2,3}:Finset (Fin 10))∪{4,5,6})
    (hy : y∈({7,8,9}:Finset (Fin 10))) (ha : chain.Adj x y) : x=e2 0 := by
  rcases ha.2 with h0|h1|h2
  · have hh := h0.2.1
    fin_cases y <;> simp_all
  · have hh := h1.2.1
    fin_cases y <;> simp_all
  · have hh := h2.1
    fin_cases x <;> simp_all [e2]

theorem chain_amalgam : Amalgam diamond chain Finset.univ U := by
  have h0 := Amalgam.base e0 block0
  have hroot1 : e1 0∈roleSet diamond e0 := Finset.mem_image.mpr
    ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,diamond_u1⟩,by decide⟩
  have hd1 : Disjoint (imageAll e0) (extras e1 0) := by rw [im0,extra1];decide
  have hc1 : ∀x∈imageAll e0,∀y∈extras e1 0,chain.Adj x y→x=e1 0 := by
    rw [im0,extra1]
    intro x hx y hy ha
    exact cross01 x y hx hy ha
  have h1 := Amalgam.attach e1 0 h0 block1 diamond_u0 hroot1 hd1 hc1
  have hroot2 : e2 0∈roleSet diamond e0∪roleSet diamond e1 := Finset.mem_union.mpr
    (Or.inr (Finset.mem_image.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,diamond_u1⟩,by decide⟩))
  have hd2 : Disjoint (imageAll e0∪extras e1 0) (extras e2 0) := by
    rw [im0,extra1,extra2]
    decide
  have hc2 : ∀x∈imageAll e0∪extras e1 0,∀y∈extras e2 0,chain.Adj x y→x=e2 0 := by
    rw [im0,extra1,extra2]
    intro x hx y hy ha
    exact cross12 x y hx hy ha
  have h2 := Amalgam.attach e2 0 h1 block2 diamond_u0 hroot2 hd2 hc2
  have hU : (imageAll e0∪extras e1 0)∪extras e2 0=Finset.univ := by
    rw [im0,extra1,extra2]
    decide
  simpa only [hU,U] using h2

theorem nonuniversal_role_excluded : e0 2∉roleSet diamond e0 := by
  intro h
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
  have h' := block0.1 he
  subst a
  exact diamond_not_u2 (Finset.mem_filter.mp ha).2

theorem triangle_obstruction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x y z : V) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ¬G.IsAcyclic := by
  intro h
  obtain ⟨v,hv,hOne⟩ := ForestPeel.exists_induced_peel G h {x,y,z} (by simp)
  rcases Finset.mem_insert.mp hv with rfl|hv
  · exact G.ne_of_adj hyz (hOne y (by simp) z (by simp) hxy hxz)
  · rcases Finset.mem_insert.mp hv with rfl|hv
    · exact G.ne_of_adj hxz (hOne x (by simp) z (by simp) hxy.symm hyz)
    · have hvz := Finset.mem_singleton.mp hv
      subst v
      exact G.ne_of_adj hxy (hOne x (by simp) y (by simp) hxz.symm hyz.symm)

/-- Every one-point deletion leaves at least one of two disjoint actual
triangles; the previous one-apex theorem does not directly cover chain. -/
theorem chain_no_apex (a : Fin 10) : ¬(chain.induce {x|x≠a}).IsAcyclic := by
  by_cases h:a=0∨a=1∨a=2
  · have h4 : (4:Fin 10)≠a := by rcases h with h|h|h <;> subst a <;> decide
    have h7 : (7:Fin 10)≠a := by rcases h with h|h|h <;> subst a <;> decide
    have h8 : (8:Fin 10)≠a := by rcases h with h|h|h <;> subst a <;> decide
    apply triangle_obstruction (chain.induce {x|x≠a}) ⟨4,h4⟩ ⟨7,h7⟩ ⟨8,h8⟩
    · change chain.Adj 4 7; simp [chain,blockAdj]
    · change chain.Adj 4 8; simp [chain,blockAdj]
    · change chain.Adj 7 8; simp [chain,blockAdj]
  · push_neg at h
    apply triangle_obstruction (chain.induce {x|x≠a})
      ⟨0,Ne.symm h.1⟩ ⟨1,Ne.symm h.2.1⟩ ⟨2,Ne.symm h.2.2⟩
    · change chain.Adj 0 1; simp [chain,blockAdj]
    · change chain.Adj 0 2; simp [chain,blockAdj]
    · change chain.Adj 1 2; simp [chain,blockAdj]

theorem chain_pointwise_original :
    Tendsto (fun n=>Real.log (W chain (n+1):ℝ)/Real.log (R chain (n+1):ℝ)) atTop (𝓝 1) :=
  apex_amalgam_pointwise diamond chain (by simp) ⟨0,diamond_u0⟩ U chain_amalgam 0
    diamond_apex (by simp) diamond_nonbipartite diamond_immune

#check amalgam_R_bound
#check amalgam_pointwise
#check apex_amalgam_pointwise
#check chain_pointwise_original
#print axioms root_edges
#print axioms stripH
#print axioms universal_swap
#print axioms fresh_copy
#print axioms role_inclusion
#print axioms partial_amalgam
#print axioms sparse_amalgam
#print axioms amalgam_R_bound
#print axioms amalgam_pointwise
#print axioms apex_amalgam_pointwise
#print axioms diamond_not_u2
#print axioms diamond_apex
#print axioms diamond_immune
#print axioms chain_amalgam
#print axioms nonuniversal_role_excluded
#print axioms chain_no_apex
#print axioms chain_pointwise_original
end
end WildRamseyUniversalAudit
