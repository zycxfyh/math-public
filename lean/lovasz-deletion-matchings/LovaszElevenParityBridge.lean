import LovaszElevenParity
namespace LovaszMin.ElevenParity
open Classical ElevenCount ElevenPair ElevenCoordinates BasisCatalog FourGenericPrune
noncomputable section
variable {q:Test→W}{g:Graph 11}{ms:Test→W→W}

theorem root_actual {i j : Test}{e:Equiv.Perm W}{s:Bool}
    (h:CoordShape q ms i j e (len s)) (c:Bool) :
    e (root s c)=q (if c then j else i) := by
  obtain ⟨_,h0,hL,h1,_,_⟩:=h
  cases c
  · cases s <;> simpa [len,root] using h1
  · simpa [root] using h0

theorem unique_base
    (hm:∀ i,Matching g (some (q i)) (ms i)) {i j:Test}
    (hi:UniqueRoot g q ms i)(hj:UniqueRoot g q ms j)
    {e:Equiv.Perm W}{s:Bool}(h:CoordShape q ms i j e (len s)) :
    ∀ c m,Matching (encode e.symm (decode g)) (some (root s c)) m→m=baseMate s c := by
  let G:=encode e.symm (decode g)
  intro c m hM
  have H : Matching G (some (root s c)) (baseMate s c) :=
    matching_mono (graph_le (base_actual hm h) (by simp)) ((matchingB_iff _ _ _).mp (base_good s c))
  have hr := congrArg e.symm (root_actual h c)
  simp only [Equiv.symm_apply_apply] at hr
  have hu : ∀ p,Matching G (some (root s c)) p→p=labelMate e (ms (if c then j else i)) := by
    cases c
    · intro p hp
      exact relabel_unique_general e hi p (by simpa [hr] using hp)
    · intro p hp
      exact relabel_unique_general e hj p (by simpa [hr] using hp)
  exact (hu m hM).trans (hu _ H).symm

theorem chord_forbidden {s:Bool}{G:Graph 11}
    (hb:∀ u v,baseB s u v=true→G.adj u v=true)
    (hu:∀ c m,Matching G (some (root s c)) m→m=baseMate s c)
    {a b:W}(hab:a.val+1<b.val)(hL:b.val<len s)(hp:parity a≠parity b) : G.adj a b=false := by
  by_contra! he
  have he' : G.adj a b=true := by simpa using he
  have h:=chord_good s a b hab hL hp
  have hs := graph_le (extra:=[(a,b)]) hb (by intro x y hm; simp at hm; obtain ⟨rfl,rfl⟩:=hm; exact he')
  have hm := matching_mono hs ((matchingB_iff _ _ _).mp h.1)
  exact h.2 (congrArg (fun f=>f a) (hu _ _ hm))

theorem cross_forbidden {G:Graph 11}
    (hb:∀ u v,baseB true u v=true→G.adj u v=true)
    (hu:∀ c m,Matching G (some (root true c)) m→m=baseMate true c)
    {a b:W}(hab:a<b)(hL:b.val<9)(hp:parity a≠parity b)(sw:Bool) :
    ¬(G.adj (if sw then 10 else 9) a=true∧G.adj (if sw then 9 else 10) b=true) := by
  intro ⟨ha,hb'⟩
  have h:=cross_good a b sw hab hL hp
  let x:W:=if sw then 10 else 9
  let y:W:=if sw then 9 else 10
  have hs := graph_le (extra:=[(x,a),(y,b)]) hb (by
    intro u v hmem
    simp at hmem
    rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ha
    · exact hb')
  have hm:=matching_mono hs ((matchingB_iff _ _ _).mp h.1)
  exact h.2 (congrArg (fun f=>f a) (hu _ _ hm))

theorem common_neighbors_same_parity {G:Graph 11}
    (hb:∀ u v,baseB true u v=true→G.adj u v=true)
    (hu:∀ c m,Matching G (some (root true c)) m→m=baseMate true c)
    {a b:W}(ha:a.val<9)(hB:b.val<9)(h9:G.adj 9 a=true)(h10:G.adj 10 b=true) : parity a=parity b := by
  by_contra hp
  have hn:a≠b:=fun e=>hp (congrArg parity e)
  rcases lt_or_gt_of_ne hn with h|h
  · exact cross_forbidden hb hu h hB hp false ⟨h9,h10⟩
  · exact cross_forbidden hb hu h ha (fun h=>hp h.symm) true ⟨h10,h9⟩

theorem pair_has_other_neighbor {G:Graph 11} (v : W) (hv: v=9∨v=10) (hd:2≤degree G v) :
    ∃ a:W,a.val<9∧G.adj v a=true := by
  by_contra! hn
  let u:W:=if v=9 then 10 else 9
  have hsub : Finset.univ.filter (fun a=>G.adj v a=true)⊆({u}:Finset W) := by
    intro a h
    have he := (Finset.mem_filter.mp h).2
    have hal:9≤a.val:=by by_contra! ha;exact hn a ha he
    have hval:a=9∨a=10:=by
      have hh:a.val=9∨a.val=10:=by omega
      rcases hh with h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hv with rfl|rfl <;> rcases hval with rfl|rfl <;> simp_all [u,G.loopless]
  have h:=Finset.card_le_card hsub
  rw [←FourSmall.degree_eq_filter_card] at h
  simp at h
  omega

def color (s p : Bool) (v:W) : Bool := if s && decide (v.val≥9) then p else parity v

theorem parity_profile {G:Graph 11}{s:Bool}
    (hb:∀ u v,baseB s u v=true→G.adj u v=true)
    (hu:∀ c m,Matching G (some (root s c)) m→m=baseMate s c)
    (hd:∀ v,2≤degree G v) : ∃ p:Bool, (s=false→p=false) ∧
    ∀ u v,G.adj u v=true→baseB s u v=false→color s p u=color s p v := by
  have hp (u v:W)(hu':u.val<len s)(hv':v.val<len s)(he:G.adj u v=true)(hbase:baseB s u v=false) : parity u=parity v := by
    by_contra hbad
    have hne:u≠v:=fun h=>hbad (congrArg parity h)
    have hgap:u.val+1≠v.val ∧ v.val+1≠u.val:=by
      constructor <;> intro h
      · simp [baseB,hu',hv',h] at hbase
      · simp [baseB,hu',hv',h] at hbase
    rcases lt_or_gt_of_ne hne with h|h
    · change u.val<v.val at h
      have he':=chord_forbidden hb hu (a:=u) (b:=v) (show u.val+1<v.val by omega) hv' hbad
      simp_all
    · change v.val<u.val at h
      have he':=chord_forbidden hb hu (a:=v) (b:=u) (show v.val+1<u.val by omega) hu' (fun h=>hbad h.symm)
      have he'' := adj_symm he
      simp_all
  cases s
  · refine ⟨false,by simp,?_⟩
    intro u v he hbase
    simpa [color] using hp u v (by simp [len]) (by simp [len]) he hbase
  · obtain ⟨a,ha,h9⟩:=pair_has_other_neighbor 9 (Or.inl rfl) (hd 9)
    obtain ⟨b,hb',h10⟩:=pair_has_other_neighbor 10 (Or.inr rfl) (hd 10)
    have hpab := common_neighbors_same_parity hb hu ha hb' h9 h10
    refine ⟨parity a,by simp,?_⟩
    have hOut (x y:W)(hx:9≤x.val)(hy:y.val<9)(he:G.adj x y=true) : parity a=parity y := by
      have hx':x=9∨x=10:=by
        have h:x.val=9∨x.val=10:=by omega
        rcases h with h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hx' with rfl|rfl
      · exact hpab.trans (common_neighbors_same_parity hb hu hy hb' he h10).symm
      · exact common_neighbors_same_parity hb hu ha hy h9 he
    intro u v he hbase
    by_cases hU:u.val≥9 <;> by_cases hV:v.val≥9
    · simp [color,hU,hV]
    · simpa [color,hU,hV] using hOut u v hU (by omega) he
    · simpa [color,hU,hV] using (hOut v u hV (by omega) (adj_symm he)).symm
    · simpa [color,hU,hV] using hp u v (by simp [len];omega) (by simp [len];omega) he hbase

#print axioms unique_base
#print axioms chord_forbidden
#print axioms cross_forbidden
#print axioms parity_profile
end
end LovaszMin.ElevenParity
