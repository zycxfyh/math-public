import VariableGraph
namespace BlockIsolation.Variable
open Finset SimpleGraph
open scoped BigOperators ENat
variable {q : ℕ} {t s k : Fin q → ℕ} {r l:ℕ}

/-- Every private group contains an actual r-clique. The first r indices are
enough even when private sizes differ. -/
def privateR (x:Fin q) (hr:r≤k x):Finset (V t s k) :=
  Finset.univ.image (fun i:Fin r=>Q x (Fin.castLE hr i))

theorem privateR_card (x:Fin q) (hr:r≤k x):
    (privateR (t:=t) (s:=s) x hr).card=r:=by
  rw [privateR,Finset.card_image_of_injective]
  · simp
  · intro i j h
    apply Fin.ext
    have he:Fin.castLE hr i=Fin.castLE hr j:=by simpa [Q] using h
    exact congrArg (fun j:Fin (k x)=>j.val) he

theorem privateR_clique (x:Fin q) (hr:r≤k x):
    (graph t s k).IsClique ((privateR x hr:Finset (V t s k)):Set (V t s k)):=by
  intro u hu v hv hne
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hv
  exact adj_U_U (not_isC_Q _ _) (not_isC_Q _ _) rfl hne

theorem selects_U (D:Finset (V t s k)) (hD:BlockIsolation.TotalKIsolating (graph t s k) r D)
    (x:Fin q)(hr:r≤k x):∃ u∈D,u.1=x∧¬isC u := by
  classical
  by_contra! h
  apply hD.2
  refine ⟨privateR x hr,privateR_card x hr,privateR_clique x hr,?_⟩
  intro u hu
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
  constructor
  · intro hd; exact (not_isC_Q x _) (h _ hd rfl)
  · intro y hy he
    exact (private_adj_U x _ he).2 (h y hy (private_adj_U x _ he).1)

theorem block_two (D:Finset (V t s k))(hD:BlockIsolation.TotalKIsolating (graph t s k) r D)
    (x:Fin q)(hr:r≤k x):2≤(D.filter (fun v=>v.1=x)).card:=by
  classical
  obtain ⟨u,hu,hx,hU⟩:=selects_U D hD x hr
  obtain ⟨v,hv,ha⟩:=hD.1 u hu
  have hvx:v.1=x:=(local_of_U hU ha).symm.trans hx
  have hsub:({u,v}:Finset (V t s k))⊆D.filter (fun a=>a.1=x):=by
    intro a ha'
    simp at ha'
    rcases ha' with rfl|rfl <;> simp [hu,hv,hx,hvx]
  have hh:=Finset.card_le_card hsub
  simpa [ha.ne] using hh

theorem isolation_lower (D:Finset (V t s k))(hD:BlockIsolation.TotalKIsolating (graph t s k) r D)
    (hk:∀ x,r≤k x):2*q≤D.card:=by
  classical
  have he:D.card=∑ x:Fin q,(D.filter (fun v=>v.1=x)).card:=
    Finset.card_eq_sum_card_fiberwise (fun _ _=>Finset.mem_univ _)
  calc
    _=∑ _x:Fin q,(2:ℕ):=by simp [Nat.mul_comm]
    _≤∑ x:Fin q,(D.filter (fun v=>v.1=x)).card:=Finset.sum_le_sum (fun x _=>block_two D hD x (hk x))
    _=D.card:=he.symm

def chosen (ht:∀ x,0<t x)(hs:∀ x,0<s x):Finset (V t s k):=
  Finset.univ.image (fun x:Fin q=>C x ⟨0,ht x⟩) ∪
  Finset.univ.image (fun x:Fin q=>S x ⟨0,hs x⟩)

theorem chosen_card (ht:∀ x,0<t x)(hs:∀ x,0<s x):
    (chosen (k:=k) ht hs).card=2*q:=by
  classical
  have hc:(Finset.univ.image (fun x:Fin q=>C (s:=s) (k:=k) x ⟨0,ht x⟩)).card=q:=by
    rw [Finset.card_image_of_injective]; simp
    intro a b h; exact congrArg Sigma.fst h
  have hsup:(Finset.univ.image (fun x:Fin q=>S (t:=t) (k:=k) x ⟨0,hs x⟩)).card=q:=by
    rw [Finset.card_image_of_injective]; simp
    intro a b h; exact congrArg Sigma.fst h
  have hd:Disjoint (Finset.univ.image (fun x:Fin q=>C (s:=s) (k:=k) x ⟨0,ht x⟩))
      (Finset.univ.image (fun x:Fin q=>S (t:=t) (k:=k) x ⟨0,hs x⟩)):=by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨y,_,he⟩:=Finset.mem_image.mp hb
    exact (not_isC_S y _) (he.symm ▸ isC_C x _)
  rw [chosen,Finset.card_union_of_disjoint hd,hc,hsup]; omega

theorem chosen_total (ht:∀ x,0<t x)(hs:∀ x,0<s x)(hr:0<r):
    BlockIsolation.TotalKIsolating (graph t s k) r (chosen ht hs):=by
  classical
  have hc (x:Fin q):C (s:=s) (k:=k) x ⟨0,ht x⟩∈chosen ht hs:=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  have hsup (x:Fin q):S (t:=t) (k:=k) x ⟨0,hs x⟩∈chosen ht hs:=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  constructor
  · intro u hu
    rcases Finset.mem_union.mp hu with huv|huv
    · obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp huv
      exact ⟨S x ⟨0,hs x⟩,hsup x,adj_C_S x _ _⟩
    · obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp huv
      exact ⟨C x ⟨0,ht x⟩,hc x,(adj_C_S x _ _).symm⟩
  · rintro ⟨K,hcard,hcl,hrem⟩
    obtain ⟨u,hu⟩ : K.Nonempty := by rw [←Finset.card_pos,hcard]; omega
    obtain ⟨hne,hnadj⟩:=hrem u hu
    by_cases hC:isC u
    · exact hnadj _ (hc u.1) (adj_C_C hC (isC_C _ _) (fun h=>hne (h ▸ hc u.1)))
    · exact hnadj _ (hsup u.1) (adj_U_U hC (not_isC_S _ _) rfl (fun h=>hne (h ▸ hsup u.1)))

theorem exact_isolation (ht:∀ x,0<t x)(hs:∀ x,0<s x)(hr:0<r)(hk:∀ x,r≤k x):
    BlockIsolation.NativeIsolationExactly (graph t s k) r (2*q):=by
  refine ⟨⟨chosen ht hs,(BlockIsolation.total_native_equiv _ _ _).mp (chosen_total ht hs hr),chosen_card ht hs⟩,?_⟩
  intro D hD
  exact isolation_lower D ((BlockIsolation.total_native_equiv _ _ _).mpr hD) hk

theorem vertex_lower (ht:∀ x,l≤t x)(hs:∀ x,l≤s x):
    BlockIsolation.VertexConnectedAtLeast (graph t s k) l:=by
  classical
  intro X hX
  let H:SimpleGraph {v:V t s k//v∉X}:=(graph t s k).induce {v|v∉X}
  have hC(x:Fin q):∃ i:Fin (t x),C (s:=s) (k:=k) x i∉X:=
    BlockIsolation.outside_image (C x) (by intro a b he; simpa [C] using he) X (by simpa using hX.trans_le (ht x))
  have hS(x:Fin q):∃ i:Fin (s x),S (t:=t) (k:=k) x i∉X:=
    BlockIsolation.outside_image (S x) (by intro a b he; simpa [S] using he) X (by simpa using hX.trans_le (hs x))
  have CC (a b:{v:V t s k//v∉X})(ha:isC a.val)(hb:isC b.val):H.Reachable a b:=by
    by_cases he:a=b
    · subst b; exact .rfl
    · exact (show H.Adj a b from adj_C_C ha hb (fun h=>he (Subtype.ext h))).reachable
  have toC(u:{v:V t s k//v∉X}):∃ v:{v:V t s k//v∉X},isC v.val∧H.Reachable u v:=by
    obtain ⟨i,hi⟩:=hC u.val.1
    let vc:{v:V t s k//v∉X}:=⟨C u.val.1 i,hi⟩
    refine ⟨vc,isC_C _ _,?_⟩
    by_cases hc:isC u.val
    · exact CC u vc hc (isC_C _ _)
    · obtain ⟨j,hj⟩:=hS u.val.1
      let vs:{v:V t s k//v∉X}:=⟨S u.val.1 j,hj⟩
      have h1:H.Reachable u vs:=by
        by_cases he:u=vs
        · rw [he]
        · exact (show H.Adj u vs from adj_U_U hc (not_isC_S _ _) rfl (fun h=>he (Subtype.ext h))).reachable
      have h2:H.Reachable vs vc:=(show H.Adj vs vc from (adj_C_S _ _ _).symm).reachable
      exact h1.trans h2
  intro a b
  obtain ⟨ac,ha,hra⟩:=toC a
  obtain ⟨bc,hb,hrb⟩:=toC b
  exact hra.trans ((CC ac bc ha hb).trans hrb.symm)

theorem other_group (hq:2≤q)(x:Fin q):∃ y:Fin q,x≠y:=by
  let a:Fin q:=⟨0,by omega⟩
  let b:Fin q:=⟨1,by omega⟩
  by_cases hx:x=a
  · refine ⟨b,?_⟩
    rw [hx]
    intro h
    have hh:=congrArg Fin.val h
    change 0=1 at hh
    omega
  · exact ⟨a,hx⟩

theorem support_disconnect (x:Fin q)(ht:0<t x)(hk:0<k x):
    ¬((graph t s k).induce {v|v∉supports x}).Preconnected:=by
  let X:=supports (t:=t) (s:=s) (k:=k) x
  let a:{v:V t s k//v∉X}:=⟨Q x ⟨0,hk⟩,fun h=>not_isS_Q _ _ ((supports_mem _ _).mp h).2⟩
  let b:{v:V t s k//v∉X}:=⟨C x ⟨0,ht⟩,fun h=>not_isS_C _ _ ((supports_mem _ _).mp h).2⟩
  let P(u:{v:V t s k//v∉X}):Prop:=u.val.1=x∧¬isC u.val
  intro h
  have hp:∀ u v,((graph t s k).induce {v|v∉X}).Adj u v→P u→P v:=by
    intro u v he hu
    change (graph t s k).Adj u.val v.val at he
    refine ⟨(local_of_U hu.2 he).symm.trans hu.1,?_⟩
    intro hv
    exact u.property ((supports_mem x u.val).mpr ⟨hu.1,U_to_C_isS hu.2 hv he⟩)
  have he:=BlockIsolation.walk_preserves P hp (h a b) ⟨rfl,not_isC_Q _ _⟩
  exact he.2 (isC_C _ _)

theorem connector_disconnect (x y:Fin q)(hxy:x≠y)(hkx:0<k x)(hky:0<k y):
    ¬((graph t s k).induce {v|v∉groupC x}).Preconnected:=by
  let X:=groupC (t:=t) (s:=s) (k:=k) x
  let a:{v:V t s k//v∉X}:=⟨Q x ⟨0,hkx⟩,fun h=>not_isC_Q _ _ ((groupC_mem _ _).mp h).2⟩
  let b:{v:V t s k//v∉X}:=⟨Q y ⟨0,hky⟩,fun h=>not_isC_Q _ _ ((groupC_mem _ _).mp h).2⟩
  let P(u:{v:V t s k//v∉X}):Prop:=u.val.1=x
  intro h
  have hp:∀ u v,((graph t s k).induce {v|v∉X}).Adj u v→P u→P v:=by
    intro u v he hu
    change (graph t s k).Adj u.val v.val at he
    have hn:¬isC u.val:=fun hh=>u.property ((groupC_mem x u.val).mpr ⟨hu,hh⟩)
    exact (local_of_U hn he).symm.trans hu
  exact hxy (BlockIsolation.walk_preserves P hp (h a b) rfl).symm

theorem vertex_iff (hq:2≤q)(ht:∀ x,0<t x)(hk:∀ x,0<k x):
    BlockIsolation.VertexConnectedAtLeast (graph t s k) l ↔ ∀ x,l≤t x∧l≤s x:=by
  constructor
  · intro h x
    obtain ⟨y,hxy⟩:=other_group hq x
    refine ⟨?_,?_⟩
    · by_contra hn
      exact connector_disconnect x y hxy (hk x) (hk y) (h (groupC x) (by rw [groupC_card]; omega))
    · by_contra hn
      exact support_disconnect x (ht x) (hk x) (h (supports x) (by rw [supports_card]; omega))
  · intro h; exact vertex_lower (fun x=>(h x).1) (fun x=>(h x).2)

#print axioms exact_isolation
#print axioms vertex_lower
#print axioms vertex_iff
end BlockIsolation.Variable

